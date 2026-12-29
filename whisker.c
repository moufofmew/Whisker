#define _GNU_SOURCE
#define GL_GLEXT_PROTOTYPES
#include <GL/glcorearb.h>
#define GLFW_INCLUDE_NONE
#ifdef WHISKER_VULKAN
#include <vulkan/vulkan.h>
#include <shaderc/shaderc.h>
#endif
#include <GLFW/glfw3.h>
#include <AL/al.h>
#include <AL/alc.h>
#include <arpa/inet.h>
#include <curl/curl.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <gtk/gtk.h>
#include <libdeflate.h>
#include <libsecret/secret.h>
#include <malloc.h>
#include <math.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include <png.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include <vorbis/vorbisfile.h>

#define VERSION "26.4.1"
#define MANIFEST "https://piston-meta.mojang.com/mc/game/version_manifest_v2.json"
#define LEN(a) (int)(sizeof(a) / sizeof *(a))

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;

extern char **environ;
static char home[512];

static _Noreturn void die(const char *f, ...) {
    va_list a;
    va_start(a, f);
    fputs("whisker: ", stderr);
    vfprintf(stderr, f, a);
    fputc('\n', stderr);
    va_end(a);
    exit(1);
}

static void *xalloc(size_t n) {
    void *p = calloc(1, n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static char *fmt(const char *f, ...) {
    char *s;
    va_list a;
    va_start(a, f);
    if (vasprintf(&s, f, a) < 0) die("out of memory");
    va_end(a);
    return s;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

typedef struct Job {
    struct Job *next;
    void (*run)(struct Job *);
} Job;

static struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    pthread_t th[64];
    Job *head, *tail;
    int n, awake;
    bool stop;
    void (*exit)(void);
} pool = {.mu = PTHREAD_MUTEX_INITIALIZER, .cv = PTHREAD_COND_INITIALIZER};

static void *worker(void *arg) {
    for (bool awake = false;;) {
        pthread_mutex_lock(&pool.mu);
        while (!pool.head && !pool.stop) {
            struct timespec t;
            clock_gettime(CLOCK_REALTIME, &t), t.tv_sec++;
            if (!awake) pthread_cond_wait(&pool.cv, &pool.mu);
            else if (pthread_cond_timedwait(&pool.cv, &pool.mu, &t) == ETIMEDOUT && !pool.head && !pool.stop) {
                bool last = !--pool.awake;
                awake = false;
                pthread_mutex_unlock(&pool.mu);
                if (pool.exit) pool.exit();
                if (last) malloc_trim(0);
                pthread_mutex_lock(&pool.mu);
            }
        }
        Job *j = pool.head;
        pool.awake += j && !awake, awake |= !!j;
        if (j && !(pool.head = j->next)) pool.tail = nullptr;
        pthread_mutex_unlock(&pool.mu);
        if (!j) {
            if (pool.exit) pool.exit();
            return arg;
        }
        j->run(j);
    }
}

static void submit(Job *j) {
    j->next = nullptr;
    pthread_mutex_lock(&pool.mu);
    if (pool.tail) pool.tail->next = j;
    else pool.head = j;
    pool.tail = j;
    pthread_cond_signal(&pool.cv);
    pthread_mutex_unlock(&pool.mu);
}

static void pool_start(void) {
    pool.n = CLAMP((int)sysconf(_SC_NPROCESSORS_ONLN) - 1, 1, LEN(pool.th));
    for (int i = 0; i < pool.n; i++)
        if (pthread_create(&pool.th[i], nullptr, worker, nullptr)) die("cannot start worker threads");
}

static void pool_stop(void) {
    pthread_mutex_lock(&pool.mu);
    pool.stop = true;
    pthread_cond_broadcast(&pool.cv);
    pthread_mutex_unlock(&pool.mu);
    for (int i = 0; i < pool.n; i++) pthread_join(pool.th[i], nullptr);
    if (pool.exit) pool.exit();
}

typedef struct {
    void (*fn)(int, void *);
    void *ctx;
    int n;
    atomic_int next, live;
    pthread_mutex_t mu;
    pthread_cond_t cv;
} Par;

typedef struct {
    Job j;
    Par *p;
} ParJob;

static void par_run(Job *j) {
    Par *p = ((ParJob *)j)->p;
    for (int i; (i = atomic_fetch_add(&p->next, 1)) < p->n;) p->fn(i, p->ctx);
    pthread_mutex_lock(&p->mu);
    if (!--p->live) pthread_cond_signal(&p->cv);
    pthread_mutex_unlock(&p->mu);
}

static void parallel(int n, void (*fn)(int, void *), void *ctx) {
    ParJob j[LEN(pool.th) + 1];
    int k = MIN(pool.n + 1, MAX(n, 1));
    Par p = {.fn = fn, .ctx = ctx, .n = n, .live = k, .mu = PTHREAD_MUTEX_INITIALIZER, .cv = PTHREAD_COND_INITIALIZER};
    for (int i = 0; i < k; i++) {
        j[i] = (ParJob){{.run = par_run}, &p};
        if (i) submit(&j[i].j);
    }
    par_run(&j[0].j);
    pthread_mutex_lock(&p.mu);
    while (p.live) pthread_cond_wait(&p.cv, &p.mu);
    pthread_mutex_unlock(&p.mu);
}

typedef struct Block {
    struct Block *next;
    size_t n, cap;
    _Alignas(16) char d[];
} Block;
typedef Block *Arena;

static void *anew(Arena *a, size_t n) {
    n = (n + 15) & ~15ul;
    if (!*a || (*a)->n < n) {
        size_t c = MAX(n, 65536);
        Block *b = xalloc(sizeof *b + c);
        b->n = b->cap = c;
        b->next = *a;
        *a = b;
    }
    return (*a)->d + ((*a)->n -= n);
}

static void afree(Arena *a) {
    for (Block *b; (b = *a);) *a = b->next, free(b);
}

typedef struct J {
    struct J *next, *kid;
    char *k, *s;
    double n;
    char t;
} J;

static char *jstr(char **pp) {
    char *p = *pp, *o = p, *s = p;
    for (; *p && *p != '"'; p++) {
        if (*p != '\\') {
            *o++ = *p;
            continue;
        }
        if (!*++p) return nullptr;
        const char *e = strchr("n\nt\tr\rb\bf\f", *p);
        if (*p == 'u') {
            unsigned c;
            if (sscanf(p + 1, "%4x", &c) != 1 || !p[1] || !p[2] || !p[3] || !p[4]) return nullptr;
            p += 4;
            if (c && c < 0x80) *o++ = c;
            else if (c < 0x800) *o++ = 0xc0 | c >> 6, *o++ = 0x80 | (c & 63);
            else *o++ = 0xe0 | c >> 12, *o++ = 0x80 | (c >> 6 & 63), *o++ = 0x80 | (c & 63);
        } else *o++ = e && *p > 32 ? e[1] : *p;
    }
    if (!*p) return nullptr;
    *pp = p + 1;
    *o = 0;
    return s;
}

static J *jval(Arena *a, char **pp, int depth) {
    char *p = *pp + strspn(*pp, " \t\r\n");
    if (depth > 256) return nullptr;
    J *j = anew(a, sizeof *j);
    *j = (J){};
    if (*p == '{' || *p == '[') {
        char end = *p == '{' ? '}' : ']';
        j->t = *p++;
        for (J **q = &j->kid;; q = &(*q)->next) {
            p += strspn(p, " \t\r\n,");
            if (*p == end) break;
            char *k = nullptr;
            if (end == '}') {
                if (*p++ != '"' || !(k = jstr(&p))) return nullptr;
                p += strspn(p, " \t\r\n");
                if (*p++ != ':') return nullptr;
            }
            if (!(*q = jval(a, &p, depth + 1))) return nullptr;
            (*q)->k = k;
        }
        p++;
    } else if (*p == '"') {
        p++;
        j->t = 's';
        if (!(j->s = jstr(&p))) return nullptr;
    } else if (!strncmp(p, "true", 4)) j->t = 'n', j->n = 1, p += 4;
    else if (!strncmp(p, "false", 5)) j->t = 'n', p += 5;
    else if (!strncmp(p, "null", 4)) j->t = '0', p += 4;
    else {
        char *e;
        j->t = 'n';
        j->n = strtod(p, &e);
        if (e == p) return nullptr;
        p = e;
    }
    *pp = p;
    return j;
}

static J *json(Arena *a, char *s) { return s ? jval(a, &s, 0) : nullptr; }

static J *jget(const J *j, const char *k) {
    if (j && j->t == '{')
        for (J *i = j->kid; i; i = i->next)
            if (!strcmp(i->k, k)) return i;
    return nullptr;
}

static const char *js(const J *j, const char *k) {
    j = jget(j, k);
    return j && j->t == 's' ? j->s : nullptr;
}

static double jnum(const J *j, const char *k, double d) {
    j = jget(j, k);
    return j && j->t == 'n' ? j->n : d;
}

static char *slurp(const char *path, size_t *len) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    struct stat st;
    if (fd < 0) return nullptr;
    if (fstat(fd, &st)) return close(fd), nullptr;
    char *b = xalloc(st.st_size + 1);
    ssize_t n = 0, r;
    while (n < st.st_size && (r = read(fd, b + n, st.st_size - n)) > 0) n += r;
    close(fd);
    if (len) *len = n;
    return b;
}

static void mkdirs(const char *file) {
    char *p = fmt("%s", file);
    for (char *q = p + 1; (q = strchr(q, '/')); *q++ = '/') {
        *q = 0;
        if (mkdir(p, 0755) && errno != EEXIST) die("cannot create %s: %s", p, strerror(errno));
    }
    free(p);
}

static bool sha1_ok(const char *path, const char *want) {
    u8 h[EVP_MAX_MD_SIZE], b[65536];
    char hex[41];
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    EVP_MD_CTX *c = EVP_MD_CTX_new();
    EVP_DigestInit_ex(c, EVP_sha1(), nullptr);
    for (ssize_t n; (n = read(fd, b, sizeof b)) > 0;) EVP_DigestUpdate(c, b, n);
    EVP_DigestFinal_ex(c, h, nullptr);
    EVP_MD_CTX_free(c);
    close(fd);
    for (int i = 0; i < 20; i++) sprintf(hex + i * 2, "%02x", h[i]);
    return !strcmp(hex, want);
}

typedef struct {
    char *path, *url, sha[41];
    i64 size;
    int tries;
    FILE *f;
    bool ok;
} Dl;

static struct {
    _Atomic i64 done, total;
    atomic_int state, files;
    _Atomic(const char *) err;
} dl;

static size_t on_body(char *p, size_t s, size_t n, void *u) {
    dl.done += n;
    return fwrite(p, s, n, u);
}

static void check_one(int i, void *u) {
    Dl *d = (Dl *)u + i;
    struct stat st;
    d->ok = !stat(d->path, &st) && (!d->size || st.st_size == d->size) && sha1_ok(d->path, d->sha);
}

static CURL *dl_begin(Dl *d, CURL *e) {
    char *part = fmt("%s.part", d->path);
    mkdirs(d->path);
    d->f = fopen(part, "ab");
    free(part);
    if (!d->f) return nullptr;
    fseek(d->f, 0, SEEK_END);
    if (!e) e = curl_easy_init();
    curl_easy_reset(e);
    curl_easy_setopt(e, CURLOPT_URL, d->url);
    curl_easy_setopt(e, CURLOPT_PROTOCOLS_STR, "https");
    curl_easy_setopt(e, CURLOPT_FAILONERROR, 1L);
    curl_easy_setopt(e, CURLOPT_WRITEFUNCTION, on_body);
    curl_easy_setopt(e, CURLOPT_WRITEDATA, d->f);
    curl_easy_setopt(e, CURLOPT_RESUME_FROM_LARGE, (curl_off_t)ftell(d->f));
    curl_easy_setopt(e, CURLOPT_LOW_SPEED_LIMIT, 1L);
    curl_easy_setopt(e, CURLOPT_LOW_SPEED_TIME, 30L);
    curl_easy_setopt(e, CURLOPT_CONNECTTIMEOUT, 15L);
    curl_easy_setopt(e, CURLOPT_PIPEWAIT, 1L);
    curl_easy_setopt(e, CURLOPT_NOSIGNAL, 1L);
    curl_easy_setopt(e, CURLOPT_PRIVATE, d);
    return e;
}

static bool download(Dl *d, int n) {
    parallel(n, check_one, d);
    CURLM *m = curl_multi_init();
    curl_multi_setopt(m, CURLMOPT_MAX_HOST_CONNECTIONS, 8L);
    int next = 0, live = 0;
    bool ok = true;
    for (int i = 0; i < n; i++)
        if (!d[i].ok) atomic_fetch_add(&dl.total, d[i].size), atomic_fetch_add(&dl.files, 1);
    do {
        for (; next < n && live < 64 && ok; next++) {
            if (d[next].ok) continue;
            CURL *e = dl_begin(d + next, nullptr);
            if (!e) ok = false;
            else curl_multi_add_handle(m, e), live++;
        }
        int running, left;
        curl_multi_perform(m, &running);
        for (CURLMsg *g; (g = curl_multi_info_read(m, &left));) {
            CURL *e = g->easy_handle;
            CURLcode r = g->data.result;
            Dl *t;
            curl_easy_getinfo(e, CURLINFO_PRIVATE, &t);
            curl_multi_remove_handle(m, e);
            char *part = fmt("%s.part", t->path);
            bool wrote = !fclose(t->f);
            t->ok = wrote && sha1_ok(part, t->sha) && !rename(part, t->path);
            if (!t->ok && (r == CURLE_OK || r == CURLE_RANGE_ERROR || r == CURLE_HTTP_RETURNED_ERROR)) unlink(part);
            free(part);
            if (t->ok) dl.files--;
            if (!t->ok && ++t->tries < 4 && dl_begin(t, e)) curl_multi_add_handle(m, e);
            else {
                curl_easy_cleanup(e);
                live--;
                ok &= t->ok;
            }
        }
        if (live) curl_multi_poll(m, nullptr, 0, 100, nullptr);
    } while (live || (ok && next < n));
    curl_multi_cleanup(m);
    return ok;
}

typedef struct {
    char *p;
    size_t n;
    long code;
} Resp;

static size_t on_mem(char *p, size_t s, size_t n, void *u) {
    Resp *r = u;
    if (r->n + s * n > 64 << 20) return 0;
    char *q = realloc(r->p, r->n + s * n + 1);
    if (!q) return 0;
    r->p = q;
    memcpy(q + r->n, p, s * n);
    q[r->n += s * n] = 0;
    return s * n;
}

static Resp http(const char *url, const char *body, const char *type, const char *bearer) {
    Resp r = {};
    CURL *e = curl_easy_init();
    struct curl_slist *h = curl_slist_append(nullptr, "Accept: application/json");
    if (type) {
        char *t = fmt("Content-Type: %s", type);
        h = curl_slist_append(h, t);
        free(t);
    }
    if (bearer) {
        char *t = fmt("Authorization: Bearer %s", bearer);
        h = curl_slist_append(h, t);
        OPENSSL_cleanse(t, strlen(t));
        free(t);
    }
    curl_easy_setopt(e, CURLOPT_URL, url);
    curl_easy_setopt(e, CURLOPT_PROTOCOLS_STR, "https");
    curl_easy_setopt(e, CURLOPT_HTTPHEADER, h);
    curl_easy_setopt(e, CURLOPT_WRITEFUNCTION, on_mem);
    curl_easy_setopt(e, CURLOPT_WRITEDATA, &r);
    curl_easy_setopt(e, CURLOPT_TIMEOUT, 60L);
    curl_easy_setopt(e, CURLOPT_NOSIGNAL, 1L);
    if (body) curl_easy_setopt(e, CURLOPT_POSTFIELDS, body);
    if (curl_easy_perform(e) == CURLE_OK) curl_easy_getinfo(e, CURLINFO_RESPONSE_CODE, &r.code);
    curl_slist_free_all(h);
    curl_easy_cleanup(e);
    return r;
}

static void wipe(char **s) {
    if (*s) OPENSSL_cleanse(*s, strlen(*s));
    free(*s);
    *s = nullptr;
}

static Dl entry(const J *j, char *path) {
    Dl d = {.path = path, .size = (i64)jnum(j, "size", 0)};
    const char *u = js(j, "url"), *s = js(j, "sha1");
    if (!s) s = js(j, "hash");
    if (s) snprintf(d.sha, sizeof d.sha, "%s", s);
    if (u) d.url = fmt("%s", u);
    return d;
}

static void dl_free(Dl *d, int n) {
    for (int i = 0; i < n; i++) free(d[i].path), free(d[i].url);
}

enum { DL_IDLE, DL_BUSY, DL_READY };

static const char *fetch_core(void) {
    char *vp = fmt("%s/versions/" VERSION ".json", home);
    Arena a = nullptr;
    const char *err = nullptr;
    Resp r = http(MANIFEST, nullptr, nullptr, nullptr);
    if (r.code == 200) {
        J *m = jget(json(&a, r.p), "versions"), *v = m ? m->kid : nullptr;
        while (v && (!js(v, "id") || strcmp(js(v, "id"), VERSION))) v = v->next;
        Dl d = entry(v, fmt("%s", vp));
        if (!v || !d.url) err = "Mojang's manifest does not list " VERSION;
        else if (!download(&d, 1)) err = "Could not download " VERSION " metadata";
        dl_free(&d, 1);
    } else if (access(vp, R_OK)) err = "Cannot reach Mojang's version manifest";
    if (!err) {
        char *s = slurp(vp, nullptr);
        J *v = json(&a, s);
        Dl d[] = {entry(jget(jget(v, "downloads"), "client"), fmt("%s/versions/" VERSION ".jar", home)),
                  entry(jget(v, "assetIndex"), fmt("%s/assets/index.json", home))};
        if (!d[0].url || !d[1].url) err = "Version metadata is damaged";
        else if (!download(d, 2)) err = "Could not download the official client files";
        dl_free(d, 2);
        afree(&a);
        free(s);
    }
    afree(&a);
    free(r.p);
    free(vp);
    return err;
}

static bool fetch_objects(void) {
    char *p = fmt("%s/assets/index.json", home), *s = slurp(p, nullptr);
    Arena a = nullptr;
    J *o = jget(json(&a, s), "objects");
    int n = 0;
    for (J *i = o ? o->kid : nullptr; i; i = i->next) n++;
    Dl *d = xalloc(n * sizeof *d);
    n = 0;
    for (J *i = o ? o->kid : nullptr; i; i = i->next) {
        const char *h = js(i, "hash");
        if (!h || strlen(h) != 40 || strspn(h, "0123456789abcdef") != 40) continue;
        d[n] = entry(i, fmt("%s/assets/objects/%.2s/%s", home, h, h));
        d[n++].url = fmt("https://resources.download.minecraft.net/%.2s/%s", h, h);
    }
    bool ok = n && download(d, n);
    dl_free(d, n);
    free(d);
    afree(&a);
    free(s);
    free(p);
    return ok;
}

typedef struct {
    const u8 *name;
    u32 off, csize, size;
    u16 nlen, method;
} Zent;

static struct {
    u8 *d;
    size_t n;
    Zent *e;
    u32 *h, mask;
    int count;
} jar;

static u32 hash(const void *p, size_t n) {
    u32 h = 2166136261u;
    for (const u8 *s = p; n--;) h = (h ^ *s++) * 16777619u;
    return h;
}

static u32 le(const u8 *p, int n) {
    u32 v = 0;
    while (n--) v = v << 8 | p[n];
    return v;
}

static bool jar_open(void) {
    char *path = fmt("%s/versions/" VERSION ".jar", home);
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    struct stat st;
    free(path);
    if (fd < 0 || fstat(fd, &st) || st.st_size < 22) return false;
    jar.n = st.st_size;
    jar.d = mmap(nullptr, jar.n, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (jar.d == MAP_FAILED) return false;
    const u8 *e = jar.d + jar.n - 22;
    while (e > jar.d && le(e, 4) != 0x06054b50) e--;
    if (e == jar.d) return false;
    jar.count = le(e + 10, 2);
    for (jar.mask = 1; jar.mask < (u32)jar.count * 2; jar.mask *= 2);
    jar.h = xalloc(jar.mask-- * sizeof *jar.h);
    jar.e = xalloc(jar.count * sizeof *jar.e);
    size_t p = le(e + 16, 4);
    for (int i = 0; i < jar.count; i++) {
        const u8 *c = jar.d + p;
        if (p + 46 > jar.n || le(c, 4) != 0x02014b50) return false;
        jar.e[i] = (Zent){c + 46, le(c + 42, 4), le(c + 20, 4), le(c + 24, 4), le(c + 28, 2), le(c + 10, 2)};
        p += 46 + le(c + 28, 2) + le(c + 30, 2) + le(c + 32, 2);
        if (p > jar.n) return false;
        u32 h = hash(c + 46, jar.e[i].nlen) & jar.mask;
        while (jar.h[h]) h = (h + 1) & jar.mask;
        jar.h[h] = i + 1;
    }
    return true;
}

static char *jar_get(const char *name, size_t *len) {
    size_t nl = strlen(name);
    for (u32 h = hash(name, nl) & jar.mask; jar.h[h]; h = (h + 1) & jar.mask) {
        Zent *e = jar.e + jar.h[h] - 1;
        if (e->nlen != nl || memcmp(e->name, name, nl)) continue;
        const u8 *l = jar.d + e->off;
        if (e->off + 30ul > jar.n) return nullptr;
        l += 30 + le(l + 26, 2) + le(l + 28, 2);
        if (l + e->csize > jar.d + jar.n) return nullptr;
        char *o = xalloc(e->size + 1ul);
        if (!e->method) memcpy(o, l, MIN(e->size, e->csize));
        else {
            struct libdeflate_decompressor *z = libdeflate_alloc_decompressor();
            int r = libdeflate_deflate_decompress(z, l, e->csize, o, e->size, nullptr);
            libdeflate_free_decompressor(z);
            if (r) return free(o), nullptr;
        }
        if (len) *len = e->size;
        return o;
    }
    return nullptr;
}

static const char *bare(const char *id) {
    const char *c = id ? strchr(id, ':') : nullptr;
    return c ? c + 1 : id;
}

static J *jar_json(Arena *a, const char *f, const char *id) {
    char *p = fmt(f, bare(id)), *s = jar_get(p, nullptr);
    free(p);
    if (!s) return nullptr;
    size_t n = strlen(s) + 1;
    char *c = memcpy(anew(a, n), s, n);
    free(s);
    return json(a, c);
}

static struct {
    J **h;
    u32 mask;
    Arena mem;
} objects, words;

static void index_keys(typeof(objects) *t, J *o) {
    u32 n = 1;
    for (J *k = o ? o->kid : nullptr; k; k = k->next) n++;
    for (t->mask = 1; t->mask < n * 2; t->mask *= 2);
    free(t->h);
    t->h = xalloc(t->mask-- * sizeof *t->h);
    for (J *k = o ? o->kid : nullptr; k; k = k->next) {
        u32 h = hash(k->k, strlen(k->k)) & t->mask;
        while (t->h[h]) h = (h + 1) & t->mask;
        t->h[h] = k;
    }
}

static const J *find_key(const typeof(objects) *t, const char *k) {
    for (u32 h = hash(k, strlen(k)) & t->mask; t->h && t->h[h]; h = (h + 1) & t->mask)
        if (!strcmp(t->h[h]->k, k)) return t->h[h];
    return nullptr;
}

static char *data_get(const char *name, size_t *len) {
    const char *h = js(find_key(&objects, name + 7), "hash");
    char *p = h ? fmt("%s/assets/objects/%.2s/%s", home, h, h) : nullptr, *d = p ? slurp(p, len) : nullptr;
    free(p);
    return d ? d : jar_get(name, len);
}

static void data_init(void) {
    char *p = fmt("%s/assets/index.json", home), *s = slurp(p, nullptr);
    index_keys(&objects, jget(json(&objects.mem, s), "objects"));
    index_keys(&words, jar_json(&words.mem, "assets/minecraft/lang/%s.json", "en_us"));
    free(p);
}

static const char *tr(const char *key) {
    const J *w = find_key(&words, key);
    return w && w->t == 's' ? w->s : key;
}

[[gnu::format(printf, 1, 2)]] static const char *strf(const char *f, ...) {
    static char ring[16][512];
    static int at;
    char *b = ring[at++ % LEN(ring)];
    va_list v;
    va_start(v, f);
    vsnprintf(b, sizeof *ring, f, v);
    va_end(v);
    return b;
}

static const char *trs(const char *key, const char *a, const char *b) {
    char o[512];
    size_t n = 0;
    int k = 0;
    for (const char *s = tr(key); *s && n + 1 < sizeof o; s++) {
        const char *v = nullptr;
        if (s[0] == '%' && s[1] == '%') s++;
        else if (s[0] == '%' && s[1] == 's') v = k++ ? b : a, s++;
        else if (s[0] == '%' && s[1] && s[2] == '$' && s[3]) v = s[1] == '1' ? a : b, s += 3;
        if (v) n += snprintf(o + n, sizeof o - n, "%s", v), n = MIN(n, sizeof o - 1);
        else o[n++] = *s;
    }
    o[n] = 0;
    return strf("%s", o);
}

enum { AUTH_OUT, AUTH_BUSY, AUTH_IN, AUTH_ERR };
static struct {
    atomic_int state;
    atomic_bool cancel;
    char name[32], uuid[40], msg[256];
    char *token;
    double until;
} auth;

static const SecretSchema schema = {"dev.whisker.token", SECRET_SCHEMA_NONE, {{"account", SECRET_SCHEMA_ATTRIBUTE_STRING}, {}}, 0, 0, 0, 0, 0, 0, 0, 0};

static const char *client_id(void) {
    const char *e = getenv("WHISKER_CLIENT_ID");
    return e && *e ? e : WHISKER_CLIENT_ID;
}

static void b64url(const u8 *in, int n, char *out) {
    EVP_EncodeBlock((u8 *)out, in, n);
    for (char *p = out; *p; p++) {
        if (*p == '+') *p = '-';
        if (*p == '/') *p = '_';
        if (*p == '=') *p = 0;
    }
}

static void challenge(const char *verifier, char out[64]) {
    u8 h[32];
    EVP_Digest(verifier, strlen(verifier), h, nullptr, EVP_sha256(), nullptr);
    b64url(h, 32, out);
}

static bool query(const char *req, const char *key, char *out, size_t cap) {
    const char *p = strchr(req, '?'), *end = p ? p + strcspn(p, " \r\n") : nullptr;
    size_t kl = strlen(key), n = 0;
    while (p && p < end) {
        p++;
        if (!strncmp(p, key, kl) && p[kl] == '=') {
            for (p += kl + 1; p < end && *p != '&' && n + 1 < cap; p++) {
                unsigned c;
                if (*p == '%' && sscanf(p + 1, "%2x", &c) == 1) out[n++] = c, p += 2;
                else out[n++] = *p;
            }
            out[n] = 0;
            return true;
        }
        p = memchr(p, '&', end - p);
    }
    return false;
}

static char *esc(const char *s) {
    char *e = curl_easy_escape(nullptr, s, 0), *r = fmt("%s", e);
    curl_free(e);
    return r;
}

static char *authorize_url(const char *id, int port, const char *chal, const char *state) {
    char *i = esc(id);
    char *u = fmt("https://login.live.com/oauth20_authorize.srf?client_id=%s&response_type=code"
                  "&redirect_uri=http%%3A%%2F%%2Flocalhost%%3A%d&scope=XboxLive.signin%%20offline_access"
                  "&code_challenge=%s&code_challenge_method=S256&state=%s", i, port, chal, state);
    free(i);
    return u;
}

static const char PAGE[] =
    "HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=utf-8\r\nConnection: close\r\n\r\n"
    "<!doctype html><title>Whisker</title><body style='background:#1e1e2e;color:#cdd6f4;font:20px system-ui;"
    "display:grid;place-content:center;height:90vh;text-align:center'><h1 style='color:#cba6f7'>Whisker</h1>"
    "<p>You can close this tab and return to Whisker.";

static const char *browser_login(char **refresh, char **access_) {
    static char err[200];
    u8 rnd[48];
    char ver[72], st[24], chal[64], req[8192], code[4096], got[64];
    if (RAND_bytes(rnd, 48) != 1) return "No secure randomness available";
    b64url(rnd, 48, ver);
    RAND_bytes(rnd, 15);
    b64url(rnd, 15, st);
    challenge(ver, chal);
    int s = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    struct sockaddr_in ad = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t al = sizeof ad;
    if (s < 0 || bind(s, (void *)&ad, al) || listen(s, 4) || getsockname(s, (void *)&ad, &al)) {
        if (s >= 0) close(s);
        return "Cannot listen for the sign-in response";
    }
    int port = ntohs(ad.sin_port);
    char *url = authorize_url(client_id(), port, chal, st);
    pid_t pid;
    int sp = posix_spawnp(&pid, "xdg-open", nullptr, nullptr, (char *[]){"xdg-open", url, nullptr}, environ);
    free(url);
    if (sp) return close(s), "Cannot open your browser (xdg-open is missing)";
    const char *e = "Sign-in timed out";
    for (double end = now() + 300; now() < end;) {
        if (auth.cancel) {
            e = "Sign-in cancelled";
            break;
        }
        struct pollfd p = {s, POLLIN, 0};
        if (poll(&p, 1, 200) < 1) continue;
        int c = accept4(s, nullptr, nullptr, SOCK_CLOEXEC);
        if (c < 0) continue;
        setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &(struct timeval){.tv_sec = 5}, sizeof(struct timeval));
        ssize_t n = recv(c, req, sizeof req - 1, 0);
        req[MAX(n, 0)] = 0;
        bool mine = query(req, "state", got, sizeof got) && !strcmp(got, st);
        if (mine) send(c, PAGE, sizeof PAGE - 1, MSG_NOSIGNAL);
        close(c);
        if (!mine) continue;
        e = query(req, "code", code, sizeof code) ? nullptr : "Microsoft sign-in was declined";
        break;
    }
    close(s);
    if (e) return e;
    char *i = esc(client_id()), *cd = esc(code);
    char *body = fmt("client_id=%s&grant_type=authorization_code&code=%s&code_verifier=%s&redirect_uri=http%%3A%%2F%%2Flocalhost%%3A%d", i, cd, ver, port);
    Resp r = http("https://login.live.com/oauth20_token.srf", body, "application/x-www-form-urlencoded", nullptr);
    wipe(&body);
    wipe(&cd);
    free(i);
    OPENSSL_cleanse(code, sizeof code);
    OPENSSL_cleanse(req, sizeof req);
    Arena a = nullptr;
    J *j = json(&a, r.p);
    const char *at = js(j, "access_token"), *rt = js(j, "refresh_token"), *de = js(j, "error");
    if (at && rt) *access_ = fmt("%s", at), *refresh = fmt("%s", rt);
    else snprintf(err, sizeof err, "Microsoft rejected the sign-in (%s)", de ? de : "no response"), e = err;
    afree(&a);
    if (r.p) OPENSSL_cleanse(r.p, r.n);
    free(r.p);
    return e;
}

static const char *xerr(double x) {
    switch ((i64)x) {
    case 2148916233: return "This Microsoft account has no Xbox profile yet";
    case 2148916235: return "Xbox Live is not available in your region";
    case 2148916238: return "Child accounts must be added to a family first";
    }
    return "Xbox Live refused the sign-in";
}

static const char *minecraft_login(const char *ms) {
    const char *e = nullptr;
    Arena a = nullptr;
    Resp x = {}, s = {}, m = {}, o = {}, p = {};
    char *b = fmt("{\"Properties\":{\"AuthMethod\":\"RPS\",\"SiteName\":\"user.auth.xboxlive.com\",\"RpsTicket\":\"d=%s\"},"
                  "\"RelyingParty\":\"http://auth.xboxlive.com\",\"TokenType\":\"JWT\"}", ms);
    x = http("https://user.auth.xboxlive.com/user/authenticate", b, "application/json", nullptr);
    wipe(&b);
    const char *t = js(json(&a, x.p), "Token");
    if (!t) e = "Xbox Live did not accept the Microsoft account";
    if (!e) {
        b = fmt("{\"Properties\":{\"SandboxId\":\"RETAIL\",\"UserTokens\":[\"%s\"]},"
                "\"RelyingParty\":\"rp://api.minecraftservices.com/\",\"TokenType\":\"JWT\"}", t);
        s = http("https://xsts.auth.xboxlive.com/xsts/authorize", b, "application/json", nullptr);
        wipe(&b);
        J *j = json(&a, s.p), *xui = jget(jget(j, "DisplayClaims"), "xui");
        const char *xt = js(j, "Token"), *uhs = xui ? js(xui->kid, "uhs") : nullptr;
        if (!xt || !uhs) e = xerr(jnum(j, "XErr", 0));
        else {
            b = fmt("{\"identityToken\":\"XBL3.0 x=%s;%s\"}", uhs, xt);
            m = http("https://api.minecraftservices.com/authentication/login_with_xbox", b, "application/json", nullptr);
            wipe(&b);
        }
    }
    J *g = e ? nullptr : json(&a, m.p);
    const char *mc = js(g, "access_token");
    double until = now() + jnum(g, "expires_in", 0) - 600;
    if (!e && !mc) e = m.code == 403 ? "This client ID is not approved for Minecraft sign-in yet" : "Minecraft Services refused the sign-in";
    if (!e) {
        o = http("https://api.minecraftservices.com/entitlements/mcstore", nullptr, nullptr, mc);
        J *it = jget(json(&a, o.p), "items");
        bool own = false;
        for (J *i = it ? it->kid : nullptr; i; i = i->next) {
            const char *n = js(i, "name");
            own |= n && (!strcmp(n, "game_minecraft") || !strcmp(n, "product_minecraft"));
        }
        if (!own) e = "This account does not own Minecraft: Java Edition";
    }
    if (!e) {
        p = http("https://api.minecraftservices.com/minecraft/profile", nullptr, nullptr, mc);
        J *j = json(&a, p.p);
        if (!js(j, "name") || !js(j, "id")) e = "This account has no Minecraft profile yet";
        else {
            snprintf(auth.name, sizeof auth.name, "%s", js(j, "name"));
            snprintf(auth.uuid, sizeof auth.uuid, "%s", js(j, "id"));
            wipe(&auth.token);
            auth.token = fmt("%s", mc);
            auth.until = until;
        }
    }
    for (Block *q = a; q; q = q->next) OPENSSL_cleanse(q->d, q->cap);
    afree(&a);
    Resp *all[] = {&x, &s, &m, &o, &p};
    for (int i = 0; i < 5; i++) {
        if (all[i]->p) OPENSSL_cleanse(all[i]->p, all[i]->n);
        free(all[i]->p);
    }
    return e;
}

static void *auth_main(void *arg) {
    bool interactive = arg != nullptr;
    char *at = nullptr, *rt = nullptr;
    const char *e = nullptr;
    char *old = secret_password_lookup_sync(&schema, nullptr, nullptr, "account", "default", nullptr);
    if (old) {
        char *i = esc(client_id()), *o = esc(old);
        char *b = fmt("client_id=%s&grant_type=refresh_token&refresh_token=%s&scope=XboxLive.signin%%20offline_access", i, o);
        Resp r = http("https://login.live.com/oauth20_token.srf", b, "application/x-www-form-urlencoded", nullptr);
        wipe(&b);
        wipe(&o);
        free(i);
        secret_password_free(old);
        Arena a = nullptr;
        J *j = json(&a, r.p);
        if (js(j, "access_token")) {
            at = fmt("%s", js(j, "access_token"));
            if (js(j, "refresh_token")) rt = fmt("%s", js(j, "refresh_token"));
        } else if (r.code == 400) secret_password_clear_sync(&schema, nullptr, nullptr, "account", "default", nullptr);
        afree(&a);
        if (r.p) OPENSSL_cleanse(r.p, r.n);
        free(r.p);
    }
    if (!at && !interactive) {
        auth.state = AUTH_OUT;
        return nullptr;
    }
    if (!at) e = browser_login(&rt, &at);
    if (!e && rt && !secret_password_store_sync(&schema, SECRET_COLLECTION_DEFAULT, "Whisker sign-in", rt, nullptr, nullptr, "account", "default", nullptr))
        fputs("whisker: no system keyring, you will sign in again next time\n", stderr);
    if (!e) e = minecraft_login(at);
    wipe(&at);
    wipe(&rt);
    if (e) snprintf(auth.msg, sizeof auth.msg, "%s", e);
    auth.state = e ? AUTH_ERR : AUTH_IN;
    return nullptr;
}

static void auth_start(bool interactive) {
    static pthread_t t;
    if (!*client_id()) {
        snprintf(auth.msg, sizeof auth.msg, "No Microsoft client ID is configured (see README)");
        auth.state = interactive ? AUTH_ERR : AUTH_OUT;
        return;
    }
    auth.cancel = false;
    auth.state = AUTH_BUSY;
    if (pthread_create(&t, nullptr, auth_main, interactive ? &auth : nullptr)) die("cannot start sign-in");
    pthread_detach(t);
}

static void auth_forget(void) {
    secret_password_clear(&schema, nullptr, nullptr, nullptr, "account", "default", nullptr);
    wipe(&auth.token);
    *auth.name = *auth.uuid = 0;
    auth.state = AUTH_OUT;
}

static void *fetch_main(void *arg) {
    if (now() > auth.until) {
        auth.state = AUTH_BUSY;
        auth_main(nullptr);
    }
    const char *e = auth.state == AUTH_IN ? fetch_core() : "Your sign-in expired, sign in again";
    if (!e && !fetch_objects()) e = "Some files could not be downloaded, press Play to continue";
    dl.err = e;
    dl.state = e ? DL_IDLE : DL_READY;
    return arg;
}

static struct {
    GtkWidget *win, *face, *name, *note, *sign, *play, *bar;
    GPid game;
} hub;

static const char CSS[] =
    "window, headerbar { background: #1e1e2e; color: #cdd6f4; box-shadow: none; border: none; }"
    "headerbar button { color: #a6adc8; background: none; } headerbar button:hover { color: #cdd6f4; }"
    ".logo { color: #cba6f7; } .sub { color: #a6adc8; }"
    ".dock { background: #181825; padding: 18px 22px; } .note { color: #a6adc8; } .bad { color: #f38ba8; }"
    ".face { background: #45475a; color: #f5c2e7; border-radius: 0; min-width: 46px; min-height: 46px; }"
    "button.sign { background: #313244; color: #cdd6f4; border: none; border-radius: 0; padding: 10px 18px; box-shadow: none; }"
    "button.sign:hover { background: #45475a; }"
    "button.play { background: #a6e3a1; color: #11111b; border: none; border-radius: 0; padding: 12px 40px; box-shadow: none; }"
    "button.play:hover { background: #94e2d5; } button.play:disabled { background: #313244; color: #6c7086; } button:focus-visible { outline: 2px solid #b4befe; }"
    "progressbar trough { min-height: 6px; border-radius: 0; background: #313244; border: none; } progressbar progress { margin: 0; min-width: 2px; min-height: 6px; border-radius: 0; background: #cba6f7; border: none; }";

static const char FONT[] =
    "000000000000005f00000007000700147f147f14242a7f2a12231308646236495620500005030000001c2241000041221c002a1c7f1c2a08083e08080050300000080808080800606000002010080402"
    "3e5149453e00427f400042615149462141454b311814127f1027454545393c4a49493001710905033649494936064949291e003636000000563600000814224100141414141400412214080201510906"
    "324979413e7e1111117e7f494949363e414141227f4141221c7f494949417f090909013e4149497a7f0808087f00417f41002040413f017f081422417f404040407f020c027f7f0408107f3e4141413e"
    "7f090909063e4151215e7f09192946464949493101017f01013f4040403f1f2040201f7f2018207f631408146307087008076151494543007f41410002040810200041417f0004020102044040404040"
    "000102040020545454787f484444383844444420384444487f3854545418087e09010218a4a4a47c7f0804047800447d40002040443d007f1028440000417f40007c041804787c080404783844444438"
    "fc1824241818242418fc7c080404084854545420043f4440203c4040207c1c2040201c3c4030403c44281028444c9090907c4464544c44000836410000007f000000413608000804081008";

typedef struct {
    char s[256];
    int k, lines;
    bool bold;
} Pixels;

static void pixel_draw(GtkDrawingArea *a, cairo_t *c, int w, int h, gpointer u) {
    const Pixels *p = u;
    GdkRGBA col;
    gtk_widget_get_color(GTK_WIDGET(a), &col);
    gdk_cairo_set_source_rgba(c, &col);
    int adv = (6 + p->bold) * p->k, x = 0, y = p->lines > 1 && (int)strlen(p->s) * adv <= w ? h / 4 : 0;
    for (const char *q = p->s; *q; q++) {
        if (x && q[-1] == ' ' && x + (int)strcspn(q, " ") * adv > w && y + 18 * p->k <= h) x = 0, y += 10 * p->k;
        if (*q > ' ' && *q < 127)
            for (int i = 0; i < 5; i++) {
                unsigned m;
                sscanf(FONT + (*q - ' ') * 10 + i * 2, "%2x", &m);
                for (int j = 0; j < 8; j++)
                    if (m >> j & 1) cairo_rectangle(c, x + i * p->k, y + j * p->k, (1 + p->bold) * p->k, p->k);
            }
        x += adv;
    }
    cairo_set_antialias(c, CAIRO_ANTIALIAS_NONE);
    cairo_fill(c);
}

static void pixel_set(GtkWidget *w, const char *s) {
    Pixels *p = g_object_get_data(G_OBJECT(w), "pixels");
    if (!strcmp(p->s, s)) return;
    snprintf(p->s, sizeof p->s, "%s", s);
    if (p->lines == 1) gtk_drawing_area_set_content_width(GTK_DRAWING_AREA(w), (strlen(p->s) * (6 + p->bold) - 1) * p->k);
    gtk_accessible_update_property(GTK_ACCESSIBLE(w), GTK_ACCESSIBLE_PROPERTY_LABEL, p->s, -1);
    gtk_widget_queue_draw(w);
}

static GtkWidget *pixel_new(const char *css, int k, bool bold, int lines, const char *s) {
    GtkWidget *w = g_object_new(GTK_TYPE_DRAWING_AREA, "accessible-role", GTK_ACCESSIBLE_ROLE_LABEL, nullptr);
    Pixels *p = g_new0(Pixels, 1);
    p->k = k, p->bold = bold, p->lines = lines;
    g_object_set_data_full(G_OBJECT(w), "pixels", p, g_free);
    gtk_drawing_area_set_draw_func(GTK_DRAWING_AREA(w), pixel_draw, p, nullptr);
    gtk_drawing_area_set_content_height(GTK_DRAWING_AREA(w), (lines * 10 - 2) * k);
    if (css) gtk_widget_add_css_class(w, css);
    gtk_widget_set_halign(w, lines > 1 ? GTK_ALIGN_FILL : css ? GTK_ALIGN_START : GTK_ALIGN_CENTER), gtk_widget_set_valign(w, GTK_ALIGN_CENTER);
    pixel_set(w, s);
    return w;
}

static GtkWidget *pixel_button(const char *css, int k, const char *s, void (*fn)(void)) {
    GtkWidget *b = gtk_button_new();
    gtk_button_set_child(GTK_BUTTON(b), pixel_new(nullptr, k, true, 1, s));
    gtk_widget_add_css_class(b, css), gtk_widget_set_valign(b, GTK_ALIGN_CENTER);
    g_signal_connect(b, "clicked", fn, nullptr);
    return b;
}

static void hub_scene(GtkDrawingArea *a, cairo_t *c, int w, int h, gpointer u) {
    (void)a, (void)u;
    static const u32 col[] = {0x313244, 0x292a3c, 0x181825};
    cairo_set_source_rgb(c, .976, .886, .686);
    cairo_rectangle(c, w * .8, h * .16, 44, 44), cairo_fill(c);
    for (int i = 0; i < 3; i++) {
        gdk_cairo_set_source_rgba(c, &(GdkRGBA){(col[i] >> 16) / 255.f, (col[i] >> 8 & 255) / 255.f, (col[i] & 255) / 255.f, 1});
        for (int x = 0; x < w; x += 22) {
            double t = x / 22 * .23 + i * 2.1, y = h * (.62 + i * .13) + round((sin(t) + sin(t * 2.3 + i) * .6) * 2) * 11;
            cairo_rectangle(c, x, y, 22, h - y);
        }
        cairo_fill(c);
    }
}

static void game_done(GPid pid, int status, gpointer u) {
    (void)u;
    g_spawn_close_pid(pid);
    hub.game = 0;
    if (status) dl.err = "Whisker stopped unexpectedly, run it from a terminal to see why";
    gtk_window_present(GTK_WINDOW(hub.win));
}

static void game_launch(void) {
    int p[2];
    if (pipe2(p, O_CLOEXEC)) {
        dl.err = "Cannot start the game";
        return;
    }
    char *s = fmt("%s\n%s\n%s\n", auth.name, auth.uuid, auth.token);
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, p[0], 3);
    if (write(p[1], s, strlen(s)) != (ssize_t)strlen(s) || posix_spawn(&hub.game, "/proc/self/exe", &fa, nullptr, (char *[]){"whisker", "--play", nullptr}, environ)) hub.game = 0, dl.err = "Cannot start the game";
    else g_child_watch_add(hub.game, game_done, nullptr), gtk_widget_set_visible(hub.win, false);
    posix_spawn_file_actions_destroy(&fa);
    close(p[0]), close(p[1]);
    wipe(&s);
}

static void on_play(void) {
    pthread_t t;
    if (auth.state != AUTH_IN || dl.state == DL_BUSY || hub.game) return;
    dl.done = dl.total = dl.files = 0;
    dl.err = nullptr;
    dl.state = DL_BUSY;
    if (pthread_create(&t, nullptr, fetch_main, nullptr)) die("cannot start downloads");
    pthread_detach(t);
}

static void on_sign(void) {
    int s = auth.state;
    if (s == AUTH_BUSY) auth.cancel = true;
    else if (s == AUTH_IN) auth_forget();
    else auth_start(true);
}

static gboolean hub_tick(gpointer u) {
    int a = auth.state;
    if (dl.state == DL_READY) {
        dl.state = DL_IDLE;
        game_launch();
    }
    bool in = a == AUTH_IN, busy = dl.state == DL_BUSY;
    const char *e = dl.err;
    char first[2] = {in ? *auth.name : '?'}, *t;
    i64 done = dl.done, total = dl.total;
    if (busy && dl.files) t = fmt("Downloading Minecraft " VERSION ": %lld of %lld MB", (long long)(MIN(done, total) >> 20), (long long)((total >> 20) + 1));
    else if (busy) t = fmt("Checking game files");
    else if (a == AUTH_ERR) t = fmt("%s", auth.msg);
    else if (e) t = fmt("%s", e);
    else t = fmt("%s", in ? "Ready to play" : a == AUTH_BUSY ? "Waiting for Microsoft, finish signing in in your browser" : "Sign in with the Microsoft account that owns Minecraft");
    pixel_set(hub.face, first);
    pixel_set(hub.name, in ? auth.name : "Not signed in");
    pixel_set(hub.note, t);
    free(t);
    (a == AUTH_ERR || (e && !busy) ? gtk_widget_add_css_class : gtk_widget_remove_css_class)(hub.note, "bad");
    pixel_set(gtk_button_get_child(GTK_BUTTON(hub.sign)), in ? "SIGN OUT" : a == AUTH_BUSY ? "CANCEL" : "SIGN IN");
    gtk_widget_set_sensitive(hub.sign, !busy);
    gtk_widget_set_sensitive(hub.play, in && !busy && !hub.game);
    gtk_widget_set_opacity(hub.bar, busy);
    gtk_progress_bar_set_fraction(GTK_PROGRESS_BAR(hub.bar), total ? MIN((double)done / total, 1) : 0);
    return u == nullptr;
}

static void hub_open(GtkApplication *app) {
    if (hub.win) {
        if (!hub.game) gtk_window_present(GTK_WINDOW(hub.win));
        return;
    }
    GtkCssProvider *css = gtk_css_provider_new();
    gtk_css_provider_load_from_string(css, CSS);
    gtk_style_context_add_provider_for_display(gdk_display_get_default(), GTK_STYLE_PROVIDER(css), GTK_STYLE_PROVIDER_PRIORITY_USER);
    hub.win = gtk_application_window_new(app);
    gtk_window_set_title(GTK_WINDOW(hub.win), "Whisker"), gtk_window_set_default_size(GTK_WINDOW(hub.win), 900, 560);
    GtkWidget *bar = gtk_header_bar_new(), *all = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0), *hero = gtk_overlay_new(), *art = gtk_drawing_area_new(), *title = gtk_box_new(GTK_ORIENTATION_VERTICAL, 20);
    GtkWidget *dock = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 14), *who = gtk_box_new(GTK_ORIENTATION_VERTICAL, 7);
    gtk_header_bar_set_title_widget(GTK_HEADER_BAR(bar), gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0)), gtk_window_set_titlebar(GTK_WINDOW(hub.win), bar);
    gtk_drawing_area_set_draw_func(GTK_DRAWING_AREA(art), hub_scene, nullptr, nullptr);
    gtk_widget_set_vexpand(hero, true), gtk_overlay_set_child(GTK_OVERLAY(hero), art), gtk_overlay_add_overlay(GTK_OVERLAY(hero), title);
    gtk_widget_set_halign(title, GTK_ALIGN_CENTER), gtk_widget_set_valign(title, GTK_ALIGN_CENTER), gtk_widget_set_margin_bottom(title, 110);
    GtkWidget *logo = pixel_new("logo", 9, true, 1, "WHISKER"), *sub = pixel_new("sub", 2, true, 1, "MINECRAFT: JAVA EDITION " VERSION), *tile = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0);
    gtk_widget_set_halign(logo, GTK_ALIGN_CENTER), gtk_widget_set_halign(sub, GTK_ALIGN_CENTER);
    gtk_box_append(GTK_BOX(title), logo), gtk_box_append(GTK_BOX(title), sub);
    gtk_widget_add_css_class(dock, "dock"), gtk_widget_set_hexpand(who, true), gtk_widget_set_valign(who, GTK_ALIGN_CENTER);
    hub.face = pixel_new(nullptr, 4, true, 1, ""), hub.name = pixel_new("name", 2, true, 1, ""), hub.note = pixel_new("note", 2, false, 2, ""), hub.bar = gtk_progress_bar_new();
    gtk_widget_add_css_class(tile, "face"), gtk_widget_set_valign(tile, GTK_ALIGN_CENTER), gtk_widget_set_hexpand(hub.face, true), gtk_box_append(GTK_BOX(tile), hub.face);
    gtk_widget_set_hexpand_set(tile, true);
    hub.sign = pixel_button("sign", 2, "", on_sign), hub.play = pixel_button("play", 4, "PLAY", on_play);
    gtk_box_append(GTK_BOX(who), hub.name), gtk_box_append(GTK_BOX(who), hub.note);
    gtk_box_append(GTK_BOX(dock), tile), gtk_box_append(GTK_BOX(dock), who), gtk_box_append(GTK_BOX(dock), hub.sign), gtk_box_append(GTK_BOX(dock), hub.play);
    gtk_box_append(GTK_BOX(all), hero), gtk_box_append(GTK_BOX(all), hub.bar), gtk_box_append(GTK_BOX(all), dock);
    gtk_window_set_child(GTK_WINDOW(hub.win), all);
    auth_start(false);
    hub_tick(nullptr);
    g_timeout_add(50, hub_tick, nullptr);
    gtk_window_present(GTK_WINDOW(hub.win));
}

static int launcher(void) {
    GtkApplication *app = gtk_application_new("dev.whisker.Launcher", G_APPLICATION_DEFAULT_FLAGS);
    g_signal_connect(app, "activate", G_CALLBACK(hub_open), nullptr);
    return g_application_run(G_APPLICATION(app), 0, nullptr);
}

static const char *session(void) {
    static char b[8192];
    size_t n = 0;
    for (ssize_t r; n < sizeof b - 1 && (r = read(3, b + n, sizeof b - 1 - n)) > 0;) n += r;
    close(3);
    char *save, *name = strtok_r(b, "\n", &save), *id = strtok_r(nullptr, "\n", &save), *token = strtok_r(nullptr, "\n", &save);
    if (!token) return "sign in with the launcher first: run whisker and press Play";
    Resp r = http("https://api.minecraftservices.com/minecraft/profile", nullptr, nullptr, token);
    Arena a = nullptr;
    const char *got = r.code == 200 ? js(json(&a, r.p), "id") : nullptr, *e = got && !strcmp(got, id) ? nullptr : "Minecraft Services did not confirm your sign-in";
    if (!e) snprintf(auth.name, sizeof auth.name, "%s", name), snprintf(auth.uuid, sizeof auth.uuid, "%s", id), auth.token = fmt("%s", token), auth.state = AUTH_IN;
    afree(&a);
    free(r.p);
    OPENSSL_cleanse(b, sizeof b);
    return e;
}

static const char PROPSETS[] =
"\nsnowy=true,false\naxis=x,y,z\nstage=0,1\nage=0,1,2,3,4;hanging=true,false;stage=0,1;waterlogged=true,false\n"
"level=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\ndusted=0,1,2,3\nwaterlogged=true,false\n"
"distance=1,2,3,4,5,6,7;persistent=true,false;waterlogged=true,false\nfacing=north,east,south,west,up,down;triggered=true,false\n"
"instrument=harp,basedrum,snare,hat,bass,flute,bell,guitar,chime,xylophone,iron_xylophone,cow_bell,didgeridoo,bit,banjo,pling,trumpet,trumpet_exposed,trumpet_oxidized,trumpet_weathered,zombie,skeleton,creeper,dragon,wither_skeleton,piglin,custom_head;note=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24;powered=true,false\n"
"facing=north,east,south,west;occupied=true,false;part=head,foot\n"
"powered=true,false;shape=north_south,east_west,ascending_east,ascending_west,ascending_north,ascending_south;waterlogged=true,false\n"
"extended=true,false;facing=north,east,south,west,up,down\nhalf=upper,lower\nfacing=north,east,south,west,up,down;short=true,false;type=normal,sticky\n"
"facing=north,east,south,west;half=top,bottom;shape=straight,inner_left,inner_right,outer_left,outer_right;waterlogged=true,false\n"
"type=top,bottom,double;waterlogged=true,false\nfacing=north,east,south,west,up,down;type=normal,sticky\nunstable=true,false\n"
"facing=north,east,south,west;slot_0_occupied=true,false;slot_1_occupied=true,false;slot_2_occupied=true,false;slot_3_occupied=true,false;slot_4_occupied=true,false;slot_5_occupied=true,false\n"
"facing=north,east,south,west;powered=true,false;side_chain=unconnected,right,center,left;waterlogged=true,false\nfacing=north,east,south,west\n"
"age=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;east=true,false;north=true,false;south=true,false;up=true,false;west=true,false\n"
"axis=x,y,z;creaking_heart_state=uprooted,dormant,awake;natural=true,false\n"
"facing=north,east,south,west;type=single,left,right;waterlogged=true,false\n"
"east=up,side,none;north=up,side,none;power=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;south=up,side,none;west=up,side,none\nage=0,1,2,3,4,5,6,7\n"
"moisture=0,1,2,3,4,5,6,7\nfacing=north,east,south,west;lit=true,false\nrotation=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;waterlogged=true,false\n"
"facing=north,east,south,west;half=upper,lower;hinge=left,right;open=true,false;powered=true,false\n"
"facing=north,east,south,west;waterlogged=true,false\n"
"shape=north_south,east_west,ascending_east,ascending_west,ascending_north,ascending_south,south_east,south_west,north_west,north_east;waterlogged=true,false\n"
"attached=true,false;rotation=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;waterlogged=true,false\n"
"face=floor,wall,ceiling;facing=north,east,south,west;powered=true,false\npowered=true,false\nlit=true,false\nlayers=1,2,3,4,5,6,7,8\n"
"east=none,low,tall;north=none,low,tall;south=none,low,tall;up=true,false;waterlogged=true,false;west=none,low,tall\n"
"age=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\nhas_record=true,false;playlist_mode=true,false\n"
"east=true,false;north=true,false;south=true,false;waterlogged=true,false;west=true,false\naxis=x,z\nbites=0,1,2,3,4,5,6\n"
"delay=1,2,3,4;facing=north,east,south,west;locked=true,false;powered=true,false\n"
"facing=north,east,south,west;half=top,bottom;open=true,false;powered=true,false;waterlogged=true,false\n"
"down=true,false;east=true,false;north=true,false;south=true,false;up=true,false;west=true,false\naxis=x,y,z;waterlogged=true,false\n"
"east=true,false;north=true,false;south=true,false;up=true,false;west=true,false\n"
"down=true,false;east=true,false;north=true,false;south=true,false;up=true,false;waterlogged=true,false;west=true,false\n"
"facing=north,east,south,west;in_wall=true,false;open=true,false;powered=true,false\nage=0,1,2,3\n"
"has_bottle_0=true,false;has_bottle_1=true,false;has_bottle_2=true,false\nlevel=1,2,3\neye=true,false;facing=north,east,south,west\n"
"age=0,1,2;facing=north,east,south,west\nage=0,1;facing=north,east,south,west\nattached=true,false;facing=north,east,south,west;powered=true,false\n"
"attached=true,false;disarmed=true,false;east=true,false;north=true,false;powered=true,false;south=true,false;west=true,false\n"
"conditional=true,false;facing=north,east,south,west,up,down\npowered=true,false;rotation=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
"facing=north,east,south,west;powered=true,false\npower=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
"facing=north,east,south,west;mode=compare,subtract;powered=true,false\ninverted=true,false;power=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
"enabled=true,false;facing=down,north,south,west,east\nlevel=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;waterlogged=true,false\n"
"rotation=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\nfacing=north,east,south,west,up,down\nage=0,1,2,3,4,5\nage=0,1\nage=0,1,2,3,4;half=upper,lower\n"
"facing=north,east,south,west,up,down;powered=true,false\nage=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25\n"
"eggs=1,2,3,4;hatch=0,1,2\nhatch=0,1,2\nfacing=north,east,south,west;hydration=0,1,2,3;waterlogged=true,false\npickles=1,2,3,4;waterlogged=true,false\n"
"age=0,1;leaves=none,small,large;stage=0,1\ndrag=true,false\nbottom=true,false;distance=0,1,2,3,4,5,6,7;waterlogged=true,false\n"
"facing=north,east,south,west,up,down;open=true,false\nface=floor,wall,ceiling;facing=north,east,south,west\n"
"facing=north,east,south,west;has_book=true,false;powered=true,false\n"
"attachment=floor,ceiling,single_wall,double_wall;facing=north,east,south,west;powered=true,false\nhanging=true,false;waterlogged=true,false\n"
"facing=north,east,south,west;lit=true,false;signal_fire=true,false;waterlogged=true,false\nmode=save,load,corner,data\n"
"orientation=down_east,down_north,down_south,down_west,up_east,up_north,up_south,up_west,west_up,east_up,north_up,south_up\n"
"mode=start,log,fail,accept\nlevel=0,1,2,3,4,5,6,7,8\nfacing=north,east,south,west;honey_level=0,1,2,3,4,5\ncharges=0,1,2,3,4\n"
"candles=1,2,3,4;lit=true,false;waterlogged=true,false\nfacing=north,east,south,west,up,down;waterlogged=true,false\n"
"potent_sulfur_state=dry,wet,dormant,erupting,continuous\n"
"power=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;sculk_sensor_phase=inactive,active,cooldown;waterlogged=true,false\n"
"facing=north,east,south,west;power=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15;sculk_sensor_phase=inactive,active,cooldown;waterlogged=true,false\n"
"bloom=true,false\ncan_summon=true,false;shrieking=true,false;waterlogged=true,false\nlit=true,false;powered=true,false\n"
"copper_golem_pose=standing,sitting,running,star;facing=north,east,south,west;waterlogged=true,false\n"
"facing=north,east,south,west,up,down;powered=true,false;waterlogged=true,false\n"
"attached=true,false;thickness=tip_merge,tip,frustum,middle,base;vertical_direction=up,down;waterlogged=true,false\n"
"thickness=tip_merge,tip,frustum,middle,base;vertical_direction=up,down;waterlogged=true,false\n"
"age=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25;berries=true,false\nberries=true,false\n"
"facing=north,east,south,west;flower_amount=1,2,3,4\nfacing=north,east,south,west;segment_amount=1,2,3,4\n"
"facing=north,east,south,west;tilt=none,unstable,partial,full;waterlogged=true,false\n"
"facing=north,east,south,west;half=upper,lower;waterlogged=true,false\ncracked=true,false;facing=north,east,south,west;waterlogged=true,false\n"
"crafting=true,false;orientation=down_east,down_north,down_south,down_west,up_east,up_north,up_south,up_west,west_up,east_up,north_up,south_up;triggered=true,false\n"
"ominous=true,false;trial_spawner_state=inactive,waiting_for_players,active,waiting_for_reward_ejection,ejecting_reward,cooldown\n"
"facing=north,east,south,west;ominous=true,false;vault_state=inactive,active,unlocking,ejecting\n"
"bottom=true,false;east=none,low,tall;north=none,low,tall;south=none,low,tall;west=none,low,tall\ntip=true,false\n";
static const char BLOCKS[] =
"air acr 0 0 0\nstone - 0 0 0\ngranite - 0 0 0\npolished_granite - 0 0 0\ndiorite - 0 0 0\npolished_diorite - 0 0 0\nandesite - 0 0 0\n"
"polished_andesite - 0 0 0\ngrass_block - 0 1 1\ndirt - 0 0 0\ncoarse_dirt - 0 0 0\npodzol - 0 1 1\ncobblestone - 0 0 0\noak_planks - 0 0 0\n"
"spruce_planks - 0 0 0\nbirch_planks - 0 0 0\njungle_planks - 0 0 0\nacacia_planks - 0 0 0\ncherry_planks - 0 0 0\ndark_oak_planks - 0 0 0\n"
"pale_oak_wood - 0 2 1\npale_oak_planks - 0 0 0\nmangrove_planks - 0 0 0\npoplar_planks - 0 0 0\nbamboo_planks - 0 0 0\nbamboo_mosaic - 0 0 0\n"
"oak_sapling c 0 3 0\nspruce_sapling c 0 3 0\nbirch_sapling c 0 3 0\njungle_sapling c 0 3 0\nacacia_sapling c 0 3 0\ncherry_sapling c 0 3 0\n"
"dark_oak_sapling c 0 3 0\npale_oak_sapling c 0 3 0\nmangrove_propagule c 0 4 5\npoplar_sapling c 0 3 0\nbedrock - 0 0 0\nwater cr 0 5 0\n"
"lava cr 15 5 0\nsand - 0 0 0\nsuspicious_sand - 0 6 0\nred_sand - 0 0 0\ngravel - 0 0 0\nsuspicious_gravel - 0 6 0\ngold_ore - 0 0 0\n"
"deepslate_gold_ore - 0 0 0\niron_ore - 0 0 0\ndeepslate_iron_ore - 0 0 0\ncoal_ore - 0 0 0\ndeepslate_coal_ore - 0 0 0\nnether_gold_ore - 0 0 0\n"
"oak_log - 0 2 1\nspruce_log - 0 2 1\nbirch_log - 0 2 1\njungle_log - 0 2 1\nacacia_log - 0 2 1\ncherry_log - 0 2 1\ndark_oak_log - 0 2 1\n"
"pale_oak_log - 0 2 1\nmangrove_log - 0 2 1\npoplar_log - 0 2 1\nmangrove_roots o 0 7 1\nmuddy_mangrove_roots - 0 2 1\nbamboo_block - 0 2 1\n"
"stripped_spruce_log - 0 2 1\nstripped_birch_log - 0 2 1\nstripped_jungle_log - 0 2 1\nstripped_acacia_log - 0 2 1\nstripped_cherry_log - 0 2 1\n"
"stripped_dark_oak_log - 0 2 1\nstripped_pale_oak_log - 0 2 1\nstripped_oak_log - 0 2 1\nstripped_mangrove_log - 0 2 1\nstripped_poplar_log - 0 2 1\n"
"stripped_bamboo_block - 0 2 1\noak_wood - 0 2 1\nspruce_wood - 0 2 1\nbirch_wood - 0 2 1\njungle_wood - 0 2 1\nacacia_wood - 0 2 1\n"
"cherry_wood - 0 2 1\ndark_oak_wood - 0 2 1\nmangrove_wood - 0 2 1\npoplar_wood - 0 2 1\nstripped_oak_wood - 0 2 1\nstripped_spruce_wood - 0 2 1\n"
"stripped_birch_wood - 0 2 1\nstripped_jungle_wood - 0 2 1\nstripped_acacia_wood - 0 2 1\nstripped_cherry_wood - 0 2 1\n"
"stripped_dark_oak_wood - 0 2 1\nstripped_pale_oak_wood - 0 2 1\nstripped_mangrove_wood - 0 2 1\nstripped_poplar_wood - 0 2 1\noak_leaves o 0 8 27\n"
"spruce_leaves o 0 8 27\nbirch_leaves o 0 8 27\njungle_leaves o 0 8 27\nacacia_leaves o 0 8 27\ncherry_leaves o 0 8 27\ndark_oak_leaves o 0 8 27\n"
"pale_oak_leaves o 0 8 27\nmangrove_leaves o 0 8 27\nred_poplar_leaves o 0 8 27\norange_poplar_leaves o 0 8 27\nyellow_poplar_leaves o 0 8 27\n"
"azalea_leaves o 0 8 27\nflowering_azalea_leaves o 0 8 27\nsponge - 0 0 0\nwet_sponge - 0 0 0\nglass o 0 0 0\nlapis_ore - 0 0 0\n"
"deepslate_lapis_ore - 0 0 0\nlapis_block - 0 0 0\ndispenser - 0 9 1\nsandstone - 0 0 0\nchiseled_sandstone - 0 0 0\ncut_sandstone - 0 0 0\n"
"note_block - 0 10 1\nwhite_bed - 0 11 3\norange_bed - 0 11 3\nmagenta_bed - 0 11 3\nlight_blue_bed - 0 11 3\nyellow_bed - 0 11 3\nlime_bed - 0 11 3\n"
"pink_bed - 0 11 3\ngray_bed - 0 11 3\nlight_gray_bed - 0 11 3\ncyan_bed - 0 11 3\npurple_bed - 0 11 3\nblue_bed - 0 11 3\nbrown_bed - 0 11 3\n"
"green_bed - 0 11 3\nred_bed - 0 11 3\nblack_bed - 0 11 3\nstraw_bed o 0 11 3\npowered_rail c 0 12 13\ndetector_rail c 0 12 13\n"
"sticky_piston - 0 13 6\ncobweb c 0 0 0\nshort_grass cr 0 0 0\nfern cr 0 0 0\ndead_bush cr 0 0 0\nbush cr 0 0 0\nred_shrub cr 0 0 0\n"
"short_dry_grass cr 0 0 0\ntall_dry_grass cr 0 0 0\nseagrass cr 0 0 0\ntall_seagrass cr 0 14 1\npiston - 0 13 6\npiston_head - 0 15 2\n"
"white_wool - 0 0 0\norange_wool - 0 0 0\nmagenta_wool - 0 0 0\nlight_blue_wool - 0 0 0\nyellow_wool - 0 0 0\nlime_wool - 0 0 0\npink_wool - 0 0 0\n"
"gray_wool - 0 0 0\nlight_gray_wool - 0 0 0\ncyan_wool - 0 0 0\npurple_wool - 0 0 0\nblue_wool - 0 0 0\nbrown_wool - 0 0 0\ngreen_wool - 0 0 0\n"
"red_wool - 0 0 0\nblack_wool - 0 0 0\nwhite_wool_stairs - 0 16 11\norange_wool_stairs - 0 16 11\nmagenta_wool_stairs - 0 16 11\n"
"light_blue_wool_stairs - 0 16 11\nyellow_wool_stairs - 0 16 11\nlime_wool_stairs - 0 16 11\npink_wool_stairs - 0 16 11\ngray_wool_stairs - 0 16 11\n"
"light_gray_wool_stairs - 0 16 11\ncyan_wool_stairs - 0 16 11\npurple_wool_stairs - 0 16 11\nblue_wool_stairs - 0 16 11\nbrown_wool_stairs - 0 16 11\n"
"green_wool_stairs - 0 16 11\nred_wool_stairs - 0 16 11\nblack_wool_stairs - 0 16 11\nwhite_wool_slab - 0 17 3\norange_wool_slab - 0 17 3\n"
"magenta_wool_slab - 0 17 3\nlight_blue_wool_slab - 0 17 3\nyellow_wool_slab - 0 17 3\nlime_wool_slab - 0 17 3\npink_wool_slab - 0 17 3\n"
"gray_wool_slab - 0 17 3\nlight_gray_wool_slab - 0 17 3\ncyan_wool_slab - 0 17 3\npurple_wool_slab - 0 17 3\nblue_wool_slab - 0 17 3\n"
"brown_wool_slab - 0 17 3\ngreen_wool_slab - 0 17 3\nred_wool_slab - 0 17 3\nblack_wool_slab - 0 17 3\nmoving_piston o 0 18 0\ndandelion c 0 0 0\n"
"golden_dandelion c 0 0 0\ntorchflower c 0 0 0\npoppy c 0 0 0\nblue_orchid c 0 0 0\nallium c 0 0 0\nazure_bluet c 0 0 0\nred_tulip c 0 0 0\n"
"orange_tulip c 0 0 0\nwhite_tulip c 0 0 0\npink_tulip c 0 0 0\noxeye_daisy c 0 0 0\ncornflower c 0 0 0\nwither_rose c 0 0 0\n"
"lily_of_the_valley c 0 0 0\nbrown_mushroom c 1 0 0\nred_mushroom c 0 0 0\ngold_block - 0 0 0\niron_block - 0 0 0\nbricks - 0 0 0\ntnt - 0 19 1\n"
"bookshelf - 0 0 0\nchiseled_bookshelf - 0 20 63\nacacia_shelf - 0 21 9\nbamboo_shelf - 0 21 9\nbirch_shelf - 0 21 9\ncherry_shelf - 0 21 9\n"
"crimson_shelf - 0 21 9\ndark_oak_shelf - 0 21 9\njungle_shelf - 0 21 9\nmangrove_shelf - 0 21 9\noak_shelf - 0 21 9\npale_oak_shelf - 0 21 9\n"
"poplar_shelf - 0 21 9\nspruce_shelf - 0 21 9\nwarped_shelf - 0 21 9\nmossy_cobblestone - 0 0 0\nobsidian - 0 0 0\ntorch c 14 0 0\n"
"wall_torch - 0 22 0\nfire cr 15 23 31\nsoul_fire cr 10 0 0\nspawner o 0 0 0\ncreaking_heart - 0 24 7\noak_stairs - 0 16 11\nchest - 0 25 1\n"
"redstone_wire c 0 26 580\ndiamond_ore - 0 0 0\ndeepslate_diamond_ore - 0 0 0\ndiamond_block - 0 0 0\ncrafting_table - 0 0 0\nwheat c 0 27 0\n"
"farmland - 0 28 0\nfurnace - L13 29 1\noak_sign c 0 30 17\nspruce_sign c 0 30 17\nbirch_sign c 0 30 17\nacacia_sign c 0 30 17\ncherry_sign c 0 30 17\n"
"jungle_sign c 0 30 17\ndark_oak_sign c 0 30 17\npale_oak_sign c 0 30 17\nmangrove_sign c 0 30 17\npoplar_sign c 0 30 17\nbamboo_sign c 0 30 17\n"
"oak_door o 0 31 11\nladder o 0 32 1\nrail c 0 33 1\ncobblestone_stairs - 0 16 11\noak_wall_sign - 0 32 1\nspruce_wall_sign - 0 32 1\n"
"birch_wall_sign - 0 32 1\nacacia_wall_sign - 0 32 1\ncherry_wall_sign - 0 32 1\njungle_wall_sign - 0 32 1\ndark_oak_wall_sign - 0 32 1\n"
"pale_oak_wall_sign - 0 32 1\nmangrove_wall_sign - 0 32 1\npoplar_wall_sign - 0 32 1\nbamboo_wall_sign - 0 32 1\noak_hanging_sign c 0 34 49\n"
"spruce_hanging_sign c 0 34 49\nbirch_hanging_sign c 0 34 49\nacacia_hanging_sign c 0 34 49\ncherry_hanging_sign c 0 34 49\n"
"jungle_hanging_sign c 0 34 49\ndark_oak_hanging_sign c 0 34 49\npale_oak_hanging_sign c 0 34 49\ncrimson_hanging_sign c 0 34 49\n"
"warped_hanging_sign c 0 34 49\nmangrove_hanging_sign c 0 34 49\npoplar_hanging_sign c 0 34 49\nbamboo_hanging_sign c 0 34 49\n"
"oak_wall_hanging_sign - 0 32 1\nspruce_wall_hanging_sign - 0 32 1\nbirch_wall_hanging_sign - 0 32 1\nacacia_wall_hanging_sign - 0 32 1\n"
"cherry_wall_hanging_sign - 0 32 1\njungle_wall_hanging_sign - 0 32 1\ndark_oak_wall_hanging_sign - 0 32 1\npale_oak_wall_hanging_sign - 0 32 1\n"
"mangrove_wall_hanging_sign - 0 32 1\npoplar_wall_hanging_sign - 0 32 1\ncrimson_wall_hanging_sign - 0 32 1\nwarped_wall_hanging_sign - 0 32 1\n"
"bamboo_wall_hanging_sign - 0 32 1\nlever c 0 35 9\nstone_pressure_plate c 0 36 1\niron_door o 0 31 11\noak_pressure_plate c 0 36 1\n"
"spruce_pressure_plate c 0 36 1\nbirch_pressure_plate c 0 36 1\njungle_pressure_plate c 0 36 1\nacacia_pressure_plate c 0 36 1\n"
"cherry_pressure_plate c 0 36 1\ndark_oak_pressure_plate c 0 36 1\npale_oak_pressure_plate c 0 36 1\nmangrove_pressure_plate c 0 36 1\n"
"poplar_pressure_plate c 0 36 1\nbamboo_pressure_plate c 0 36 1\nredstone_ore - L9 37 1\ndeepslate_redstone_ore - 0 37 1\nredstone_torch c L7 37 0\n"
"redstone_wall_torch - 0 29 0\nstone_button c 0 35 9\nsnow r 0 38 0\nice o 0 0 0\nsnow_block - 0 0 0\nsnow_bricks - 0 0 0\nsnow_brick_slab - 0 17 3\n"
"snow_brick_stairs - 0 16 11\nsnow_brick_wall - 0 39 3\ncactus - 0 40 0\ncactus_flower c 0 0 0\nclay - 0 0 0\nsugar_cane c 0 40 0\njukebox - 0 41 3\n"
"oak_fence - 0 42 31\nnetherrack - 0 0 0\nsoul_sand - 0 0 0\nsoul_soil - 0 0 0\nbasalt - 0 2 1\npolished_basalt - 0 2 1\nsoul_torch c 10 0 0\n"
"soul_wall_torch - 0 22 0\ncopper_torch c 14 0 0\ncopper_wall_torch - 0 22 0\nglowstone - 15 0 0\nnether_portal c 11 43 0\ncarved_pumpkin - 0 22 0\n"
"jack_o_lantern - 15 22 0\ncake - 0 44 0\nrepeater - 0 45 3\nwhite_stained_glass - 0 0 0\norange_stained_glass - 0 0 0\nmagenta_stained_glass - 0 0 0\n"
"light_blue_stained_glass - 0 0 0\nyellow_stained_glass - 0 0 0\nlime_stained_glass - 0 0 0\npink_stained_glass - 0 0 0\ngray_stained_glass - 0 0 0\n"
"light_gray_stained_glass - 0 0 0\ncyan_stained_glass - 0 0 0\npurple_stained_glass - 0 0 0\nblue_stained_glass - 0 0 0\nbrown_stained_glass - 0 0 0\n"
"green_stained_glass - 0 0 0\nred_stained_glass - 0 0 0\nblack_stained_glass - 0 0 0\noak_trapdoor o 0 46 15\nspruce_trapdoor o 0 46 15\n"
"birch_trapdoor o 0 46 15\njungle_trapdoor o 0 46 15\nacacia_trapdoor o 0 46 15\ncherry_trapdoor o 0 46 15\ndark_oak_trapdoor o 0 46 15\n"
"pale_oak_trapdoor o 0 46 15\nmangrove_trapdoor o 0 46 15\npoplar_trapdoor o 0 46 15\nbamboo_trapdoor o 0 46 15\nstone_bricks - 0 0 0\n"
"mossy_stone_bricks - 0 0 0\ncracked_stone_bricks - 0 0 0\nchiseled_stone_bricks - 0 0 0\npacked_mud - 0 0 0\nmud_bricks - 0 0 0\n"
"infested_stone - 0 0 0\ninfested_cobblestone - 0 0 0\ninfested_stone_bricks - 0 0 0\ninfested_mossy_stone_bricks - 0 0 0\n"
"infested_cracked_stone_bricks - 0 0 0\ninfested_chiseled_stone_bricks - 0 0 0\nbrown_mushroom_block - 0 47 0\nred_mushroom_block - 0 47 0\n"
"mushroom_stem - 0 47 0\niron_bars o 0 42 31\ncopper_bars - 0 42 31\nexposed_copper_bars - 0 42 31\nweathered_copper_bars - 0 42 31\n"
"oxidized_copper_bars - 0 42 31\nwaxed_copper_bars - 0 42 31\nwaxed_exposed_copper_bars - 0 42 31\nwaxed_weathered_copper_bars - 0 42 31\n"
"waxed_oxidized_copper_bars - 0 42 31\niron_chain o 0 48 3\ncopper_chain - 0 48 3\nexposed_copper_chain - 0 48 3\nweathered_copper_chain - 0 48 3\n"
"oxidized_copper_chain - 0 48 3\nwaxed_copper_chain - 0 48 3\nwaxed_exposed_copper_chain - 0 48 3\nwaxed_weathered_copper_chain - 0 48 3\n"
"waxed_oxidized_copper_chain - 0 48 3\nglass_pane o 0 42 31\npumpkin - 0 0 0\nmelon - 0 0 0\nattached_pumpkin_stem c 0 22 0\n"
"attached_melon_stem c 0 22 0\npumpkin_stem c 0 27 0\nmelon_stem c 0 27 0\nvine cr 0 49 31\nglow_lichen cr S 50 127\nresin_clump cr 0 50 127\n"
"oak_fence_gate - 0 51 7\nbrick_stairs - 0 16 11\nstone_brick_stairs - 0 16 11\nmud_brick_stairs - 0 16 11\nmycelium - 0 1 1\nlily_pad o 0 0 0\n"
"resin_block - 0 0 0\nresin_bricks - 0 0 0\nresin_brick_stairs - 0 16 11\nresin_brick_slab - 0 17 3\nresin_brick_wall - 0 39 3\n"
"chiseled_resin_bricks - 0 0 0\nnether_bricks - 0 0 0\nnether_brick_fence - 0 42 31\nnether_brick_stairs - 0 16 11\nnether_wart c 0 52 0\n"
"enchanting_table - 7 0 0\nbrewing_stand o 1 53 7\ncauldron o 0 0 0\nwater_cauldron - 0 54 0\nlava_cauldron - 15 0 0\npowder_snow_cauldron - 0 54 0\n"
"end_portal c 15 0 0\nend_portal_frame - 1 55 4\nend_stone - 0 0 0\ndragon_egg o 1 0 0\nredstone_lamp - L15 37 1\ncocoa o 0 56 0\n"
"shelf_mushroom o 0 57 0\nsandstone_stairs - 0 16 11\nemerald_ore - 0 0 0\ndeepslate_emerald_ore - 0 0 0\nender_chest - 7 32 1\n"
"tripwire_hook c 0 58 9\ntripwire c 0 59 127\nemerald_block - 0 0 0\nspruce_stairs - 0 16 11\nbirch_stairs - 0 16 11\njungle_stairs - 0 16 11\n"
"command_block - 0 60 6\nbeacon o 15 0 0\ncobblestone_wall - 0 39 3\nmossy_cobblestone_wall - 0 39 3\nflower_pot o 0 0 0\npotted_torchflower o 0 0 0\n"
"potted_oak_sapling o 0 0 0\npotted_spruce_sapling o 0 0 0\npotted_birch_sapling o 0 0 0\npotted_jungle_sapling o 0 0 0\n"
"potted_acacia_sapling o 0 0 0\npotted_cherry_sapling o 0 0 0\npotted_dark_oak_sapling o 0 0 0\npotted_pale_oak_sapling o 0 0 0\n"
"potted_poplar_sapling o 0 0 0\npotted_mangrove_propagule o 0 0 0\npotted_fern o 0 0 0\npotted_dandelion o 0 0 0\npotted_golden_dandelion o 0 0 0\n"
"potted_poppy o 0 0 0\npotted_blue_orchid o 0 0 0\npotted_allium o 0 0 0\npotted_azure_bluet o 0 0 0\npotted_red_tulip o 0 0 0\n"
"potted_orange_tulip o 0 0 0\npotted_white_tulip o 0 0 0\npotted_pink_tulip o 0 0 0\npotted_oxeye_daisy o 0 0 0\npotted_cornflower o 0 0 0\n"
"potted_lily_of_the_valley o 0 0 0\npotted_wither_rose o 0 0 0\npotted_red_mushroom o 0 0 0\npotted_brown_mushroom o 0 0 0\npotted_dead_bush o 0 0 0\n"
"potted_cactus o 0 0 0\ncarrots c 0 27 0\npotatoes c 0 27 0\noak_button c 0 35 9\nspruce_button c 0 35 9\nbirch_button c 0 35 9\n"
"jungle_button c 0 35 9\nacacia_button c 0 35 9\ncherry_button c 0 35 9\ndark_oak_button c 0 35 9\npale_oak_button c 0 35 9\nmangrove_button c 0 35 9\n"
"poplar_button c 0 35 9\nbamboo_button c 0 35 9\nskeleton_skull o 0 61 0\nskeleton_wall_skull - 0 62 0\nwither_skeleton_skull o 0 61 0\n"
"wither_skeleton_wall_skull - 0 62 0\nzombie_head o 0 61 0\nzombie_wall_head - 0 62 0\nplayer_head o 0 61 0\nplayer_wall_head - 0 62 0\n"
"creeper_head o 0 61 0\ncreeper_wall_head - 0 62 0\ndragon_head o 0 61 0\ndragon_wall_head - 0 62 0\npiglin_head o 0 61 0\npiglin_wall_head - 0 62 0\n"
"anvil - 0 22 0\nchipped_anvil - 0 22 0\ndamaged_anvil - 0 22 0\ntrapped_chest - 0 25 1\nlight_weighted_pressure_plate c 0 63 0\n"
"heavy_weighted_pressure_plate c 0 63 0\ncomparator - 0 64 1\ndaylight_detector - 0 65 16\nredstone_block - 0 0 0\nnether_quartz_ore - 0 0 0\n"
"hopper o 0 66 0\nquartz_block - 0 0 0\nchiseled_quartz_block - 0 0 0\nquartz_pillar - 0 2 1\nquartz_stairs - 0 16 11\nactivator_rail c 0 12 13\n"
"dropper - 0 9 1\nwhite_terracotta - 0 0 0\norange_terracotta - 0 0 0\nmagenta_terracotta - 0 0 0\nlight_blue_terracotta - 0 0 0\n"
"yellow_terracotta - 0 0 0\nlime_terracotta - 0 0 0\npink_terracotta - 0 0 0\ngray_terracotta - 0 0 0\nlight_gray_terracotta - 0 0 0\n"
"cyan_terracotta - 0 0 0\npurple_terracotta - 0 0 0\nblue_terracotta - 0 0 0\nbrown_terracotta - 0 0 0\ngreen_terracotta - 0 0 0\n"
"red_terracotta - 0 0 0\nblack_terracotta - 0 0 0\nwhite_stained_glass_pane - 0 42 31\norange_stained_glass_pane - 0 42 31\n"
"magenta_stained_glass_pane - 0 42 31\nlight_blue_stained_glass_pane - 0 42 31\nyellow_stained_glass_pane - 0 42 31\n"
"lime_stained_glass_pane - 0 42 31\npink_stained_glass_pane - 0 42 31\ngray_stained_glass_pane - 0 42 31\nlight_gray_stained_glass_pane - 0 42 31\n"
"cyan_stained_glass_pane - 0 42 31\npurple_stained_glass_pane - 0 42 31\nblue_stained_glass_pane - 0 42 31\nbrown_stained_glass_pane - 0 42 31\n"
"green_stained_glass_pane - 0 42 31\nred_stained_glass_pane - 0 42 31\nblack_stained_glass_pane - 0 42 31\nacacia_stairs - 0 16 11\n"
"cherry_stairs - 0 16 11\ndark_oak_stairs - 0 16 11\npale_oak_stairs - 0 16 11\nmangrove_stairs - 0 16 11\npoplar_stairs - 0 16 11\n"
"bamboo_stairs - 0 16 11\nbamboo_mosaic_stairs - 0 16 11\nslime_block o 0 0 0\nbarrier o 0 7 1\nlight or S 67 31\niron_trapdoor o 0 46 15\n"
"prismarine - 0 0 0\nprismarine_bricks - 0 0 0\ndark_prismarine - 0 0 0\nprismarine_stairs - 0 16 11\nprismarine_brick_stairs - 0 16 11\n"
"dark_prismarine_stairs - 0 16 11\nprismarine_slab - 0 17 3\nprismarine_brick_slab - 0 17 3\ndark_prismarine_slab - 0 17 3\nsea_lantern - 15 0 0\n"
"hay_block - 0 2 1\nwhite_carpet - 0 0 0\norange_carpet - 0 0 0\nmagenta_carpet - 0 0 0\nlight_blue_carpet - 0 0 0\nyellow_carpet - 0 0 0\n"
"lime_carpet - 0 0 0\npink_carpet - 0 0 0\ngray_carpet - 0 0 0\nlight_gray_carpet - 0 0 0\ncyan_carpet - 0 0 0\npurple_carpet - 0 0 0\n"
"blue_carpet - 0 0 0\nbrown_carpet - 0 0 0\ngreen_carpet - 0 0 0\nred_carpet - 0 0 0\nblack_carpet - 0 0 0\nterracotta - 0 0 0\ncoal_block - 0 0 0\n"
"packed_ice - 0 0 0\npacked_ice_bricks - 0 0 0\npacked_ice_brick_slab - 0 17 3\npacked_ice_brick_stairs - 0 16 11\npacked_ice_brick_wall - 0 39 3\n"
"chiseled_packed_ice - 0 0 0\nsunflower c 0 14 1\nlilac c 0 14 1\nrose_bush c 0 14 1\npeony c 0 14 1\ntall_grass cr 0 14 1\nlarge_fern cr 0 14 1\n"
"white_banner - 0 68 8\norange_banner - 0 68 8\nmagenta_banner - 0 68 8\nlight_blue_banner - 0 68 8\nyellow_banner - 0 68 8\nlime_banner - 0 68 8\n"
"pink_banner - 0 68 8\ngray_banner - 0 68 8\nlight_gray_banner - 0 68 8\ncyan_banner - 0 68 8\npurple_banner - 0 68 8\nblue_banner - 0 68 8\n"
"brown_banner - 0 68 8\ngreen_banner - 0 68 8\nred_banner - 0 68 8\nblack_banner - 0 68 8\nwhite_wall_banner - 0 22 0\norange_wall_banner - 0 22 0\n"
"magenta_wall_banner - 0 22 0\nlight_blue_wall_banner - 0 22 0\nyellow_wall_banner - 0 22 0\nlime_wall_banner - 0 22 0\npink_wall_banner - 0 22 0\n"
"gray_wall_banner - 0 22 0\nlight_gray_wall_banner - 0 22 0\ncyan_wall_banner - 0 22 0\npurple_wall_banner - 0 22 0\nblue_wall_banner - 0 22 0\n"
"brown_wall_banner - 0 22 0\ngreen_wall_banner - 0 22 0\nred_wall_banner - 0 22 0\nblack_wall_banner - 0 22 0\nred_sandstone - 0 0 0\n"
"chiseled_red_sandstone - 0 0 0\ncut_red_sandstone - 0 0 0\nred_sandstone_stairs - 0 16 11\noak_slab - 0 17 3\nspruce_slab - 0 17 3\n"
"birch_slab - 0 17 3\njungle_slab - 0 17 3\nacacia_slab - 0 17 3\ncherry_slab - 0 17 3\ndark_oak_slab - 0 17 3\npale_oak_slab - 0 17 3\n"
"mangrove_slab - 0 17 3\npoplar_slab - 0 17 3\nbamboo_slab - 0 17 3\nbamboo_mosaic_slab - 0 17 3\nstone_slab - 0 17 3\nsandstone_slab - 0 17 3\n"
"cut_sandstone_slab - 0 17 3\npetrified_oak_slab - 0 17 3\ncobblestone_slab - 0 17 3\nbrick_slab - 0 17 3\nstone_brick_slab - 0 17 3\n"
"mud_brick_slab - 0 17 3\nnether_brick_slab - 0 17 3\nquartz_slab - 0 17 3\nred_sandstone_slab - 0 17 3\ncut_red_sandstone_slab - 0 17 3\n"
"smooth_stone - 0 0 0\nsmooth_stone_slab - 0 17 3\nsmooth_sandstone - 0 0 0\nsmooth_quartz - 0 0 0\nsmooth_red_sandstone - 0 0 0\n"
"spruce_fence_gate - 0 51 7\nbirch_fence_gate - 0 51 7\njungle_fence_gate - 0 51 7\nacacia_fence_gate - 0 51 7\ncherry_fence_gate - 0 51 7\n"
"dark_oak_fence_gate - 0 51 7\npale_oak_fence_gate - 0 51 7\nmangrove_fence_gate - 0 51 7\npoplar_fence_gate - 0 51 7\nbamboo_fence_gate - 0 51 7\n"
"spruce_fence - 0 42 31\nbirch_fence - 0 42 31\njungle_fence - 0 42 31\nacacia_fence - 0 42 31\ncherry_fence - 0 42 31\ndark_oak_fence - 0 42 31\n"
"pale_oak_fence - 0 42 31\nmangrove_fence - 0 42 31\npoplar_fence - 0 42 31\nbamboo_fence - 0 42 31\nspruce_door o 0 31 11\nbirch_door o 0 31 11\n"
"jungle_door o 0 31 11\nacacia_door o 0 31 11\ncherry_door o 0 31 11\ndark_oak_door o 0 31 11\npale_oak_door o 0 31 11\nmangrove_door o 0 31 11\n"
"poplar_door o 0 31 11\nbamboo_door o 0 31 11\nend_rod o 14 69 4\nchorus_plant o 0 47 63\nchorus_flower o 0 70 0\npurpur_block - 0 0 0\n"
"purpur_slab - 0 17 3\npurpur_pillar - 0 2 1\npurpur_stairs - 0 16 11\nend_stone_bricks - 0 0 0\ntorchflower_crop c 0 71 0\npitcher_crop c 0 72 1\n"
"pitcher_plant c 0 14 1\nbeetroots c 0 52 0\ndirt_path - 0 0 0\nend_gateway c 15 0 0\nrepeating_command_block - 0 60 6\nchain_command_block - 0 60 6\n"
"frosted_ice o 0 52 0\nbrittle_ice o 0 52 0\nmagma_block - 3 0 0\nnether_wart_block - 0 0 0\nred_nether_bricks - 0 0 0\nbone_block - 0 2 1\n"
"structure_void cr 0 0 0\nobserver - 0 73 5\nshulker_box o 0 69 4\nwhite_shulker_box - 0 69 4\norange_shulker_box - 0 69 4\n"
"magenta_shulker_box - 0 69 4\nlight_blue_shulker_box - 0 69 4\nyellow_shulker_box - 0 69 4\nlime_shulker_box - 0 69 4\npink_shulker_box - 0 69 4\n"
"gray_shulker_box - 0 69 4\nlight_gray_shulker_box - 0 69 4\ncyan_shulker_box - 0 69 4\npurple_shulker_box - 0 69 4\nblue_shulker_box - 0 69 4\n"
"brown_shulker_box - 0 69 4\ngreen_shulker_box - 0 69 4\nred_shulker_box - 0 69 4\nblack_shulker_box - 0 69 4\nwhite_glazed_terracotta - 0 22 0\n"
"orange_glazed_terracotta - 0 22 0\nmagenta_glazed_terracotta - 0 22 0\nlight_blue_glazed_terracotta - 0 22 0\nyellow_glazed_terracotta - 0 22 0\n"
"lime_glazed_terracotta - 0 22 0\npink_glazed_terracotta - 0 22 0\ngray_glazed_terracotta - 0 22 0\nlight_gray_glazed_terracotta - 0 22 0\n"
"cyan_glazed_terracotta - 0 22 0\npurple_glazed_terracotta - 0 22 0\nblue_glazed_terracotta - 0 22 0\nbrown_glazed_terracotta - 0 22 0\n"
"green_glazed_terracotta - 0 22 0\nred_glazed_terracotta - 0 22 0\nblack_glazed_terracotta - 0 22 0\nwhite_concrete - 0 0 0\norange_concrete - 0 0 0\n"
"magenta_concrete - 0 0 0\nlight_blue_concrete - 0 0 0\nyellow_concrete - 0 0 0\nlime_concrete - 0 0 0\npink_concrete - 0 0 0\ngray_concrete - 0 0 0\n"
"light_gray_concrete - 0 0 0\ncyan_concrete - 0 0 0\npurple_concrete - 0 0 0\nblue_concrete - 0 0 0\nbrown_concrete - 0 0 0\ngreen_concrete - 0 0 0\n"
"red_concrete - 0 0 0\nblack_concrete - 0 0 0\nwhite_concrete_stairs - 0 16 11\norange_concrete_stairs - 0 16 11\nmagenta_concrete_stairs - 0 16 11\n"
"light_blue_concrete_stairs - 0 16 11\nyellow_concrete_stairs - 0 16 11\nlime_concrete_stairs - 0 16 11\npink_concrete_stairs - 0 16 11\n"
"gray_concrete_stairs - 0 16 11\nlight_gray_concrete_stairs - 0 16 11\ncyan_concrete_stairs - 0 16 11\npurple_concrete_stairs - 0 16 11\n"
"blue_concrete_stairs - 0 16 11\nbrown_concrete_stairs - 0 16 11\ngreen_concrete_stairs - 0 16 11\nred_concrete_stairs - 0 16 11\n"
"black_concrete_stairs - 0 16 11\nwhite_concrete_slab - 0 17 3\norange_concrete_slab - 0 17 3\nmagenta_concrete_slab - 0 17 3\n"
"light_blue_concrete_slab - 0 17 3\nyellow_concrete_slab - 0 17 3\nlime_concrete_slab - 0 17 3\npink_concrete_slab - 0 17 3\n"
"gray_concrete_slab - 0 17 3\nlight_gray_concrete_slab - 0 17 3\ncyan_concrete_slab - 0 17 3\npurple_concrete_slab - 0 17 3\n"
"blue_concrete_slab - 0 17 3\nbrown_concrete_slab - 0 17 3\ngreen_concrete_slab - 0 17 3\nred_concrete_slab - 0 17 3\nblack_concrete_slab - 0 17 3\n"
"white_concrete_powder - 0 0 0\norange_concrete_powder - 0 0 0\nmagenta_concrete_powder - 0 0 0\nlight_blue_concrete_powder - 0 0 0\n"
"yellow_concrete_powder - 0 0 0\nlime_concrete_powder - 0 0 0\npink_concrete_powder - 0 0 0\ngray_concrete_powder - 0 0 0\n"
"light_gray_concrete_powder - 0 0 0\ncyan_concrete_powder - 0 0 0\npurple_concrete_powder - 0 0 0\nblue_concrete_powder - 0 0 0\n"
"brown_concrete_powder - 0 0 0\ngreen_concrete_powder - 0 0 0\nred_concrete_powder - 0 0 0\nblack_concrete_powder - 0 0 0\nkelp c 0 74 0\n"
"kelp_plant c 0 0 0\ndried_kelp_block - 0 0 0\nturtle_egg o 0 75 0\nsniffer_egg o 0 76 0\ndried_ghast o 0 77 1\ndead_tube_coral_block - 0 0 0\n"
"dead_brain_coral_block - 0 0 0\ndead_bubble_coral_block - 0 0 0\ndead_fire_coral_block - 0 0 0\ndead_horn_coral_block - 0 0 0\n"
"tube_coral_block - 0 0 0\nbrain_coral_block - 0 0 0\nbubble_coral_block - 0 0 0\nfire_coral_block - 0 0 0\nhorn_coral_block - 0 0 0\n"
"dead_tube_coral c 0 7 0\ndead_brain_coral c 0 7 0\ndead_bubble_coral c 0 7 0\ndead_fire_coral c 0 7 0\ndead_horn_coral c 0 7 0\ntube_coral c 0 7 0\n"
"brain_coral c 0 7 0\nbubble_coral c 0 7 0\nfire_coral c 0 7 0\nhorn_coral c 0 7 0\ndead_tube_coral_fan c 0 7 0\ndead_brain_coral_fan c 0 7 0\n"
"dead_bubble_coral_fan c 0 7 0\ndead_fire_coral_fan c 0 7 0\ndead_horn_coral_fan c 0 7 0\ntube_coral_fan c 0 7 0\nbrain_coral_fan c 0 7 0\n"
"bubble_coral_fan c 0 7 0\nfire_coral_fan c 0 7 0\nhorn_coral_fan c 0 7 0\ndead_tube_coral_wall_fan - 0 32 0\ndead_brain_coral_wall_fan - 0 32 0\n"
"dead_bubble_coral_wall_fan - 0 32 0\ndead_fire_coral_wall_fan - 0 32 0\ndead_horn_coral_wall_fan - 0 32 0\ntube_coral_wall_fan - 0 32 0\n"
"brain_coral_wall_fan - 0 32 0\nbubble_coral_wall_fan - 0 32 0\nfire_coral_wall_fan - 0 32 0\nhorn_coral_wall_fan - 0 32 0\nsea_pickle o S 78 0\n"
"blue_ice - 0 0 0\nconduit o 15 7 0\nbamboo_sapling c 0 0 0\nbamboo o 0 79 0\npotted_bamboo o 0 0 0\nvoid_air acr 0 0 0\ncave_air acr 0 0 0\n"
"bubble_column cr 0 80 0\npolished_granite_stairs - 0 16 11\nsmooth_red_sandstone_stairs - 0 16 11\nmossy_stone_brick_stairs - 0 16 11\n"
"polished_diorite_stairs - 0 16 11\nmossy_cobblestone_stairs - 0 16 11\nend_stone_brick_stairs - 0 16 11\nstone_stairs - 0 16 11\n"
"smooth_sandstone_stairs - 0 16 11\nsmooth_quartz_stairs - 0 16 11\ngranite_stairs - 0 16 11\nandesite_stairs - 0 16 11\n"
"red_nether_brick_stairs - 0 16 11\npolished_andesite_stairs - 0 16 11\ndiorite_stairs - 0 16 11\npolished_granite_slab - 0 17 3\n"
"smooth_red_sandstone_slab - 0 17 3\nmossy_stone_brick_slab - 0 17 3\npolished_diorite_slab - 0 17 3\nmossy_cobblestone_slab - 0 17 3\n"
"end_stone_brick_slab - 0 17 3\nsmooth_sandstone_slab - 0 17 3\nsmooth_quartz_slab - 0 17 3\ngranite_slab - 0 17 3\nandesite_slab - 0 17 3\n"
"red_nether_brick_slab - 0 17 3\npolished_andesite_slab - 0 17 3\ndiorite_slab - 0 17 3\nbrick_wall - 0 39 3\nprismarine_wall - 0 39 3\n"
"red_sandstone_wall - 0 39 3\nmossy_stone_brick_wall - 0 39 3\ngranite_wall - 0 39 3\nstone_brick_wall - 0 39 3\nmud_brick_wall - 0 39 3\n"
"nether_brick_wall - 0 39 3\nandesite_wall - 0 39 3\nred_nether_brick_wall - 0 39 3\nsandstone_wall - 0 39 3\nend_stone_brick_wall - 0 39 3\n"
"diorite_wall - 0 39 3\nscaffolding c 0 81 31\nloom - 0 22 0\nbarrel - 0 82 1\nsmoker - L13 29 1\nblast_furnace - L13 29 1\ncartography_table - 0 0 0\n"
"fletching_table - 0 0 0\ngrindstone - 0 83 4\nlectern - 0 84 3\nsmithing_table - 0 0 0\nstonecutter - 0 22 0\nbell - 0 85 1\nlantern o 15 86 3\n"
"soul_lantern o 10 86 3\ncopper_lantern - 0 86 3\nexposed_copper_lantern - 0 86 3\nweathered_copper_lantern - 0 86 3\n"
"oxidized_copper_lantern - 0 86 3\nwaxed_copper_lantern - 0 86 3\nwaxed_exposed_copper_lantern - 0 86 3\nwaxed_weathered_copper_lantern - 0 86 3\n"
"waxed_oxidized_copper_lantern - 0 86 3\ncampfire o L15 87 3\nsoul_campfire o L10 87 3\nsweet_berry_bush c 0 52 0\nwarped_stem - 0 2 1\n"
"stripped_warped_stem - 0 2 1\nwarped_hyphae - 0 2 1\nstripped_warped_hyphae - 0 2 1\nwarped_nylium - 0 0 0\nwarped_fungus c 0 0 0\n"
"warped_wart_block - 0 0 0\nwarped_roots cr 0 0 0\nnether_sprouts cr 0 0 0\ncrimson_stem - 0 2 1\nstripped_crimson_stem - 0 2 1\n"
"crimson_hyphae - 0 2 1\nstripped_crimson_hyphae - 0 2 1\ncrimson_nylium - 0 0 0\ncrimson_fungus c 0 0 0\nshroomlight - 15 0 0\n"
"weeping_vines c 0 74 0\nweeping_vines_plant c 0 0 0\ntwisting_vines c 0 74 0\ntwisting_vines_plant c 0 0 0\ncrimson_roots cr 0 0 0\n"
"crimson_planks - 0 0 0\nwarped_planks - 0 0 0\ncrimson_slab - 0 17 3\nwarped_slab - 0 17 3\ncrimson_pressure_plate c 0 36 1\n"
"warped_pressure_plate c 0 36 1\ncrimson_fence - 0 42 31\nwarped_fence - 0 42 31\ncrimson_trapdoor o 0 46 15\nwarped_trapdoor o 0 46 15\n"
"crimson_fence_gate - 0 51 7\nwarped_fence_gate - 0 51 7\ncrimson_stairs - 0 16 11\nwarped_stairs - 0 16 11\ncrimson_button c 0 35 9\n"
"warped_button c 0 35 9\ncrimson_door o 0 31 11\nwarped_door o 0 31 11\ncrimson_sign c 0 30 17\nwarped_sign c 0 30 17\ncrimson_wall_sign - 0 32 1\n"
"warped_wall_sign - 0 32 1\nstructure_block - 0 88 1\njigsaw - 0 89 10\ntest_block - 0 90 0\ntest_instance_block o 0 0 0\ncomposter - 0 91 0\n"
"target - 0 63 0\nbee_nest - 0 92 0\nbeehive - 0 92 0\nhoney_block o 0 0 0\nhoneycomb_block - 0 0 0\nnetherite_block - 0 0 0\nancient_debris - 0 0 0\n"
"crying_obsidian - 10 0 0\nrespawn_anchor - S 93 0\npotted_crimson_fungus o 0 0 0\npotted_warped_fungus o 0 0 0\npotted_crimson_roots o 0 0 0\n"
"potted_warped_roots o 0 0 0\nlodestone - 0 0 0\nblackstone - 0 0 0\nblackstone_stairs - 0 16 11\nblackstone_wall - 0 39 3\nblackstone_slab - 0 17 3\n"
"polished_blackstone - 0 0 0\npolished_blackstone_bricks - 0 0 0\ncracked_polished_blackstone_bricks - 0 0 0\nchiseled_polished_blackstone - 0 0 0\n"
"polished_blackstone_brick_slab - 0 17 3\npolished_blackstone_brick_stairs - 0 16 11\npolished_blackstone_brick_wall - 0 39 3\n"
"gilded_blackstone - 0 0 0\npolished_blackstone_stairs - 0 16 11\npolished_blackstone_slab - 0 17 3\npolished_blackstone_pressure_plate c 0 36 1\n"
"polished_blackstone_button c 0 35 9\npolished_blackstone_wall - 0 39 3\nchiseled_nether_bricks - 0 0 0\ncracked_nether_bricks - 0 0 0\n"
"quartz_bricks - 0 0 0\ncandle o 0 94 3\nwhite_candle - 0 94 3\norange_candle - 0 94 3\nmagenta_candle - 0 94 3\nlight_blue_candle - 0 94 3\n"
"yellow_candle - 0 94 3\nlime_candle - 0 94 3\npink_candle - 0 94 3\ngray_candle - 0 94 3\nlight_gray_candle - 0 94 3\ncyan_candle - 0 94 3\n"
"purple_candle - 0 94 3\nblue_candle - 0 94 3\nbrown_candle - 0 94 3\ngreen_candle - 0 94 3\nred_candle - 0 94 3\nblack_candle - 0 94 3\n"
"candle_cake - L3 37 1\nwhite_candle_cake - 0 37 1\norange_candle_cake - 0 37 1\nmagenta_candle_cake - 0 37 1\nlight_blue_candle_cake - 0 37 1\n"
"yellow_candle_cake - 0 37 1\nlime_candle_cake - 0 37 1\npink_candle_cake - 0 37 1\ngray_candle_cake - 0 37 1\nlight_gray_candle_cake - 0 37 1\n"
"cyan_candle_cake - 0 37 1\npurple_candle_cake - 0 37 1\nblue_candle_cake - 0 37 1\nbrown_candle_cake - 0 37 1\ngreen_candle_cake - 0 37 1\n"
"red_candle_cake - 0 37 1\nblack_candle_cake - 0 37 1\namethyst_block - 0 0 0\nice_crystal o 4 95 9\nbudding_amethyst - 0 0 0\n"
"amethyst_cluster o 5 95 9\nlarge_amethyst_bud - 4 95 9\nmedium_amethyst_bud - 2 95 9\nsmall_amethyst_bud - 1 95 9\ntuff - 0 0 0\ntuff_slab - 0 17 3\n"
"tuff_stairs - 0 16 11\ntuff_wall - 0 39 3\npolished_tuff - 0 0 0\npolished_tuff_slab - 0 17 3\npolished_tuff_stairs - 0 16 11\n"
"polished_tuff_wall - 0 39 3\nchiseled_tuff - 0 0 0\ntuff_bricks - 0 0 0\ntuff_brick_slab - 0 17 3\ntuff_brick_stairs - 0 16 11\n"
"tuff_brick_wall - 0 39 3\nchiseled_tuff_bricks - 0 0 0\nsulfur - 0 0 0\npotent_sulfur - 0 96 0\nsulfur_slab - 0 17 3\nsulfur_stairs - 0 16 11\n"
"sulfur_wall - 0 39 3\npolished_sulfur - 0 0 0\npolished_sulfur_slab - 0 17 3\npolished_sulfur_stairs - 0 16 11\npolished_sulfur_wall - 0 39 3\n"
"sulfur_bricks - 0 0 0\nsulfur_brick_slab - 0 17 3\nsulfur_brick_stairs - 0 16 11\nsulfur_brick_wall - 0 39 3\nchiseled_sulfur - 0 0 0\n"
"cinnabar - 0 0 0\ncinnabar_slab - 0 17 3\ncinnabar_stairs - 0 16 11\ncinnabar_wall - 0 39 3\npolished_cinnabar - 0 0 0\n"
"polished_cinnabar_slab - 0 17 3\npolished_cinnabar_stairs - 0 16 11\npolished_cinnabar_wall - 0 39 3\ncinnabar_bricks - 0 0 0\n"
"cinnabar_brick_slab - 0 17 3\ncinnabar_brick_stairs - 0 16 11\ncinnabar_brick_wall - 0 39 3\nchiseled_cinnabar - 0 0 0\ncalcite - 0 0 0\n"
"calcite_pillar - 0 2 1\ncalcite_slab - 0 17 3\ncalcite_stairs - 0 16 11\ncalcite_wall - 0 39 3\npolished_calcite - 0 0 0\n"
"polished_calcite_slab - 0 17 3\npolished_calcite_stairs - 0 16 11\npolished_calcite_wall - 0 39 3\npolished_calcite_bricks - 0 0 0\n"
"polished_calcite_brick_slab - 0 17 3\npolished_calcite_brick_stairs - 0 16 11\npolished_calcite_brick_wall - 0 39 3\ntinted_glass o 0 0 0\n"
"powder_snow o 0 0 0\nsculk_sensor - 1 97 1\ncalibrated_sculk_sensor - 0 98 0\nsculk - 0 0 0\nsculk_vein c 0 50 127\nsculk_catalyst - 6 99 1\n"
"sculk_shrieker - 0 100 7\nchiseled_soulshale - 0 0 0\ncopper_block - 0 0 0\nexposed_copper - 0 0 0\nweathered_copper - 0 0 0\n"
"oxidized_copper - 0 0 0\nwaxed_copper_block - 0 0 0\nwaxed_exposed_copper - 0 0 0\nwaxed_weathered_copper - 0 0 0\nwaxed_oxidized_copper - 0 0 0\n"
"copper_ore - 0 0 0\ndeepslate_copper_ore - 0 0 0\ncut_copper - 0 0 0\nexposed_cut_copper - 0 0 0\nweathered_cut_copper - 0 0 0\n"
"oxidized_cut_copper - 0 0 0\nwaxed_cut_copper - 0 0 0\nwaxed_exposed_cut_copper - 0 0 0\nwaxed_weathered_cut_copper - 0 0 0\n"
"waxed_oxidized_cut_copper - 0 0 0\nchiseled_copper - 0 0 0\nexposed_chiseled_copper - 0 0 0\nweathered_chiseled_copper - 0 0 0\n"
"oxidized_chiseled_copper - 0 0 0\nwaxed_chiseled_copper - 0 0 0\nwaxed_exposed_chiseled_copper - 0 0 0\nwaxed_weathered_chiseled_copper - 0 0 0\n"
"waxed_oxidized_chiseled_copper - 0 0 0\ncut_copper_stairs - 0 16 11\nexposed_cut_copper_stairs - 0 16 11\nweathered_cut_copper_stairs - 0 16 11\n"
"oxidized_cut_copper_stairs - 0 16 11\nwaxed_cut_copper_stairs - 0 16 11\nwaxed_exposed_cut_copper_stairs - 0 16 11\n"
"waxed_weathered_cut_copper_stairs - 0 16 11\nwaxed_oxidized_cut_copper_stairs - 0 16 11\ncut_copper_slab - 0 17 3\nexposed_cut_copper_slab - 0 17 3\n"
"weathered_cut_copper_slab - 0 17 3\noxidized_cut_copper_slab - 0 17 3\nwaxed_cut_copper_slab - 0 17 3\nwaxed_exposed_cut_copper_slab - 0 17 3\n"
"waxed_weathered_cut_copper_slab - 0 17 3\nwaxed_oxidized_cut_copper_slab - 0 17 3\ncopper_door - 0 31 11\nexposed_copper_door - 0 31 11\n"
"weathered_copper_door - 0 31 11\noxidized_copper_door - 0 31 11\nwaxed_copper_door - 0 31 11\nwaxed_exposed_copper_door - 0 31 11\n"
"waxed_weathered_copper_door - 0 31 11\nwaxed_oxidized_copper_door - 0 31 11\ncopper_trapdoor - 0 46 15\nexposed_copper_trapdoor - 0 46 15\n"
"weathered_copper_trapdoor - 0 46 15\noxidized_copper_trapdoor - 0 46 15\nwaxed_copper_trapdoor - 0 46 15\nwaxed_exposed_copper_trapdoor - 0 46 15\n"
"waxed_weathered_copper_trapdoor - 0 46 15\nwaxed_oxidized_copper_trapdoor - 0 46 15\ncopper_grate - 0 7 1\nexposed_copper_grate - 0 7 1\n"
"weathered_copper_grate - 0 7 1\noxidized_copper_grate - 0 7 1\nwaxed_copper_grate - 0 7 1\nwaxed_exposed_copper_grate - 0 7 1\n"
"waxed_weathered_copper_grate - 0 7 1\nwaxed_oxidized_copper_grate - 0 7 1\ncopper_bulb - 0 101 3\nexposed_copper_bulb - 0 101 3\n"
"weathered_copper_bulb - 0 101 3\noxidized_copper_bulb - 0 101 3\nwaxed_copper_bulb - 0 101 3\nwaxed_exposed_copper_bulb - 0 101 3\n"
"waxed_weathered_copper_bulb - 0 101 3\nwaxed_oxidized_copper_bulb - 0 101 3\ncopper_chest - 0 25 1\nexposed_copper_chest - 0 25 1\n"
"weathered_copper_chest - 0 25 1\noxidized_copper_chest - 0 25 1\nwaxed_copper_chest - 0 25 1\nwaxed_exposed_copper_chest - 0 25 1\n"
"waxed_weathered_copper_chest - 0 25 1\nwaxed_oxidized_copper_chest - 0 25 1\ncopper_golem_statue - 0 102 1\nexposed_copper_golem_statue - 0 102 1\n"
"weathered_copper_golem_statue - 0 102 1\noxidized_copper_golem_statue - 0 102 1\nwaxed_copper_golem_statue - 0 102 1\n"
"waxed_exposed_copper_golem_statue - 0 102 1\nwaxed_weathered_copper_golem_statue - 0 102 1\nwaxed_oxidized_copper_golem_statue - 0 102 1\n"
"lightning_rod - 0 103 19\nexposed_lightning_rod - 0 103 19\nweathered_lightning_rod - 0 103 19\noxidized_lightning_rod - 0 103 19\n"
"waxed_lightning_rod - 0 103 19\nwaxed_exposed_lightning_rod - 0 103 19\nwaxed_weathered_lightning_rod - 0 103 19\n"
"waxed_oxidized_lightning_rod - 0 103 19\ndripstone_block - 0 0 0\nicicle o 0 104 20\npointed_dripstone o 0 105 5\nsulfur_spike o 0 105 5\n"
"cave_vines c S 106 1\ncave_vines_plant c S 107 1\nspore_blossom c 0 0 0\nazalea o 0 0 0\nflowering_azalea o 0 0 0\nmoss_carpet - 0 0 0\n"
"pink_petals c 0 108 0\nwildflowers c 0 108 0\nleaf_litter cr 0 109 0\nmoss_block - 0 0 0\nbig_dripleaf - 0 110 1\nbig_dripleaf_stem c 0 32 1\n"
"small_dripleaf c 0 111 3\nhanging_roots cr 0 7 1\nrooted_dirt - 0 0 0\nmud - 0 0 0\ndeepslate - 0 2 1\ncobbled_deepslate - 0 0 0\n"
"cobbled_deepslate_stairs - 0 16 11\ncobbled_deepslate_slab - 0 17 3\ncobbled_deepslate_wall - 0 39 3\npolished_deepslate - 0 0 0\n"
"polished_deepslate_stairs - 0 16 11\npolished_deepslate_slab - 0 17 3\npolished_deepslate_wall - 0 39 3\ndeepslate_tiles - 0 0 0\n"
"deepslate_tile_stairs - 0 16 11\ndeepslate_tile_slab - 0 17 3\ndeepslate_tile_wall - 0 39 3\ndeepslate_bricks - 0 0 0\n"
"deepslate_brick_stairs - 0 16 11\ndeepslate_brick_slab - 0 17 3\ndeepslate_brick_wall - 0 39 3\nchiseled_deepslate - 0 0 0\n"
"cracked_deepslate_bricks - 0 0 0\ncracked_deepslate_tiles - 0 0 0\ninfested_deepslate - 0 2 1\nsmooth_basalt - 0 0 0\nraw_iron_block - 0 0 0\n"
"raw_copper_block - 0 0 0\nraw_gold_block - 0 0 0\npotted_azalea_bush o 0 0 0\npotted_flowering_azalea_bush o 0 0 0\nochre_froglight - 15 2 1\n"
"verdant_froglight - 15 2 1\npearlescent_froglight - 15 2 1\nfrogspawn co 0 0 0\nreinforced_deepslate - 0 0 0\ndecorated_pot o 0 112 9\n"
"crafter - 0 113 45\ntrial_spawner o S 114 6\nvault o S 115 4\nheavy_core - 0 7 1\npale_moss_block - 0 0 0\npale_moss_carpet o 0 116 0\n"
"pale_hanging_moss c 0 117 0\nopen_eyeblossom c 0 0 0\nclosed_eyeblossom c 0 0 0\npotted_open_eyeblossom o 0 0 0\npotted_closed_eyeblossom o 0 0 0\n"
"firefly_bush c 2 0 0\n";
enum { MINY = -64, HEIGHT = 384, CELLS = 256 * HEIGHT };
enum { F_AIR = 1, F_NOCOL = 2, F_REPL = 4, F_NOOCC = 8, F_WATER = 16, F_LAVA = 32, F_LEAF = 64, F_SELF = 128 };
enum { T_NONE, T_GRASS, T_FOLIAGE, T_WATER, T_DRY, T_CONST };

typedef struct {
    char name[48];
    char *prop[12];
    u8 nval[12], nprop, flags, light, tint;
    char lk;
    u16 first, count, def;
    u32 color;
} Blk;

static Blk blk[1400];
static u16 *state_blk, blk_hash[4096], nstates;
static int nblk;

static Blk *block(const char *id) {
    id = bare(id);
    for (u32 h = hash(id, strlen(id)) & 4095; blk_hash[h]; h = (h + 1) & 4095)
        if (!strcmp(blk[blk_hash[h] - 1].name, id)) return blk + blk_hash[h] - 1;
    return nullptr;
}

static int val_index(const Blk *b, int p, const char *v, size_t n) {
    const char *s = strchr(b->prop[p], '=') + 1;
    for (int i = 0; i < b->nval[p]; i++) {
        size_t l = strcspn(s, ",;\n");
        if (l == n && !memcmp(s, v, n)) return i;
        s += l + 1;
    }
    return -1;
}

static int prop_index(const Blk *b, const char *k, size_t n) {
    for (int p = 0; p < b->nprop; p++)
        if (!strncmp(b->prop[p], k, n) && b->prop[p][n] == '=') return p;
    return -1;
}

static int state_val(const Blk *b, int state, int p) {
    int r = state - b->first;
    for (int i = b->nprop - 1; i > p; i--) r /= b->nval[i];
    return r % b->nval[p];
}

static const char *state_str(const Blk *b, int state, int p, size_t *n) {
    const char *s = strchr(b->prop[p], '=') + 1;
    for (int i = state_val(b, state, p); i--;) s += strcspn(s, ",;\n") + 1;
    *n = strcspn(s, ",;\n");
    return s;
}

static bool state_is(int st, const char *k, const char *v) {
    const Blk *b = blk + state_blk[st];
    int p = prop_index(b, k, strlen(k));
    return p >= 0 && state_val(b, st, p) == val_index(b, p, v, strlen(v));
}

static int state_of(const J *j) {
    const char *id = j->t == 's' ? j->s : js(j, "Name");
    if (!id) id = js(j, "id");
    Blk *b = block(id ? id : "air");
    if (!b) die("unknown block %s", id);
    int st = b->first + b->def;
    J *ps = jget(j, "Properties");
    if (!ps) ps = jget(j, "properties");
    for (J *p = ps ? ps->kid : nullptr; p; p = p->next) {
        int i = prop_index(b, p->k, strlen(p->k)), v = i < 0 || p->t != 's' ? -1 : val_index(b, i, p->s, strlen(p->s)), m = 1;
        if (v < 0) die("bad property %s on %s", p->k, id);
        for (int q = b->nprop - 1; q > i; q--) m *= b->nval[q];
        st += (v - state_val(b, st, i)) * m;
    }
    return st;
}

static u16 S_AIR, S_WATER, S_LAVA, S_STONE, S_DIRT, S_BEDROCK;

static void blocks_init(void) {
    static char *sets[128];
    static const struct { const char *n; u8 tint; u32 c; } tints[] = {
        {"grass_block", T_GRASS}, {"short_grass", T_GRASS}, {"tall_grass", T_GRASS}, {"fern", T_GRASS}, {"large_fern", T_GRASS},
        {"potted_fern", T_GRASS}, {"bush", T_GRASS}, {"sugar_cane", T_GRASS}, {"pink_petals", T_GRASS}, {"wildflowers", T_GRASS},
        {"oak_leaves", T_FOLIAGE}, {"jungle_leaves", T_FOLIAGE}, {"acacia_leaves", T_FOLIAGE}, {"dark_oak_leaves", T_FOLIAGE},
        {"mangrove_leaves", T_FOLIAGE}, {"vine", T_FOLIAGE}, {"leaf_litter", T_DRY}, {"water", T_WATER}, {"bubble_column", T_WATER},
        {"water_cauldron", T_WATER}, {"spruce_leaves", T_CONST, 0x619961}, {"birch_leaves", T_CONST, 0x80a755}};
    int ns = 0;
    for (char *s = (char *)PROPSETS; *s; s = strchr(s, '\n') + 1) sets[ns++] = s;
    for (const char *s = BLOCKS; *s; s = strchr(s, '\n') + 1) {
        Blk *b = blk + nblk;
        char fl[8], lt[8];
        int set, def;
        if (sscanf(s, "%47s %7s %7s %d %d", b->name, fl, lt, &set, &def) != 5) die("block table is damaged");
        b->def = def;
        for (char *f = fl; *f; f++) b->flags |= *f == 'a' ? F_AIR : *f == 'c' ? F_NOCOL : *f == 'r' ? F_REPL : *f == 'o' ? F_NOOCC : 0;
        b->lk = *lt;
        b->light = atoi(lt + (*lt == 'L'));
        b->count = 1;
        for (char *p = sets[set]; *p != '\n'; p += *p == ';') {
            int v = 1;
            b->prop[b->nprop] = p;
            for (; *p != ';' && *p != '\n'; p++) v += *p == ',';
            b->nval[b->nprop++] = v;
            b->count *= v;
        }
        if (strstr(b->name, "leaves")) b->flags |= F_LEAF;
        if (strstr(b->name, "glass") || strstr(b->name, "ice")) b->flags |= F_SELF;
        if (!strcmp(b->name, "water") || !strcmp(b->name, "bubble_column")) b->flags |= F_WATER;
        if (!strcmp(b->name, "lava")) b->flags |= F_LAVA;
        for (int i = 0; i < LEN(tints); i++)
            if (!strcmp(tints[i].n, b->name)) b->tint = tints[i].tint, b->color = tints[i].c;
        b->first = nstates;
        nstates += b->count;
        u32 h = hash(b->name, strlen(b->name)) & 4095;
        while (blk_hash[h]) h = (h + 1) & 4095;
        blk_hash[h] = ++nblk;
    }
    state_blk = xalloc(nstates * sizeof *state_blk);
    for (int i = 0; i < nblk; i++)
        for (int k = 0; k < blk[i].count; k++) state_blk[blk[i].first + k] = i;
#define ST(n) (block(n)->first + block(n)->def)
    S_AIR = ST("air"), S_WATER = ST("water"), S_LAVA = ST("lava"), S_STONE = ST("stone"), S_DIRT = ST("dirt"), S_BEDROCK = ST("bedrock");
}

static int emission(int st) {
    const Blk *b = blk + state_blk[st];
    if (b->lk == 'L') return state_is(st, "lit", "true") ? b->light : 0;
    if (b->lk != 'S') return b->light;
    if (!strcmp(b->name, "light")) return state_val(b, st, prop_index(b, "level", 5));
    if (!strncmp(b->name, "cave_vines", 10)) return state_is(st, "berries", "true") ? 14 : 0;
    if (!strcmp(b->name, "glow_lichen")) return st == b->first + b->def ? 0 : 7;
    if (!strcmp(b->name, "sea_pickle")) return state_is(st, "waterlogged", "true") ? 6 + 3 * state_val(b, st, prop_index(b, "pickles", 7)) : 0;
    return 0;
}

typedef struct { u64 a, b; } Rng;

static u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }

static u64 rlong(Rng *r) {
    u64 a = r->a, b = r->b, o = rotl(a + b, 17) + a;
    b ^= a;
    r->a = rotl(a, 49) ^ b ^ b << 21;
    r->b = rotl(b, 28);
    return o;
}

static Rng rfix(u64 a, u64 b) { return a | b ? (Rng){a, b} : (Rng){0x9e3779b97f4a7c15ull, 0x6a09e667f3bcc909ull}; }

static u64 mix13(u64 x) {
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9ull;
    x = (x ^ x >> 27) * 0x94d049bb133111ebull;
    return x ^ x >> 31;
}

static Rng rseed(i64 s) {
    u64 a = (u64)s ^ 0x6a09e667f3bcc909ull;
    return rfix(mix13(a), mix13(a + 0x9e3779b97f4a7c15ull));
}

static Rng rfork(Rng *r) {
    u64 a = rlong(r), b = rlong(r);
    return (Rng){a, b};
}

static int rint_(Rng *r, u32 n) {
    u64 m = (rlong(r) & 0xffffffff) * n;
    if ((u32)m < n)
        for (u32 t = -n % n; (u32)m < t;) m = (rlong(r) & 0xffffffff) * n;
    return m >> 32;
}

static float rfloat(Rng *r) { return (rlong(r) >> 40) * 0x1p-24f; }
static double rdouble(Rng *r) { return (rlong(r) >> 11) * 0x1p-53; }

static i64 pos_seed(int x, int y, int z) {
    u64 l = (i64)(int)(x * 3129871u) ^ (i64)z * 116129781ll ^ (i64)y;
    return (i64)(l * l * 42317861u + l * 11) >> 16;
}

static Rng rat(Rng f, int x, int y, int z) { return rfix(pos_seed(x, y, z) ^ f.a, f.b); }

static Rng rhash(Rng f, const char *s) {
    u8 h[16];
    u64 a = 0, b = 0;
    EVP_Digest(s, strlen(s), h, nullptr, EVP_md5(), nullptr);
    for (int i = 0; i < 8; i++) a = a << 8 | h[i], b = b << 8 | h[i + 8];
    return rfix(a ^ f.a, b ^ f.b);
}

typedef struct {
    double ox, oy, oz, freq, smear;
    float amp;
    u8 p[256];
} Perlin;

typedef struct {
    int n;
    Perlin *o;
} Noise;

typedef struct { int sx, sy, sz, x, y, z, tx, ty, tz; } Vol;

static const float GRAD[16][3] = {{1, 1, 0}, {-1, 1, 0}, {1, -1, 0}, {-1, -1, 0}, {1, 0, 1}, {-1, 0, 1}, {1, 0, -1}, {-1, 0, -1},
                                  {0, 1, 1}, {0, -1, 1}, {0, 1, -1}, {0, -1, -1}, {1, 1, 0}, {0, -1, 1}, {-1, 1, 0}, {0, -1, -1}};

static u64 jseed(i64 s) { return (s ^ 0x5DEECE66Dull) & 0xffffffffffffull; }

static int jnext(u64 *s, int bits) {
    *s = (*s * 0x5DEECE66Dull + 11) & 0xffffffffffffull;
    return (int)(u32)(*s >> (48 - bits));
}

static int jint(u64 *s, int n) {
    if (!(n & (n - 1))) return (i64)n * jnext(s, 31) >> 31;
    for (;;) {
        int v = jnext(s, 31), r = v % n;
        if ((i64)v - r + n - 1 <= INT32_MAX) return r;
    }
}

static i64 jlong(u64 *s) {
    u64 hi = (u64)(i64)jnext(s, 32) << 32;
    return hi + (u64)(i64)jnext(s, 32);
}

static double jdouble(u64 *s) {
    i64 hi = (i64)jnext(s, 26) << 27;
    return (hi + jnext(s, 27)) * 0x1p-53;
}

static void perlin_init(Perlin *p, Rng *r, u64 *old, double freq, float amp, double smear) {
    double *at[3] = {&p->ox, &p->oy, &p->oz};
    for (int i = 0; i < 3; i++) *at[i] = (old ? jdouble(old) : rdouble(r)) * 256;
    p->freq = freq, p->amp = amp, p->smear = smear;
    for (int i = 0; i < 256; i++) p->p[i] = i;
    for (int i = 0; i < 256; i++) {
        int j = i + (old ? jint(old, 256 - i) : rint_(r, 256 - i));
        u8 t = p->p[i];
        p->p[i] = p->p[j], p->p[j] = t;
    }
}

static double wrap(double v) { return v >= -0x1.fffffffffffffp23 && v < 0x1.fffffffffffffp23 ? v : v - floor(v / 0x1p25 + 0.5) * 0x1p25; }
static float smooth(float t) { return t * t * t * (t * (t * 6 - 15) + 10); }
static float lerpf(float t, float a, float b) { return a + t * (b - a); }
static float dot3(const float *g, float x, float y, float z) { return g[0] * x + g[1] * y + g[2] * z; }

static double fudge(const Perlin *p, double y, double fy) {
    double t = y >= 0 && y < fy ? y : fy;
    return (int)floor(t / p->smear + (double)1e-7f) * p->smear;
}

static float perlin(const Perlin *p, double x, double y, double z) {
    double X = wrap(x) + p->ox, Y = wrap(y) + p->oy, Z = wrap(z) + p->oz;
    int ix = floor(X), iy = floor(Y), iz = floor(Z);
    double dy = Y - iy;
    float fx = X - ix, fy = p->smear ? dy - fudge(p, y, dy) : dy, fz = Z - iz;
#define P(i) p->p[(i) & 255]
#define G(i) GRAD[P(i) & 15]
    int a = P(ix), b = P(ix + 1), aa = P(a + iy), ab = P(a + iy + 1), ba = P(b + iy), bb = P(b + iy + 1);
    float g[8] = {dot3(G(aa + iz), fx, fy, fz), dot3(G(ba + iz), fx - 1, fy, fz), dot3(G(ab + iz), fx, fy - 1, fz), dot3(G(bb + iz), fx - 1, fy - 1, fz),
                  dot3(G(aa + iz + 1), fx, fy, fz - 1), dot3(G(ba + iz + 1), fx - 1, fy, fz - 1), dot3(G(ab + iz + 1), fx, fy - 1, fz - 1), dot3(G(bb + iz + 1), fx - 1, fy - 1, fz - 1)};
    float u = smooth(fx), v = smooth(dy), w = smooth(fz);
    return lerpf(w, lerpf(v, lerpf(u, g[0], g[1]), lerpf(u, g[2], g[3])), lerpf(v, lerpf(u, g[4], g[5]), lerpf(u, g[6], g[7])));
}

static float noise(const Noise *n, double x, double y, double z) {
    float s = 0;
    for (const Perlin *p = n->o; p < n->o + n->n; p++) s += p->amp * perlin(p, x * p->freq, y * p->freq, z * p->freq);
    return s;
}

static void noise_volume(const Noise *n, float *out, const Vol *v, double xz, double ys, float amp) {
    for (const Perlin *p = n->o; p < n->o + n->n; p++) {
        double fxz = xz * p->freq, fy = ys * p->freq;
        float am = amp * p->amp, *o = out;
        for (int i = 0; i < v->sx; i++) {
            double X = wrap((v->x + i * v->tx) * fxz) + p->ox;
            int ix = floor(X), a = P(ix), b = P(ix + 1);
            float x = X - ix, u = smooth(x);
            for (int k = 0; k < v->sz; k++) {
                double Z = wrap((v->z + k * v->tz) * fxz) + p->oz;
                int iz = floor(Z), last = INT32_MIN;
                float z = Z - iz, w = smooth(z), c[8] = {}, g[8] = {};
                for (int j = 0; j < v->sy; j++) {
                    double yy = (v->y + j * v->ty) * fy, Y = wrap(yy) + p->oy;
                    int iy = floor(Y);
                    double dy = Y - iy;
                    float t = smooth(dy), y = p->smear ? dy - fudge(p, yy, dy) : dy;
                    if (iy != last) {
                        int h[4] = {P(a + iy), P(b + iy), P(a + iy + 1), P(b + iy + 1)};
                        for (int q = 0; q < 8; q++) {
                            const float *gr = G(h[q & 3] + iz + (q >> 2));
                            c[q] = gr[0] * (x - (q & 1)) + gr[2] * (z - (q >> 2));
                            g[q] = gr[1];
                        }
                        last = iy;
                    }
                    float y1 = y - 1;
                    *o++ += am * lerpf(w, lerpf(t, lerpf(u, c[0] + g[0] * y, c[1] + g[1] * y), lerpf(u, c[2] + g[2] * y1, c[3] + g[3] * y1)),
                                       lerpf(t, lerpf(u, c[4] + g[4] * y, c[5] + g[5] * y), lerpf(u, c[6] + g[6] * y1, c[7] + g[7] * y1)));
                }
            }
        }
    }
}

enum { D_CONST, D_ADD, D_SUB, D_MUL, D_DIV, D_MIN, D_MAX, D_ABS, D_SQUARE, D_CUBE, D_HALFN, D_QUARTERN, D_NEG, D_SQUEEZE, D_CLAMP, D_CACHE, D_LERP, D_RANGE,
       D_INTERVAL, D_NOISE, D_SHIFTED, D_SHIFTA, D_SHIFTB, D_GRAD, D_UPSCALE, D_SPLINE, D_TOP, D_BLENDED, D_SLICE };
enum { AX = 1, AY = 2, AZ = 4 };

typedef struct Spline {
    int n, coord;
    float k, *loc, *der;
    struct Spline *val;
} Spline;

typedef struct Df {
    u8 op, ax, axis;
    int n, id;
    float a, b, c;
    int i0, i1, i2, cell[3];
    double xz, ys;
    struct Df *k[16];
    float th[16];
    Noise ns[3];
    Spline *sp;
} Df;

typedef struct {
    Vol v;
    float *b;
    size_t cap;
    int px, py, pz;
    float val;
    bool has, hv;
} Cache;

typedef struct Rule {
    u8 op;
    bool neg, f1, f2;
    int i0, i1, i2, slot;
    double lo, hi;
    Rng rng;
    const Noise *ns;
    Df *d[3];
    struct Rule *kid, *next;
    u64 biomes[2];
} Rule;

typedef struct Climate {
    struct Climate *kid[20];
    int n, biome, ord;
    int lo[7], hi[7];
} Climate;

typedef struct {
    char name[40];
    float temp, rain;
    u32 grass, foliage, water, dry, sky, fog;
    u8 mod;
    bool wet, frozen;
} Biome;

static struct {
    Arena mem;
    Rng rand;
    u64 zoom;
    int caches, slots, sea, nbiome, epoch;
    struct { const char *k; Df *f; } dfs[128];
    struct { const char *k; Noise n; } noises[128];
    struct { const char *k; Rule *r; } rules[128];
    int ndf, nnoise, nrule;
    Df *density, *climate[6], *surface, *aq[5], *aqsurf;
    Rule *material;
    Climate *tree;
    J *spawn;
    Biome biome[96];
    u16 bands[192];
    Noise clay, surf, surf2, pillar, roof, badsurf;
    i64 seed;
} W;

static void noise_build(Noise *o, const J *j, const char *id, i64 seed) {
    int base = jnum(j, "base_octave", 0), cnt = jnum(j, "octave_count", 1), n = 0;
    double amp = jnum(j, "base_amplitude", 1), am[32], sum = 0, dev = 0, f = pow(2, base);
    J *m = jget(j, "amplitude_modifiers"), *it = m ? m->kid : nullptr;
    if (jget(j, "normalize")) die("noise %s uses unsupported normalization", id ? id : "");
    amp *= pow(0.5, -(cnt - 1)) / (pow(0.5, -cnt) - 1);
    Rng a[2];
    u64 old = jseed(seed);
    i64 fork[2];
    if (id) {
        char *full = fmt("minecraft:%s", id);
        Rng r = rhash(W.rand, full);
        a[0] = rfork(&r), a[1] = rfork(&r);
        free(full);
    } else fork[0] = jlong(&old), fork[1] = jlong(&old);
    o->o = anew(&W.mem, sizeof(Perlin) * cnt * 2);
    for (int i = 0; i < cnt; i++, f *= 2, amp *= 0.5) {
        double mod = m ? it->n : 1;
        if (it) it = it->next;
        if (!mod) continue;
        char s[24];
        snprintf(s, sizeof s, "octave_%d", base + i);
        int code = 0;
        for (char *c = s; *c; c++) code = (int)((u32)code * 31u + (u8)*c);
        am[n] = amp * mod;
        for (int k = 0; k < 2; k++) {
            Rng r = id ? rhash(a[k], s) : (Rng){};
            u64 q = id ? 0 : jseed(code ^ fork[k]);
            perlin_init(o->o + n * 2 + k, &r, id ? nullptr : &q, k ? f * 1.0181268882175227 : f, 0, 0);
        }
        sum += fabs(am[n]);
        double d = 0.2702247831245211 * fabs(am[n++]);
        dev += d * d;
    }
    dev = sqrt(dev);
    double k = dev ? sum * 0.3333333333333333 / (dev * sqrt(2)) : 0;
    for (int i = 0; i < n * 2; i++) o->o[i].amp = k * am[i / 2];
    o->n = n * 2;
}

static const Noise *get_noise(const char *id) {
    id = bare(id);
    for (int i = 0; i < W.nnoise; i++)
        if (!strcmp(W.noises[i].k, id)) return &W.noises[i].n;
    Arena a = nullptr;
    J *j = jar_json(&a, "data/minecraft/worldgen/noise/%s.json", id);
    if (!j) die("missing noise %s", id);
    Noise *o = &W.noises[W.nnoise].n;
    noise_build(o, j, id, 0);
    W.noises[W.nnoise].k = strcpy(anew(&W.mem, strlen(id) + 1), id);
    afree(&a);
    if (++W.nnoise == LEN(W.noises)) die("too many noises");
    return o;
}

static Df *df_parse(const J *j);

static Df *df_new(int op, int ax) {
    Df *f = anew(&W.mem, sizeof *f);
    *f = (Df){.op = op, .ax = ax};
    return f;
}

static Df *df_named(const char *id) {
    id = bare(id);
    for (int i = 0; i < W.ndf; i++)
        if (!strcmp(W.dfs[i].k, id)) return W.dfs[i].f;
    J *j = jar_json(&W.mem, "data/minecraft/worldgen/density_function/%s.json", id);
    if (!j) die("missing density function %s", id);
    Df *f = df_parse(j);
    W.dfs[W.ndf].k = strcpy(anew(&W.mem, strlen(id) + 1), id);
    W.dfs[W.ndf].f = f;
    if (++W.ndf == LEN(W.dfs)) die("too many density functions");
    return f;
}

static int sp_coord(Df *f, const J *j) {
    Df *c = df_parse(j);
    for (int i = 0; i < f->n; i++)
        if (f->k[i] == c) return i;
    if (f->n == 8) die("spline has too many coordinates");
    f->ax |= c->ax;
    f->k[f->n] = c;
    return f->n++;
}

static void sp_parse(Df *f, Spline *s, const J *j) {
    *s = (Spline){.coord = -1};
    if (j->t == 'n') {
        s->k = j->n;
        return;
    }
    s->coord = sp_coord(f, jget(j, "coordinate"));
    const J *p = jget(j, "points")->kid;
    for (const J *q = p; q; q = q->next) s->n++;
    s->loc = anew(&W.mem, s->n * 4);
    s->der = anew(&W.mem, s->n * 4);
    s->val = anew(&W.mem, s->n * sizeof *s);
    for (int i = 0; i < s->n; i++, p = p->next) {
        s->loc[i] = jnum(p, "location", 0);
        s->der[i] = jnum(p, "derivative", 0);
        sp_parse(f, s->val + i, jget(p, "value"));
    }
}

static Noise fbm(Rng *r, int oct, double smear, double amp) {
    Noise n = {oct, anew(&W.mem, oct * sizeof(Perlin))};
    amp /= pow(2, oct) - 1;
    double f = 1;
    for (int i = 0; i < oct; i++, f /= 2, amp *= 2) perlin_init(n.o + i, r, nullptr, f, amp, smear * f);
    return n;
}

static Df *df_parse(const J *j) {
    static const struct { const char *n; u8 op; } ops[] = {
        {"add", D_ADD}, {"sub", D_SUB}, {"mul", D_MUL}, {"div", D_DIV}, {"min", D_MIN}, {"max", D_MAX}, {"abs", D_ABS}, {"square", D_SQUARE},
        {"cube", D_CUBE}, {"half_negative", D_HALFN}, {"quarter_negative", D_QUARTERN}, {"negate", D_NEG}, {"squeeze", D_SQUEEZE}, {"clamp", D_CLAMP},
        {"cache", D_CACHE}, {"lerp", D_LERP}, {"range_choice", D_RANGE}, {"interval_select", D_INTERVAL}, {"noise", D_NOISE}, {"shift_a", D_SHIFTA},
        {"shift_b", D_SHIFTB}, {"gradient", D_GRAD}, {"upscale", D_UPSCALE}, {"spline", D_SPLINE}, {"find_top_surface", D_TOP},
        {"old_blended_noise", D_BLENDED}, {"slice", D_SLICE}};
    if (!j) die("density function is damaged");
    if (j->t == 's') return df_named(j->s);
    Df *f = df_new(D_CONST, 0);
    if (j->t == 'n') return f->a = j->n, f;
    const char *t = bare(js(j, "type"));
    if (!t) die("density function has no type");
    if (!strcmp(t, "blend_density")) return df_parse(jget(j, "input"));
    if (!strcmp(t, "blend_alpha")) return f->a = 1, f;
    if (!strcmp(t, "blend_offset") || !strcmp(t, "beardifier")) return f;
    int op = 0;
    for (int i = 0; i < LEN(ops); i++)
        if (!strcmp(ops[i].n, t)) op = ops[i].op;
    if (!op) die("unsupported density function %s", t);
    f->op = op;
#define KID(s) (f->k[f->n++] = df_parse(jget(j, s)))
    switch (op) {
    case D_ADD ... D_MAX: KID("left"), KID("right"); break;
    case D_CLAMP: f->a = jnum(j, "min", 0), f->b = jnum(j, "max", 0); [[fallthrough]];
    case D_ABS ... D_SQUEEZE: KID("input"); break;
    case D_CACHE: KID("input"), f->id = W.caches++; break;
    case D_LERP: KID("alpha"), KID("first"), KID("second"); break;
    case D_RANGE:
        KID("input"), KID("when_in_range"), KID("when_out_of_range");
        f->a = jnum(j, "min_inclusive", 0), f->b = jnum(j, "max_exclusive", 0);
        break;
    case D_INTERVAL: {
        KID("input");
        int n = 0;
        for (J *q = jget(j, "functions")->kid; q; q = q->next) {
            if (f->n == LEN(f->k)) die("interval_select is too large");
            f->k[f->n++] = df_parse(q);
        }
        for (J *q = jget(j, "thresholds")->kid; q; q = q->next) f->th[n++] = q->n;
        f->i0 = n;
        break;
    }
    case D_NOISE:
        f->ns[0] = *get_noise(js(j, "noise"));
        f->xz = jnum(j, "xz_scale", 1), f->ys = jnum(j, "y_scale", 1);
        f->ax = AX | AZ | (f->ys ? AY : 0);
        if (jget(j, "shift_y")) die("unsupported noise shift_y");
        if (jget(j, "shift_x")) f->op = D_SHIFTED, KID("shift_x"), KID("shift_z");
        break;
    case D_SHIFTA:
    case D_SHIFTB: f->ns[0] = *get_noise(js(j, "noise")), f->ax = AX | AZ; break;
    case D_GRAD: {
        const char *ax = js(j, "axis");
        if (jget(j, "tiling") || jget(j, "from_coordinate")->t != 'n') die("unsupported gradient");
        f->axis = ax ? *ax - 'x' : 1;
        f->ax = 1 << f->axis;
        int a = jnum(j, "from_coordinate", 0), b = jnum(j, "to_coordinate", 0);
        if (a == b) b = a + 1;
        f->a = jnum(j, "from_value", 0);
        f->b = ((float)jnum(j, "to_value", 0) - f->a) / (float)(b - a);
        f->i0 = a, f->i1 = MIN(a, b), f->i2 = MAX(a, b);
        break;
    }
    case D_UPSCALE:
        KID("input");
        for (int i = 0; i < 3; i++) {
            J *q = jget(j, (char[]){'x' + i, 0});
            if (!q || strcmp(js(q, "mode"), "interpolate_linear")) die("unsupported upscale mode");
            f->cell[i] = jnum(q, "cell_size", 1);
        }
        break;
    case D_SPLINE: f->sp = anew(&W.mem, sizeof *f->sp), sp_parse(f, f->sp, jget(j, "spline")); break;
    case D_TOP: KID("density"), KID("upper_bound"), f->i0 = jnum(j, "lower_bound", 0), f->i1 = jnum(j, "cell_height", 1); break;
    case D_BLENDED: {
        Rng r = rhash(W.rand, "minecraft:terrain");
        double yf = jnum(j, "y_factor", 1), sm = 684.412 * jnum(j, "y_scale", 1) * jnum(j, "smear_scale_multiplier", 1);
        f->xz = 684.412 * jnum(j, "xz_scale", 1), f->ys = 684.412 * jnum(j, "y_scale", 1);
        f->ns[0] = fbm(&r, 16, sm, 0.9999847412109375);
        f->ns[1] = fbm(&r, 16, sm, 0.9999847412109375);
        f->ns[2] = fbm(&r, 8, sm / yf, 12.75);
        f->a = jnum(j, "xz_factor", 1), f->b = yf;
        f->ax = AX | AY | AZ;
        break;
    }
    case D_SLICE: KID("input"), f->axis = *js(j, "axis") - 'x', f->i0 = jnum(j, "coordinate", 0); break;
    }
    for (int i = 0; i < f->n; i++) f->ax |= f->k[i]->ax;
    if (op == D_TOP) f->ax &= ~AY;
    if (op == D_SLICE) f->ax &= ~(1 << f->axis);
    return f;
}

enum { ARENA_FLOATS = 24 << 20, AQ = 8 * 40 * 8 };
typedef struct {
    float *mem, *p;
    Cache *c;
    int ncache, epoch;
    const Climate *last;
    struct { u64 stamp; float v; } slot[128];
} Ctx;

static _Thread_local Ctx T;
static _Thread_local struct Gen *gen;

static float *tmp(size_t n) {
    float *r = T.p;
    if ((T.p += n) > T.mem + ARENA_FLOATS) die("density arena is too small");
    return r;
}

static float df_point(const Df *f, int x, int y, int z);
static void df_volume(const Df *f, const Vol *v, float *o);

static float sp_eval(const Spline *s, float *const *c, int i) {
    if (s->coord < 0) return s->k;
    float x = c[s->coord][i];
    int n = s->n - 1, k = 1;
    if (x <= s->loc[0]) return sp_eval(s->val, c, i) + (s->der[0] ? s->der[0] * (x - s->loc[0]) : 0);
    if (x >= s->loc[n]) return sp_eval(s->val + n, c, i) + (s->der[n] ? s->der[n] * (x - s->loc[n]) : 0);
    while (k < n && x >= s->loc[k]) k++;
    float a = sp_eval(s->val + k - 1, c, i), b = sp_eval(s->val + k, c, i), w = s->loc[k] - s->loc[k - 1], d = b - a, t = (x - s->loc[k - 1]) / w;
    return lerpf(t, a, b) + t * (1 - t) * lerpf(t, s->der[k - 1] * w - d, -s->der[k] * w + d);
}

static int top_surface(const Df *f, int x, int z, float up) {
    int y = (int)floorf(up / (float)f->i1) * f->i1;
    for (; y > f->i0; y -= f->i1)
        if (df_point(f->k[0], x, y, z) > 0) return y;
    return f->i0;
}

static float unary(const Df *f, float v) {
    switch (f->op) {
    case D_ABS: return fabsf(v);
    case D_SQUARE: return v * v;
    case D_CUBE: return v * v * v;
    case D_HALFN: return v > 0 ? v : v * 0.5f;
    case D_QUARTERN: return v > 0 ? v : v * 0.25f;
    case D_NEG: return -v;
    case D_CLAMP: return CLAMP(v, f->a, f->b);
    }
    v = CLAMP(v, -1.f, 1.f);
    return v / 2 - v * v * v / 24;
}

static float binary(int op, float a, float b) {
    switch (op) {
    case D_ADD: return a + b;
    case D_SUB: return a - b;
    case D_MUL: return a * b;
    case D_DIV: return a / b;
    case D_MIN: return b < a ? b : a;
    }
    return b > a ? b : a;
}

static float gradient(const Df *f, int c) { return f->a + (float)(CLAMP(c, f->i1, f->i2) - f->i0) * f->b; }

static int interval(const Df *f, float v) {
    int i = 0;
    while (i < f->i0 && v >= f->th[i]) i++;
    return i + 1;
}

static float df_point(const Df *f, int x, int y, int z) {
    float *save = T.p, r = 0;
    switch (f->op) {
    case D_CONST: return f->a;
    case D_ADD ... D_MAX: return binary(f->op, df_point(f->k[0], x, y, z), df_point(f->k[1], x, y, z));
    case D_ABS ... D_CLAMP: return unary(f, df_point(f->k[0], x, y, z));
    case D_CACHE: {
        Cache *c = T.c + f->id;
        if (c->hv && c->px == x && c->py == y && c->pz == z) return c->val;
        if (c->has) {
            const Vol *v = &c->v;
            int i = x - v->x, j = y - v->y, k = z - v->z;
            if (i >= 0 && j >= 0 && k >= 0 && i < v->sx * v->tx && j < v->sy * v->ty && k < v->sz * v->tz && !(i % v->tx) && !(j % v->ty) && !(k % v->tz))
                return c->b[j / v->ty + (k / v->tz + i / v->tx * v->sz) * v->sy];
        }
        r = df_point(f->k[0], x, y, z);
        c->px = x, c->py = y, c->pz = z, c->val = r, c->hv = true;
        return r;
    }
    case D_LERP:
        r = df_point(f->k[0], x, y, z);
        if (r == 0) return df_point(f->k[1], x, y, z);
        if (r == 1) return df_point(f->k[2], x, y, z);
        return lerpf(r, df_point(f->k[1], x, y, z), df_point(f->k[2], x, y, z));
    case D_RANGE: r = df_point(f->k[0], x, y, z); return df_point(f->k[r >= f->a && r < f->b ? 1 : 2], x, y, z);
    case D_INTERVAL: return df_point(f->k[interval(f, df_point(f->k[0], x, y, z))], x, y, z);
    case D_NOISE: return noise(f->ns, x * f->xz, y * f->ys, z * f->xz);
    case D_SHIFTED: return noise(f->ns, x * f->xz + (double)df_point(f->k[0], x, y, z), y * f->ys, z * f->xz + (double)df_point(f->k[1], x, y, z));
    case D_SHIFTA: return noise(f->ns, x * 0.25, 0, z * 0.25) * 4;
    case D_SHIFTB: return noise(f->ns, z * 0.25, x * 0.25, 0) * 4;
    case D_GRAD: return gradient(f, f->axis == 0 ? x : f->axis == 1 ? y : z);
    case D_UPSCALE: {
        int c[3], q[3] = {x, y, z};
        for (int i = 0; i < 3; i++) c[i] = ((q[i] % f->cell[i]) + f->cell[i]) % f->cell[i];
        if (!c[0] && !c[1] && !c[2]) return df_point(f->k[0], x, y, z);
        float b[8], w[3];
        df_volume(f->k[0], &(Vol){2, 2, 2, x - c[0], y - c[1], z - c[2], f->cell[0], f->cell[1], f->cell[2]}, b);
        for (int i = 0; i < 3; i++) w[i] = (float)c[i] / (float)f->cell[i];
        for (int i = 0; i < 4; i++) b[i] = (1 - w[0]) * b[i] + w[0] * b[i + 4];
        for (int i = 0; i < 2; i++) b[i] = (1 - w[2]) * b[i] + w[2] * b[i + 2];
        return (1 - w[1]) * b[0] + w[1] * b[1];
    }
    case D_SPLINE: {
        float v[8], *p[8];
        for (int i = 0; i < f->n; i++) v[i] = df_point(f->k[i], x, y, z), p[i] = v + i;
        return sp_eval(f->sp, p, 0);
    }
    case D_TOP: return top_surface(f, x, z, df_point(f->k[1], x, y, z));
    case D_BLENDED:
        r = noise(f->ns + 2, x * (f->xz / (double)f->a), y * (f->ys / (double)f->b), z * (f->xz / (double)f->a)) + 0.5f;
        r = CLAMP(r, 0.f, 1.f);
        if (r == 0) return noise(f->ns, x * f->xz, y * f->ys, z * f->xz);
        if (r == 1) return noise(f->ns + 1, x * f->xz, y * f->ys, z * f->xz);
        return lerpf(r, noise(f->ns, x * f->xz, y * f->ys, z * f->xz), noise(f->ns + 1, x * f->xz, y * f->ys, z * f->xz));
    case D_SLICE: return df_point(f->k[0], f->axis == 0 ? f->i0 : x, f->axis == 1 ? f->i0 : y, f->axis == 2 ? f->i0 : z);
    }
    T.p = save;
    return r;
}

typedef struct { int n, min, step, cells, off, size; bool flat; } Plan;

static Plan plan(int min, int size, int step, int cell) {
    if (size == 1) step = cell;
    int hi = min + (size - 1) * step, m = ((min % cell) + cell) % cell;
    if (!(step % cell) && !m) return (Plan){size, min, step, size, 0, 1, true};
    if (step != 1 && size != 1) die("unsupported upscale volume");
    int a = (min - m) / cell, b = (hi - ((hi % cell) + cell) % cell) / cell;
    return (Plan){(hi % cell ? b + 1 : b) - a + 1, a * cell, cell, b - a + 1, a * cell - min, cell, false};
}

static void upscale(const Df *f, const Vol *v, float *o) {
    Plan px = plan(v->x, v->sx, v->tx, f->cell[0]), py = plan(v->y, v->sy, v->ty, f->cell[1]), pz = plan(v->z, v->sz, v->tz, f->cell[2]);
    if (px.flat && py.flat && pz.flat) return df_volume(f->k[0], v, o);
    Vol s = {px.n, py.n, pz.n, px.min, py.min, pz.min, px.step, py.step, pz.step};
    float *in = tmp((size_t)px.n * py.n * pz.n), *plane = tmp((size_t)py.n * pz.n), *row = tmp(py.n);
    float iy = 1.f / (float)py.size, iz = 1.f / (float)pz.size;
    df_volume(f->k[0], &s, in);
    int ps = py.n * pz.n;
    for (int x = 0; x < v->sx; x++) {
        int c = (x - px.off) / px.size, r = (x - px.off) % px.size;
        const float *a = in + c * ps, *b = in + MIN(c + 1, px.n - 1) * ps;
        float t = (float)r / (float)px.size;
        if (px.flat) memcpy(plane, a, ps * 4);
        else for (int i = 0; i < ps; i++) plane[i] = (1 - t) * a[i] + t * b[i];
        for (int z = 0; z < v->sz; z++) {
            c = (z - pz.off) / pz.size, r = (z - pz.off) % pz.size;
            a = plane + c * py.n, b = plane + MIN(c + 1, pz.n - 1) * py.n;
            t = (float)r / (float)pz.size;
            if (pz.flat) memcpy(row, a, py.n * 4);
            else if (py.flat) for (int i = 0; i < py.n; i++) row[i] = a[i] + (b[i] - a[i]) * iz * (float)r;
            else for (int i = 0; i < py.n; i++) row[i] = (1 - t) * a[i] + t * b[i];
            if (py.flat) {
                memcpy(o, row, v->sy * 4);
                o += v->sy;
            } else for (int j = 0; j < v->sy;) {
                c = (j - py.off) / py.size, r = (j - py.off) % py.size;
                float lo = row[c], d = (row[MIN(c + 1, py.n - 1)] - lo) * iy;
                for (; r < py.size && j < v->sy; r++, j++) *o++ = lo + d * (float)r;
            }
        }
    }
}

static void df_volume(const Df *f, const Vol *v, float *o) {
    size_t n = (size_t)v->sx * v->sy * v->sz;
    float *save = T.p;
    if (f->op == D_CONST) {
        for (size_t i = 0; i < n; i++) o[i] = f->a;
        return;
    }
    if (v->sy > 1 && !(f->ax & AY)) {
        Vol w = *v;
        w.sy = 1;
        float *t = tmp(n / v->sy);
        df_volume(f, &w, t);
        for (size_t i = 0; i < n; i += v->sy)
            for (int j = 0; j < v->sy; j++) o[i + j] = t[i / v->sy];
        T.p = save;
        return;
    }
    switch (f->op) {
    case D_ADD ... D_MAX: {
        df_volume(f->k[0], v, o);
        if (f->k[1]->op == D_CONST) {
            for (size_t i = 0; i < n; i++) o[i] = binary(f->op, o[i], f->k[1]->a);
            break;
        }
        float *t = tmp(n);
        df_volume(f->k[1], v, t);
        for (size_t i = 0; i < n; i++) o[i] = binary(f->op, o[i], t[i]);
        break;
    }
    case D_ABS ... D_CLAMP:
        df_volume(f->k[0], v, o);
        for (size_t i = 0; i < n; i++) o[i] = unary(f, o[i]);
        break;
    case D_CACHE: {
        Cache *c = T.c + f->id;
        if (!c->has || memcmp(&c->v, v, sizeof *v)) {
            if (c->cap < n) free(c->b), c->b = xalloc(n * 4), c->cap = n;
            c->has = false;
            df_volume(f->k[0], v, c->b);
            c->v = *v, c->has = true;
        }
        memcpy(o, c->b, n * 4);
        break;
    }
    case D_LERP: {
        float *a = tmp(n), *b = tmp(n);
        df_volume(f->k[0], v, o);
        df_volume(f->k[1], v, a);
        df_volume(f->k[2], v, b);
        for (size_t i = 0; i < n; i++) o[i] = o[i] == 0 ? a[i] : o[i] == 1 ? b[i] : lerpf(o[i], a[i], b[i]);
        break;
    }
    case D_RANGE:
    case D_INTERVAL: {
        float *t = tmp(n), *b[16] = {};
        df_volume(f->k[0], v, t);
        for (size_t i = 0; i < n; i++) {
            int k = f->op == D_INTERVAL ? interval(f, t[i]) : t[i] >= f->a && t[i] < f->b ? 1 : 2;
            if (!b[k]) df_volume(f->k[k], v, b[k] = tmp(n));
            o[i] = b[k][i];
        }
        break;
    }
    case D_NOISE:
        memset(o, 0, n * 4);
        noise_volume(f->ns, o, v, f->xz, f->ys, 1);
        break;
    case D_SHIFTED: {
        float *t = tmp(n);
        df_volume(f->k[0], v, o);
        df_volume(f->k[1], v, t);
        for (int x = 0, i = 0; x < v->sx; x++)
            for (int z = 0; z < v->sz; z++)
                for (int y = 0; y < v->sy; y++, i++)
                    o[i] = noise(f->ns, (v->x + x * v->tx) * f->xz + (double)o[i], (v->y + y * v->ty) * f->ys, (v->z + z * v->tz) * f->xz + (double)t[i]);
        break;
    }
    case D_SHIFTA:
        memset(o, 0, n * 4);
        noise_volume(f->ns, o, v, 0.25, 0, 1);
        for (size_t i = 0; i < n; i++) o[i] *= 4;
        break;
    case D_SHIFTB: {
        float *t = tmp(n);
        memset(t, 0, n * 4);
        noise_volume(f->ns, t, &(Vol){v->sz, v->sx, 1, v->z, v->x, 0, v->tz, v->tx, 1}, 0.25, 0.25, 4);
        for (int x = 0; x < v->sx; x++)
            for (int z = 0; z < v->sz; z++) o[x * v->sz + z] = t[x + z * v->sx];
        break;
    }
    case D_GRAD:
        for (int x = 0, i = 0; x < v->sx; x++)
            for (int z = 0; z < v->sz; z++)
                for (int y = 0; y < v->sy; y++) o[i++] = gradient(f, f->axis == 0 ? v->x + x * v->tx : f->axis == 1 ? v->y + y * v->ty : v->z + z * v->tz);
        break;
    case D_UPSCALE: upscale(f, v, o); break;
    case D_SPLINE: {
        float *b[8];
        for (int i = 0; i < f->n; i++) df_volume(f->k[i], v, b[i] = tmp(n));
        for (size_t i = 0; i < n; i++) o[i] = sp_eval(f->sp, b, i);
        break;
    }
    case D_TOP:
        df_volume(f->k[1], v, o);
        for (int x = 0, i = 0; x < v->sx; x++)
            for (int z = 0; z < v->sz; z++, i++) o[i] = top_surface(f, v->x + x * v->tx, v->z + z * v->tz, o[i]);
        break;
    case D_BLENDED: {
        float *a = tmp(n), *b = tmp(n);
        memset(a, 0, n * 4), memset(b, 0, n * 4), memset(o, 0, n * 4);
        noise_volume(f->ns + 2, o, v, f->xz / (double)f->a, f->ys / (double)f->b, 1);
        noise_volume(f->ns, a, v, f->xz, f->ys, 1);
        noise_volume(f->ns + 1, b, v, f->xz, f->ys, 1);
        for (size_t i = 0; i < n; i++) {
            float t = o[i] + 0.5f;
            t = CLAMP(t, 0.f, 1.f);
            o[i] = t == 0 ? a[i] : t == 1 ? b[i] : lerpf(t, a[i], b[i]);
        }
        break;
    }
    case D_SLICE:
        for (int x = 0, i = 0; x < v->sx; x++)
            for (int z = 0; z < v->sz; z++)
                for (int y = 0; y < v->sy; y++) o[i++] = df_point(f, v->x + x * v->tx, v->y + y * v->ty, v->z + z * v->tz);
        break;
    }
    T.p = save;
}

static u32 hexcol(const char *s, u32 d) { return s && *s == '#' ? strtoul(s + 1, nullptr, 16) & 0xffffff : d; }

static int biome_id(const char *id) {
    id = bare(id);
    for (int i = 0; i < W.nbiome; i++)
        if (!strcmp(W.biome[i].name, id)) return i;
    Arena a = nullptr;
    J *j = jar_json(&a, "data/minecraft/worldgen/biome/%s.json", id), *e = jget(j, "effects"), *at = jget(j, "attributes");
    if (!j || W.nbiome == LEN(W.biome)) die("missing biome %s", id);
    Biome *b = W.biome + W.nbiome;
    snprintf(b->name, sizeof b->name, "%s", id);
    b->wet = jnum(j, "has_precipitation", 1), b->frozen = js(j, "temperature_modifier") && !strcmp(js(j, "temperature_modifier"), "frozen");
    b->temp = jnum(j, "temperature", 0.5), b->rain = jnum(j, "downfall", 0.5);
    b->grass = hexcol(js(e, "grass_color"), ~0u), b->foliage = hexcol(js(e, "foliage_color"), ~0u), b->dry = hexcol(js(e, "dry_foliage_color"), ~0u);
    b->water = hexcol(js(e, "water_color"), 0x3f76e4);
    b->sky = hexcol(js(at, "minecraft:visual/sky_color"), 0x78a7ff), b->fog = hexcol(js(at, "minecraft:visual/fog_color"), 0xc0d8ff);
    const char *m = js(e, "grass_color_modifier");
    b->mod = !m ? 0 : *m == 's' ? 1 : 2;
    afree(&a);
    return W.nbiome++;
}

typedef struct { int a, b; } Span;
static Span sp(float a, float b) { return (Span){(i64)(a * 10000.f), (i64)(b * 10000.f)}; }
static Span sp2(Span a, Span b) { return (Span){a.a, b.b}; }

static struct { Climate **v; int n; } leaves;

static void leaf(Span t, Span h, Span c, Span e, Span w, float d, const char *biome) {
    Climate *l = anew(&W.mem, sizeof *l);
    Span q[7] = {t, h, c, e, sp(d, d), w, {0, 0}};
    *l = (Climate){.biome = biome_id(biome)};
    for (int i = 0; i < 7; i++) l->lo[i] = q[i].a, l->hi[i] = q[i].b;
    leaves.v[leaves.n++] = l;
}

static void both(Span t, Span h, Span c, Span e, Span w, const char *b) { leaf(t, h, c, e, w, 0, b), leaf(t, h, c, e, w, 1, b); }

static const char *const OCEANS[2][5] = {{"deep_frozen_ocean", "deep_cold_ocean", "deep_ocean", "deep_lukewarm_ocean", "warm_ocean"},
                                         {"frozen_ocean", "cold_ocean", "ocean", "lukewarm_ocean", "warm_ocean"}};
static const char *const MIDDLE[2][5][5] = {{{"snowy_plains", "snowy_plains", "snowy_plains", "snowy_taiga", "taiga"},
                                             {"plains", "plains", "forest", "taiga", "old_growth_spruce_taiga"},
                                             {"flower_forest", "plains", "forest", "birch_forest", "dark_forest"},
                                             {"savanna", "savanna", "forest", "jungle", "jungle"},
                                             {"desert", "desert", "desert", "desert", "desert"}},
                                            {{"ice_spikes", nullptr, "snowy_taiga"},
                                             {"dappled_forest", nullptr, nullptr, nullptr, "old_growth_pine_taiga"},
                                             {"sunflower_plains", nullptr, nullptr, "old_growth_birch_forest"},
                                             {nullptr, nullptr, "plains", "sparse_jungle", "bamboo_jungle"}}};
static const char *const PLATEAU[2][5][5] = {{{"snowy_plains", "snowy_plains", "snowy_plains", "snowy_taiga", "snowy_taiga"},
                                              {"meadow", "meadow", "forest", "taiga", "old_growth_spruce_taiga"},
                                              {"meadow", "meadow", "meadow", "meadow", "pale_garden"},
                                              {"savanna_plateau", "savanna_plateau", "forest", "forest", "jungle"},
                                              {"badlands", "badlands", "badlands", "wooded_badlands", "wooded_badlands"}},
                                             {{"ice_spikes"},
                                              {"cherry_grove", nullptr, "meadow", "meadow", "old_growth_pine_taiga"},
                                              {"cherry_grove", "cherry_grove", "forest", "birch_forest"},
                                              {},
                                              {"eroded_badlands", "eroded_badlands"}}};
static const char *const SHATTERED[3][5] = {{"windswept_gravelly_hills", "windswept_gravelly_hills", "windswept_hills", "windswept_forest", "windswept_forest"},
                                            {"windswept_gravelly_hills", "windswept_gravelly_hills", "windswept_hills", "windswept_forest", "windswept_forest"},
                                            {"windswept_hills", "windswept_hills", "windswept_hills", "windswept_forest", "windswept_forest"}};

static const char *middle(int t, int h, bool v) { return v && MIDDLE[1][t][h] ? MIDDLE[1][t][h] : MIDDLE[0][t][h]; }
static const char *plateau(int t, int h, bool v) { return v && PLATEAU[1][t][h] ? PLATEAU[1][t][h] : PLATEAU[0][t][h]; }
static const char *badlands(int h, bool v) { return h < 2 ? v ? "eroded_badlands" : "badlands" : h < 3 ? "badlands" : "wooded_badlands"; }
static const char *hot(int t, int h, bool v) { return t == 4 ? badlands(h, v) : middle(t, h, v); }
static const char *slope(int t, int h, bool v) { return t >= 3 ? plateau(t, h, v) : h <= 1 ? "snowy_slopes" : "grove"; }
static const char *hot_cold(int t, int h, bool v) { return t ? hot(t, h, v) : slope(t, h, v); }
static const char *peak(int t, int h, bool v) { return t <= 2 ? v ? "frozen_peaks" : "jagged_peaks" : t == 3 ? "stony_peaks" : badlands(h, v); }
static const char *shattered(int t, int h, bool v) { return t < 3 ? SHATTERED[t][h] : middle(t, h, v); }
static const char *savanna(int t, int h, bool v, const char *b) { return t > 1 && h < 4 && v ? "windswept_savanna" : b; }
static const char *beach(int t) { return !t ? "snowy_beach" : t == 4 ? "desert" : "beach"; }
static const char *coastal(int t, int h, bool v) { return savanna(t, h, v, v ? middle(t, h, v) : beach(t)); }

static int climate_axis;
static bool climate_abs;

static int climate_cmp(const void *a, const void *b) {
    const Climate *x = *(Climate *const *)a, *y = *(Climate *const *)b;
    for (int i = 0; i < 7; i++) {
        int k = (climate_axis + i) % 7, p = (x->lo[k] + x->hi[k]) / 2, q = (y->lo[k] + y->hi[k]) / 2;
        if (climate_abs) p = abs(p), q = abs(q);
        if (p != q) return p < q ? -1 : 1;
    }
    return x->ord - y->ord;
}

static int climate_sum(const void *a, const void *b) {
    const Climate *x = *(Climate *const *)a, *y = *(Climate *const *)b;
    i64 p = 0, q = 0;
    for (int i = 0; i < 7; i++) p += abs((x->lo[i] + x->hi[i]) / 2), q += abs((y->lo[i] + y->hi[i]) / 2);
    return p != q ? p < q ? -1 : 1 : x->ord - y->ord;
}

static void climate_sort(Climate **v, int n, int (*cmp)(const void *, const void *)) {
    for (int i = 0; i < n; i++) v[i]->ord = i;
    qsort(v, n, sizeof *v, cmp);
}

static Climate *climate_node(Climate **v, int n) {
    Climate *c = anew(&W.mem, sizeof *c);
    *c = (Climate){.n = n};
    for (int k = 0; k < 7; k++) c->lo[k] = INT32_MAX, c->hi[k] = INT32_MIN;
    for (int i = 0; i < n; i++) {
        c->kid[i] = v[i];
        for (int k = 0; k < 7; k++) c->lo[k] = MIN(c->lo[k], v[i]->lo[k]), c->hi[k] = MAX(c->hi[k], v[i]->hi[k]);
    }
    return c;
}

static Climate *climate_build(Climate **v, int n) {
    if (n == 1) return v[0];
    if (n <= 19) {
        climate_sort(v, n, climate_sum);
        return climate_node(v, n);
    }
    int size = pow(19, floor(log(n - 0.01) / log(19))), nb = (n + size - 1) / size, best = -1;
    i64 low = INT64_MAX;
    Climate **keep = xalloc(n * sizeof *keep);
    climate_abs = false;
    for (int ax = 0; ax < 7; ax++) {
        climate_axis = ax;
        climate_sort(v, n, climate_cmp);
        i64 cost = 0;
        for (int b = 0; b < nb; b++)
            for (int k = 0; k < 7; k++) {
                int lo = INT32_MAX, hi = INT32_MIN;
                for (int i = b * size; i < MIN(n, (b + 1) * size); i++) lo = MIN(lo, v[i]->lo[k]), hi = MAX(hi, v[i]->hi[k]);
                cost += hi - lo;
            }
        if (cost < low) low = cost, best = ax, memcpy(keep, v, n * sizeof *v);
    }
    Climate *box[20], **grp = xalloc(nb * sizeof *grp);
    int *at = xalloc(nb * sizeof *at);
    if (nb > LEN(box)) die("climate tree is too wide");
    for (int b = 0; b < nb; b++) {
        int m = MIN(size, n - b * size);
        Climate *c = anew(&W.mem, sizeof *c);
        *c = (Climate){.n = b};
        for (int k = 0; k < 7; k++) {
            c->lo[k] = INT32_MAX, c->hi[k] = INT32_MIN;
            for (int i = 0; i < m; i++) c->lo[k] = MIN(c->lo[k], keep[b * size + i]->lo[k]), c->hi[k] = MAX(c->hi[k], keep[b * size + i]->hi[k]);
        }
        grp[b] = c;
    }
    climate_axis = best, climate_abs = true;
    climate_sort(grp, nb, climate_cmp);
    for (int b = 0; b < nb; b++) at[b] = grp[b]->n;
    for (int b = 0; b < nb; b++) box[b] = climate_build(keep + at[b] * size, MIN(size, n - at[b] * size));
    Climate *r = climate_node(box, nb);
    free(keep), free(grp), free(at);
    return r;
}

static i64 climate_dist(const Climate *c, const int *t) {
    i64 s = 0;
    for (int i = 0; i < 7; i++) {
        i64 a = (i64)t[i] - c->hi[i], b = (i64)c->lo[i] - t[i], d = a + 1 > 0 ? a + 1 : MAX(b, 0);
        s += d * d;
    }
    return s;
}

static const Climate *climate_find(const Climate *c, const int *t, const Climate *best) {
    if (!c->n) return c;
    i64 d = best ? climate_dist(best, t) : INT64_MAX;
    for (int i = 0; i < c->n; i++) {
        if (d <= climate_dist(c->kid[i], t)) continue;
        const Climate *l = climate_find(c->kid[i], t, best);
        i64 e = climate_dist(l, t);
        if (d > e) d = e, best = l;
    }
    return best;
}

static void climate_init(void) {
    const Span F = sp(-1, 1), T_[5] = {sp(-1, -.45f), sp(-.45f, -.15f), sp(-.15f, .2f), sp(.2f, .55f), sp(.55f, 1)},
               H[5] = {sp(-1, -.35f), sp(-.35f, -.1f), sp(-.1f, .1f), sp(.1f, .3f), sp(.3f, 1)},
               E[7] = {sp(-1, -.78f), sp(-.78f, -.375f), sp(-.375f, -.2225f), sp(-.2225f, .05f), sp(.05f, .45f), sp(.45f, .55f), sp(.55f, 1)},
               deep = sp(-1.05f, -.455f), ocean = sp(-.455f, -.19f), coast = sp(-.19f, -.11f), inland = sp(-.11f, .55f), near = sp(-.11f, .03f),
               mid = sp(.03f, .3f), far = sp(.3f, 1), cold = T_[0], warm = sp2(T_[1], T_[4]);
    leaves.v = xalloc(20000 * sizeof *leaves.v), leaves.n = 0;
    both(F, F, sp(-1.2f, -1.05f), F, F, "mushroom_fields");
    for (int t = 0; t < 5; t++) both(T_[t], F, deep, F, F, OCEANS[0][t]), both(T_[t], F, ocean, F, F, OCEANS[1][t]);
    static const struct { float a, b; char k; } slices[] = {
        {-1, -.93333334f, 'm'}, {-.93333334f, -.7666667f, 'h'}, {-.7666667f, -.56666666f, 'p'}, {-.56666666f, -.4f, 'h'}, {-.4f, -.26666668f, 'm'},
        {-.26666668f, -.05f, 'l'}, {-.05f, .05f, 'v'}, {.05f, .26666668f, 'l'}, {.26666668f, .4f, 'm'}, {.4f, .56666666f, 'h'},
        {.56666666f, .7666667f, 'p'}, {.7666667f, .93333334f, 'h'}, {.93333334f, 1, 'm'}};
    for (int s = 0; s < LEN(slices); s++) {
        Span w = sp(slices[s].a, slices[s].b);
        char k = slices[s].k;
        bool v = w.b >= 0;
        if (k == 'v') {
            both(cold, F, coast, sp2(E[0], E[1]), w, v ? "frozen_river" : "stony_shore");
            both(warm, F, coast, sp2(E[0], E[1]), w, v ? "river" : "stony_shore");
            both(cold, F, near, sp2(E[0], E[1]), w, "frozen_river");
            both(warm, F, near, sp2(E[0], E[1]), w, "river");
            both(cold, F, sp2(coast, far), sp2(E[2], E[5]), w, "frozen_river");
            both(warm, F, sp2(coast, far), sp2(E[2], E[5]), w, "river");
            both(cold, F, coast, E[6], w, "frozen_river");
            both(warm, F, coast, E[6], w, "river");
            both(sp2(T_[1], T_[2]), F, sp2(inland, far), E[6], w, "swamp");
            both(sp2(T_[3], T_[4]), F, sp2(inland, far), E[6], w, "mangrove_swamp");
            both(cold, F, sp2(inland, far), E[6], w, "frozen_river");
        }
        if (k == 'm' || k == 'l') {
            both(F, F, coast, sp2(E[0], E[2]), w, "stony_shore");
            both(sp2(T_[1], T_[2]), F, sp2(near, far), E[6], w, "swamp");
            both(sp2(T_[3], T_[4]), F, sp2(near, far), E[6], w, "mangrove_swamp");
        }
        for (int t = 0; t < 5; t++)
            for (int h = 0; h < 5; h++) {
                const char *m = middle(t, h, v), *ho = hot(t, h, v), *hc = hot_cold(t, h, v), *pl = plateau(t, h, v), *sh = shattered(t, h, v), *sl = slope(t, h, v), *pk = peak(t, h, v);
#define A(c, e, b) both(T_[t], H[h], c, e, w, b)
                if (k == 'p') {
                    A(sp2(coast, far), E[0], pk), A(sp2(coast, near), E[1], hc), A(sp2(mid, far), E[1], pk), A(sp2(coast, near), sp2(E[2], E[3]), m);
                    A(sp2(mid, far), E[2], pl), A(mid, E[3], ho), A(far, E[3], pl), A(sp2(coast, far), E[4], m);
                    A(sp2(coast, near), E[5], savanna(t, h, v, sh)), A(sp2(mid, far), E[5], sh), A(sp2(coast, far), E[6], m);
                } else if (k == 'h') {
                    A(coast, sp2(E[0], E[1]), m), A(near, E[0], sl), A(sp2(mid, far), E[0], pk), A(near, E[1], hc), A(sp2(mid, far), E[1], sl);
                    A(sp2(coast, near), sp2(E[2], E[3]), m), A(sp2(mid, far), E[2], pl), A(mid, E[3], ho), A(far, E[3], pl), A(sp2(coast, far), E[4], m);
                    A(sp2(coast, near), E[5], savanna(t, h, v, m)), A(sp2(mid, far), E[5], sh), A(sp2(coast, far), E[6], m);
                } else if (k == 'm') {
                    A(sp2(near, far), E[0], sl), A(sp2(near, mid), E[1], hc), A(far, E[1], t ? pl : sl), A(near, E[2], m), A(mid, E[2], ho), A(far, E[2], pl);
                    A(sp2(coast, near), E[3], m), A(sp2(mid, far), E[3], ho);
                    if (!v) A(coast, E[4], beach(t)), A(sp2(near, far), E[4], m);
                    else A(sp2(coast, far), E[4], m);
                    A(coast, E[5], coastal(t, h, v)), A(near, E[5], savanna(t, h, v, m)), A(sp2(mid, far), E[5], sh), A(coast, E[6], v ? m : beach(t));
                    if (!t) A(sp2(near, far), E[6], m);
                } else if (k == 'l') {
                    A(near, sp2(E[0], E[1]), ho), A(sp2(mid, far), sp2(E[0], E[1]), hc), A(near, sp2(E[2], E[3]), m), A(sp2(mid, far), sp2(E[2], E[3]), ho);
                    A(coast, sp2(E[3], E[4]), beach(t)), A(sp2(near, far), E[4], m), A(coast, E[5], coastal(t, h, v)), A(near, E[5], savanna(t, h, v, m));
                    A(sp2(mid, far), E[5], m), A(coast, E[6], beach(t));
                    if (!t) A(sp2(near, far), E[6], m);
                } else A(sp2(mid, far), sp2(E[0], E[1]), ho);
            }
    }
    leaf(F, F, F, sp2(E[0], E[1]), F, 1.1f, "deep_dark");
    W.tree = climate_build(leaves.v, leaves.n);
    free(leaves.v);
}

enum { R_SEQ, R_COND, R_BLOCK, R_BANDS, R_VEIN, C_BIOME, C_NOISE, C_Y, C_HOLE, C_STEEP, C_GRAD, C_DEPTH, C_WATER, C_PRELIM };

static int anchor(const J *j) {
    if (jget(j, "above_bottom")) return MINY + jnum(j, "above_bottom", 0);
    if (jget(j, "below_top")) return MINY + HEIGHT - 1 - jnum(j, "below_top", 0);
    return jnum(j, "absolute", 0);
}

static Rng named_rng(const char *id) {
    char *s = fmt("minecraft:%s", bare(id));
    Rng r = rhash(W.rand, s);
    free(s);
    return rfork(&r);
}

static Rule *rule(const J *j, bool cond) {
    if (!j) die("surface rule is damaged");
    if (j->t == 's') {
        const char *id = bare(j->s);
        for (int i = 0; i < W.nrule; i++)
            if (!strcmp(W.rules[i].k, id)) return W.rules[i].r;
        Rule *r = rule(jar_json(&W.mem, cond ? "data/minecraft/worldgen/material_condition/%s.json" : "data/minecraft/worldgen/material_rule/%s.json", id), cond);
        W.rules[W.nrule].k = strcpy(anew(&W.mem, strlen(id) + 1), id);
        W.rules[W.nrule].r = r;
        if (++W.nrule == LEN(W.rules)) die("too many surface rules");
        return r;
    }
    const char *t = bare(js(j, "type"));
    if (cond && !strcmp(t, "not")) {
        Rule *r = anew(&W.mem, sizeof *r);
        *r = *rule(jget(j, "invert"), true);
        r->neg ^= true;
        return r;
    }
    Rule *r = anew(&W.mem, sizeof *r);
    *r = (Rule){.slot = -1};
    if (!strcmp(t, "sequence")) {
        Rule **q = &r->kid;
        for (J *k = jget(j, "sequence")->kid; k; k = k->next, q = &(*q)->next) *q = memcpy(anew(&W.mem, sizeof *r), rule(k, false), sizeof *r), (*q)->next = nullptr;
    } else if (!strcmp(t, "condition")) {
        r->op = R_COND;
        r->kid = memcpy(anew(&W.mem, sizeof *r), rule(jget(j, "if_true"), true), sizeof *r);
        r->kid->next = rule(jget(j, "then_run"), false);
    } else if (!strcmp(t, "block")) r->op = R_BLOCK, r->i0 = state_of(jget(j, "result_state"));
    else if (!strcmp(t, "bandlands")) r->op = R_BANDS;
    else if (!strcmp(t, "ore_vein")) {
        r->op = R_VEIN;
        r->i0 = state_of(jget(j, "ore_block")), r->i1 = state_of(jget(j, "raw_ore_block")), r->i2 = state_of(jget(j, "filler_block"));
        r->lo = (float)jnum(j, "raw_ore_chance", 0);
        r->d[0] = df_parse(jget(j, "density")), r->d[1] = df_parse(jget(j, "richness")), r->d[2] = df_parse(jget(j, "filler_gap"));
        r->rng = named_rng("ore");
        r->slot = W.slots++;
    } else if (!strcmp(t, "biome")) {
        J *b = jget(j, "biome_is");
        r->op = C_BIOME;
        for (J *k = b->t == '[' ? b->kid : b; k; k = b->t == '[' ? k->next : nullptr) {
            if (*k->s == '#') die("unsupported biome tag %s", k->s);
            int id = biome_id(k->s);
            r->biomes[id >> 6] |= 1ull << (id & 63);
        }
    } else if (!strcmp(t, "noise_threshold")) {
        r->op = C_NOISE, r->ns = get_noise(js(j, "noise")), r->f1 = jnum(j, "is_3d", 0);
        r->lo = jnum(j, "min_threshold", 0), r->hi = jnum(j, "max_threshold", 0);
        r->slot = W.slots++;
    } else if (!strcmp(t, "y_above")) r->op = C_Y, r->i0 = anchor(jget(j, "anchor")), r->i1 = jnum(j, "surface_depth_multiplier", 0), r->f1 = jnum(j, "add_stone_depth", 0);
    else if (!strcmp(t, "hole")) r->op = C_HOLE;
    else if (!strcmp(t, "steep")) r->op = C_STEEP;
    else if (!strcmp(t, "vertical_gradient"))
        r->op = C_GRAD, r->i0 = anchor(jget(j, "true_at_and_below")), r->i1 = anchor(jget(j, "false_at_and_above")), r->rng = named_rng(js(j, "random_name"));
    else if (!strcmp(t, "stone_depth"))
        r->op = C_DEPTH, r->i0 = jnum(j, "offset", 0), r->f1 = jnum(j, "add_surface_depth", 0), r->i1 = jnum(j, "secondary_depth_range", 0), r->f2 = !strcmp(js(j, "surface_type"), "ceiling");
    else if (!strcmp(t, "water")) r->op = C_WATER, r->i0 = jnum(j, "offset", 0), r->i1 = jnum(j, "surface_depth_multiplier", 0), r->f1 = jnum(j, "add_stone_depth", 0);
    else if (!strcmp(t, "above_preliminary_surface")) r->op = C_PRELIM;
    else die("unsupported surface rule %s", t);
    if (r->slot >= LEN(T.slot)) die("too many surface noises");
    return r;
}

static void bands_init(void) {
    static const char *c[] = {"yellow_terracotta", "brown_terracotta", "red_terracotta"};
    Rng r = rhash(W.rand, "minecraft:clay_bands");
    for (int i = 0; i < 192; i++) W.bands[i] = ST("terracotta");
    for (int i = 0; i < 192; i++)
        if ((i += rint_(&r, 5) + 1) < 192) W.bands[i] = ST("orange_terracotta");
    for (int k = 0; k < 3; k++)
        for (int n = rint_(&r, 10) + 6; n--;) {
            int w = (k == 1 ? 2 : 1) + rint_(&r, 3), s = rint_(&r, 192);
            for (int i = 0; s + i < 192 && i < w; i++) W.bands[s + i] = ST(c[k]);
        }
    int n = rint_(&r, 7) + 9;
    for (int i = 0, y = 0; i < n && y < 192; i++, y += rint_(&r, 16) + 4) {
        W.bands[y] = ST("white_terracotta");
        if (y > 1 && rlong(&r) & 1) W.bands[y - 1] = ST("light_gray_terracotta");
        if (y < 191 && rlong(&r) & 1) W.bands[y + 1] = ST("light_gray_terracotta");
    }
}

static float sines[65536];

static const char *const CLIMATE[] = {"temperature", "vegetation", "continents", "erosion", "depth", "ridges"};

static void world_init(i64 seed) {
    afree(&W.mem);
    int epoch = W.epoch + 1;
    memset(&W, 0, sizeof W);
    W.epoch = epoch;
    W.seed = seed;
    for (int i = 0; i < 65536; i++) sines[i] = i & 32767 ? (float)sin(i / 10430.378350470453) : 0;
    Rng r = rseed(seed);
    W.rand = rfork(&r);
    u8 h[32];
    EVP_Digest(&seed, 8, h, nullptr, EVP_sha256(), nullptr);
    memcpy(&W.zoom, h, 8);
    climate_init();
    J *s = jar_json(&W.mem, "data/minecraft/worldgen/noise_settings/%s.json", "overworld"), *n = jget(s, "noise_router"), *a = jget(s, "aquifers");
    if (!s || !n || !a) die("world settings are missing from the client archive");
    W.spawn = jget(s, "spawn_target");
    for (int i = 0; i < 6; i++) W.climate[i] = df_parse(jget(n, CLIMATE[i]));
    W.density = df_parse(jget(n, "final_density"));
    W.surface = df_parse(jget(n, "chunk_surface_level"));
    static const char *aq[] = {"barrier", "fluid_level_floodedness", "fluid_level_spread", "lava", "exclusion"};
    for (int i = 0; i < 5; i++) W.aq[i] = df_parse(jget(a, aq[i]));
    W.aqsurf = df_parse(jget(a, "surface_level"));
    W.sea = jnum(s, "sea_level", 63);
    W.clay = *get_noise("clay_bands_offset"), W.surf = *get_noise("surface"), W.surf2 = *get_noise("surface_secondary");
    W.pillar = *get_noise("badlands_pillar"), W.roof = *get_noise("badlands_pillar_roof"), W.badsurf = *get_noise("badlands_surface");
    bands_init();
    W.material = rule(jget(s, "material_rule"), false);
}

#define CHUNK_HEAD atomic_int refs; int cx, cz, top; u8 biome[256], quart[6 * 6 * (HEIGHT / 4)]; short height[256]
typedef struct { CHUNK_HEAD; u16 b[]; } Flat;
typedef struct { CHUNK_HEAD; u32 sec[HEIGHT / 16]; u16 d[]; } Chunk;

static Chunk *chunk_pack(Flat *f) {
    static _Thread_local u16 seen[1 << 16];
    int n = (f->top + 15) / 16;
    size_t at = 0;
    Chunk *c = xalloc(sizeof *c + n * 8192ul);
    memcpy(c, f, offsetof(Flat, b));
    atomic_init(&c->refs, 1);
    for (int i = 0; i < n; i++) {
        const u16 *b = f->b + i * 4096;
        u16 *pal = c->d + at;
        int size = MIN(4096, (f->top - i * 16) * 256), k = 0;
        for (int q = 0; q < size && k <= 256; q++)
            if (!seen[b[q]]) {
                if (k < 256) pal[k] = b[q];
                seen[b[q]] = ++k;
            }
        if (size < 4096 && k <= 256 && !seen[S_AIR]) {
            if (k < 256) pal[k] = S_AIR;
            seen[S_AIR] = ++k;
        }
        int bits = k == 1 ? 0 : k <= 16 ? 4 : k <= 256 ? 8 : 15;
        c->sec[i] = at << 4 | bits;
        u8 *o = (u8 *)(pal + (1 << bits));
        for (int q = 0; q < 4096 && bits; q++) {
            int st = q < size ? b[q] : S_AIR;
            if (bits == 4) o[q >> 1] |= (seen[st] - 1) << (q & 1) * 4;
            else if (bits == 8) o[q] = seen[st] - 1;
        }
        for (int q = 0; q < size; q++) seen[b[q]] = 0;
        seen[S_AIR] = 0;
        if (bits == 15) {
            for (int q = 0; q < 4096; q++) pal[q] = q < size ? b[q] : S_AIR;
            at += 4096;
        } else at += (1 << bits) + bits * 256;
    }
    free(f);
    return realloc(c, sizeof *c + at * 2) ?: c;
}

static int chunk_get(const Chunk *c, int i) {
    u32 s = c->sec[i >> 12], bits = s & 15;
    const u16 *pal = c->d + (s >> 4);
    const u8 *o = (const u8 *)(pal + (1 << bits));
    i &= 4095;
    return bits == 4 ? pal[o[i >> 1] >> (i & 1) * 4 & 15] : bits == 8 ? pal[o[i]] : pal[bits ? i : 0];
}

static void chunk_row(const Chunk *c, int i, u16 *out) {
    u32 s = c->sec[i >> 12], bits = s & 15;
    const u16 *pal = c->d + (s >> 4);
    const u8 *o = (const u8 *)(pal + (1 << bits));
    i &= 4095;
    if (bits == 4) for (int x = 0; x < 8; x++) out[x * 2] = pal[o[i / 2 + x] & 15], out[x * 2 + 1] = pal[o[i / 2 + x] >> 4];
    else if (bits == 8) for (int x = 0; x < 16; x++) out[x] = pal[o[i + x]];
    else if (bits) memcpy(out, pal + i, 32);
    else for (int x = 0; x < 16; x++) out[x] = *pal;
}

static Flat *chunk_flat(const Chunk *c, int top) {
    Flat *f = xalloc(sizeof *f + top * 512ul);
    memcpy(f, c, offsetof(Flat, b));
    for (int i = 0; i < top * 256; i += 16)
        if (i < c->top * 256) chunk_row(c, i, f->b + i);
        else for (int x = 0; x < 16; x++) f->b[i + x] = S_AIR;
    return f;
}

static void chunk_drop(Chunk *c) {
    if (c && atomic_fetch_sub(&c->refs, 1) == 1) free(c);
}

static int at(const Chunk *c, int x, int y, int z) { return (unsigned)(y - MINY) < (unsigned)c->top ? chunk_get(c, (y - MINY) << 8 | z << 4 | x) : S_AIR; }

typedef struct { int level; u16 fluid; } Status;

typedef struct Gen {
    int cx, cz, bx, bz;
    u8 quart[6 * 6 * (HEIGHT / 4)];
    double jit[6][6][HEIGHT / 4 + 2][3];
    int gx, gy, gz, nx, ny, nz, skip;
    int aqp[AQ][3];
    bool aqh[AQ], aqs[AQ];
    Status st[AQ];
    Rng aqr;
    float sl[256];
    int x, z, gradx, gradz, depth, min, water, above, below, y, vh;
    double second;
    u64 xz, yy, s2;
    float *vein[4][3];
} Gen;

static u64 lcg(u64 s, i64 a) { return s * (s * 6364136223846793005ull + 1442695040888963407ull) + a; }

static void jitter(const i64 *q, double *o) {
    u64 s = W.zoom;
    for (int k = 0; k < 6; k++) s = lcg(s, q[k % 3]);
    for (int k = 0; k < 3; k++, s = lcg(s, W.zoom)) o[k] = ((((i64)s >> 24) & 1023) / 1024.0 - 0.5) * 0.9;
}

static void biomes_prepare(Gen *g) {
    enum { QY = HEIGHT / 4 };
    float *save = T.p, *b[6];
    Vol v = {6, QY, 6, g->bx - 4, MINY, g->bz - 4, 4, 4, 4};
    for (int i = 0; i < 6; i++) df_volume(W.climate[i], &v, b[i] = tmp(36 * QY));
    for (int i = 0; i < 36 * QY; i++) {
        int t[7] = {(int)(b[0][i] * 10000.f), (int)(b[1][i] * 10000.f), (int)(b[2][i] * 10000.f), (int)(b[3][i] * 10000.f), (int)(b[4][i] * 10000.f), (int)(b[5][i] * 10000.f), 0};
        T.last = climate_find(W.tree, t, T.last);
        g->quart[i] = T.last->biome;
    }
    for (int x = 0; x < 6; x++)
        for (int z = 0; z < 6; z++)
            for (int y = 0; y < QY + 2; y++) {
                i64 q[3] = {(g->bx >> 2) - 1 + x, (MINY >> 2) - 1 + y, (g->bz >> 2) - 1 + z};
                jitter(q, g->jit[x][z][y]);
            }
    T.p = save;
}

static int biome_at(const u8 *quart, const Gen *g, int bx, int bz, int x, int y, int z) {
    y = CLAMP(y, MINY, MINY + HEIGHT - 1);
    int p[3] = {x - 2, y - 2, z - 2}, q[3] = {(p[0] >> 2) - (bx >> 2) + 1, (p[1] >> 2) - (MINY >> 2) + 1, (p[2] >> 2) - (bz >> 2) + 1}, best = 0;
    double low = INFINITY;
    for (int i = 0; i < 8; i++) {
        int o[3] = {i >> 2, i >> 1 & 1, i & 1};
        double own[3];
        const double *j = own;
        if (g) j = g->jit[q[0] + o[0]][q[2] + o[2]][q[1] + o[1]];
        else jitter((i64[]){(p[0] >> 2) + o[0], (p[1] >> 2) + o[1], (p[2] >> 2) + o[2]}, own);
        double s = 0;
        for (int k = 2; k >= 0; k--) {
            double d = (p[k] & 3) / 4.0 - o[k] + j[k];
            s += d * d;
        }
        if (s < low) low = s, best = i;
    }
    int qy = CLAMP(q[1] + (best >> 1 & 1) - 1, 0, HEIGHT / 4 - 1);
    return quart[qy + ((q[2] + (best & 1)) + (q[0] + (best >> 2)) * 6) * (HEIGHT / 4)];
}

static int fldiv(int a, int b) { return (a - ((a % b) + b) % b) / b; }
static Status global_fluid(int y) { return y < MIN(-54, W.sea) ? (Status){-54, S_LAVA} : (Status){W.sea, S_WATER}; }
static int fluid_at(Status s, int y) { return y < s.level ? s.fluid : S_AIR; }
static double similar(int a, int b) { return 1 - (b - a) / 25.0; }
static double mapd(double v, double a, double b, double c, double d) { return c + (v - a) / (b - a) * (d - c); }

static void aquifer_init(Gen *g) {
    float *save = T.p;
    g->gx = (g->bx - 5) >> 4, g->gz = (g->bz - 5) >> 4, g->gy = fldiv(MINY + 1, 12) - 1;
    int ex = ((g->bx + 10) >> 4) + 1, ez = ((g->bz + 10) >> 4) + 1, ey = fldiv(MINY + HEIGHT, 12) + 1;
    g->nx = ex - g->gx + 1, g->nz = ez - g->gz + 1, g->ny = ey - g->gy + 1;
    if (g->nx * g->ny * g->nz > AQ) die("aquifer grid is too large");
    memset(g->aqh, 0, sizeof g->aqh), memset(g->aqs, 0, sizeof g->aqs);
    int x0 = g->gx * 4, x1 = (ex * 16 + 9) >> 2, z0 = g->gz * 4, z1 = (ez * 16 + 9) >> 2, hi = INT32_MIN;
    Vol v = {x1 - x0 + 1, 1, z1 - z0 + 1, x0 * 4, 0, z0 * 4, 4, 1, 4};
    float *b = tmp(v.sx * v.sz);
    df_volume(W.aqsurf, &v, b);
    for (int i = 0; i < v.sx * v.sz; i++) hi = MAX(hi, (int)floorf(b[i]));
    g->skip = (fldiv(hi + 8 + 12, 12) + 1) * 12 + 11 - 1;
    T.p = save;
}

static Status aq_compute(int x, int y, int z) {
    static const signed char off[13][2] = {{0, 0}, {-2, -1}, {-1, -1}, {0, -1}, {1, -1}, {-3, 0}, {-2, 0}, {-1, 0}, {1, 0}, {-2, 1}, {-1, 1}, {0, 1}, {1, 1}};
    Status gl = global_fluid(y);
    int low = INT32_MAX;
    bool flag = false;
    for (int i = 0; i < 13; i++) {
        int px = x + off[i][0] * 16, pz = z + off[i][1] * 16, raw = floorf(df_point(W.aqsurf, px & ~3, 0, pz & ~3)), s = raw + 8;
        if (!i && y - 12 > s) return gl;
        if (y + 12 > s || !i) {
            Status f = global_fluid(s);
            if (fluid_at(f, s) != S_AIR) {
                if (!i) flag = true;
                if (y + 12 > s) return f;
            }
        }
        low = MIN(low, raw);
    }
    int lvl = -1000000;
    double a = -1, b = -1;
    if (!((double)df_point(W.aq[4], x, y, z) > 0)) {
        double d = flag ? 1 + CLAMP((low + 8 - y) / 64.0, 0.0, 1.0) * -1 : 0, n = CLAMP((double)df_point(W.aq[1], x, y, z), -1.0, 1.0);
        a = n - mapd(d, 1, 0, -0.8, 0.4), b = n - mapd(d, 1, 0, -0.3, 0.8);
    }
    if (b > 0) lvl = gl.level;
    else if (a > 0) {
        double n = (double)(df_point(W.aq[2], fldiv(x, 16), fldiv(y, 40), fldiv(z, 16)) * 10.f);
        lvl = MIN(low, fldiv(y, 40) * 40 + 20 + (int)floor(n / 3) * 3);
    }
    u16 fl = gl.fluid;
    if (lvl <= -10 && lvl != -1000000 && gl.fluid != S_LAVA && fabs((double)df_point(W.aq[3], fldiv(x, 64), fldiv(y, 40), fldiv(z, 64))) > 0.3) fl = S_LAVA;
    return (Status){lvl, fl};
}

static Status aq_status(Gen *g, int i) {
    if (!g->aqs[i]) g->st[i] = aq_compute(g->aqp[i][0], g->aqp[i][1], g->aqp[i][2]), g->aqs[i] = true;
    return g->st[i];
}

static double pressure(int x, int y, int z, double *bar, Status a, Status b) {
    int fa = fluid_at(a, y), fb = fluid_at(b, y);
    if ((fa == S_LAVA && fb == S_WATER) || (fa == S_WATER && fb == S_LAVA)) return 2;
    int d = abs(a.level - b.level);
    if (!d) return 0;
    double c = y + 0.5 - 0.5 * (a.level + b.level), e = d / 2.0 - fabs(c), p;
    if (c > 0) p = e > 0 ? e / 1.5 : e / 2.5;
    else p = 3 + e > 0 ? (3 + e) / 3 : (3 + e) / 10;
    if (p < -2 || p > 2) return 2 * p;
    if (isnan(*bar)) *bar = df_point(W.aq[0], x, y, z);
    return 2 * (*bar + p);
}

enum { SOLID = 0xffff };

static int substance(Gen *g, int x, int y, int z, double den) {
    if (den > 0) return SOLID;
    Status gl = global_fluid(y);
    int gf = fluid_at(gl, y);
    if (y > g->skip || gf == S_LAVA) return gf;
    int bx = (x - 5) >> 4, by = fldiv(y + 1, 12), bz = (z - 5) >> 4, d[3] = {INT32_MAX, INT32_MAX, INT32_MAX}, id[3] = {};
    for (int i = 0; i < 2; i++)
        for (int j = -1; j < 2; j++)
            for (int k = 0; k < 2; k++) {
                int cx = bx + i, cy = by + j, cz = bz + k, n = ((cy - g->gy) * g->nz + cz - g->gz) * g->nx + cx - g->gx;
                int *p = g->aqp[n];
                if (!g->aqh[n]) {
                    Rng r = rat(g->aqr, cx, cy, cz);
                    p[0] = cx * 16 + rint_(&r, 10), p[1] = cy * 12 + rint_(&r, 9), p[2] = cz * 16 + rint_(&r, 10);
                    g->aqh[n] = true;
                }
                int q = (p[0] - x) * (p[0] - x) + (p[1] - y) * (p[1] - y) + (p[2] - z) * (p[2] - z), s = 0;
                while (s < 3 && d[s] < q) s++;
                for (int m = 2; m > s; m--) d[m] = d[m - 1], id[m] = id[m - 1];
                if (s < 3) d[s] = q, id[s] = n;
            }
    Status a = aq_status(g, id[0]);
    double s1 = similar(d[0], d[1]), bar = NAN;
    int fl = fluid_at(a, y);
    if (s1 <= 0 || (fl == S_WATER && fluid_at(global_fluid(y - 1), y - 1) == S_LAVA)) return fl;
    Status b = aq_status(g, id[1]);
    if (den + s1 * pressure(x, y, z, &bar, a, b) > 0) return SOLID;
    Status c = aq_status(g, id[2]);
    double s2 = similar(d[0], d[2]), s3 = similar(d[1], d[2]);
    if (s2 > 0 && den + s1 * s2 * pressure(x, y, z, &bar, a, c) > 0) return SOLID;
    if (s3 > 0 && den + s1 * s3 * pressure(x, y, z, &bar, b, c) > 0) return SOLID;
    return fl;
}

static float vein(Gen *g, const Rule *r, int k, float **buf) {
    if (!*buf) {
        Vol v = {16, g->vh, 16, g->bx, MINY, g->bz, 1, 1, 1};
        *buf = tmp(256 * g->vh);
        df_volume(r->d[k], &v, *buf);
    }
    return (*buf)[g->y - MINY + ((g->z & 15) + (g->x & 15) * 16) * g->vh];
}

static bool holds(Gen *g, const Rule *r) {
    bool v = false;
    switch (r->op) {
    case C_BIOME: {
        int b = biome_at(g->quart, g, g->bx, g->bz, g->x, g->y, g->z);
        v = r->biomes[b >> 6] >> (b & 63) & 1;
        break;
    }
    case C_NOISE: {
        u64 st = r->f1 ? g->yy : g->xz;
        if (T.slot[r->slot].stamp != st) T.slot[r->slot].stamp = st, T.slot[r->slot].v = noise(r->ns, g->x, r->f1 ? g->y : 0, g->z);
        double n = T.slot[r->slot].v;
        v = n >= r->lo && n <= r->hi;
        break;
    }
    case C_Y: v = g->y + (r->f1 ? g->above : 0) >= r->i0 + g->depth * r->i1; break;
    case C_HOLE: v = g->depth <= 0; break;
    case C_STEEP: v = g->gradx <= -4 || g->gradz >= 4; break;
    case C_GRAD:
        if (g->y <= r->i0) v = true;
        else if (g->y < r->i1) {
            Rng q = rat(r->rng, g->x, g->y, g->z);
            v = (double)rfloat(&q) < mapd(g->y, r->i0, r->i1, 1, 0);
        }
        break;
    case C_DEPTH: {
        int s = 0;
        if (r->i1) {
            if (g->s2 != g->xz) g->s2 = g->xz, g->second = noise(&W.surf2, g->x, 0, g->z);
            s = mapd(g->second, -1, 1, 0, r->i1);
        }
        v = (r->f2 ? g->below : g->above) <= 1 + r->i0 + (r->f1 ? g->depth : 0) + s;
        break;
    }
    case C_WATER: v = g->water == INT32_MIN || g->y + (r->f1 ? g->above : 0) >= g->water + r->i0 + g->depth * r->i1; break;
    case C_PRELIM: v = g->y >= g->min; break;
    }
    return v != r->neg;
}

static int apply(Gen *g, const Rule *r) {
    switch (r->op) {
    case R_SEQ:
        for (const Rule *k = r->kid; k; k = k->next) {
            int s = apply(g, k);
            if (s >= 0) return s;
        }
        return -1;
    case R_COND: return holds(g, r->kid) ? apply(g, r->kid->next) : -1;
    case R_BLOCK: return r->i0;
    case R_BANDS: return W.bands[(g->y + (int)floorf(noise(&W.clay, g->x, 0, g->z) * 4 + 0.5f) + 192) % 192];
    case R_VEIN: {
        float **b = g->vein[r->slot & 3], d = vein(g, r, 0, b);
        if (d <= 0) return -1;
        Rng q = rat(r->rng, g->x, g->y, g->z);
        if (rfloat(&q) > d) return -1;
        if (rfloat(&q) < vein(g, r, 1, b + 1) && df_point(r->d[2], g->x, g->y, g->z) < 0) return rfloat(&q) < (float)r->lo ? r->i1 : r->i0;
        return r->i2;
    }
    }
    return -1;
}

static void badlands_pillar(u16 *col, int *top, int x, int z) {
    double h = MIN(fabs((double)noise(&W.badsurf, x, 0, z) * 8.25), (double)(noise(&W.pillar, x * 0.2, 0, z * 0.2) * 15.f));
    if (h <= 0) return;
    double r = fabs((double)noise(&W.roof, x * 0.75, 0, z * 0.75) * 1.5), t = 64 + MIN(h * h * 2.5, ceil(r * 50) + 24);
    int hi = MIN((int)floor(t), MINY + HEIGHT - 1) - MINY;
    if (*top + 1 > hi) return;
    for (int y = hi; y >= 0 && col[y] != SOLID; y--)
        if (col[y] == S_WATER) return;
    for (int y = hi; y >= 0 && col[y] == S_AIR; y--) col[y] = SOLID;
    *top = hi;
}

static float msin(double x) { return x < 0 ? -sines[(i64)(-x * 10430.378350470453 + 0.5) & 65535] : sines[(i64)(x * 10430.378350470453 + 0.5) & 65535]; }
static float mcos(double x) { return sines[(i64)(fabs(x) * 10430.378350470453 + 16384 + 0.5) & 65535]; }

static float jfloat(u64 *s) { return jnext(s, 24) * 0x1p-24f; }
static float jrange(u64 *s, float lo, float hi) { return jfloat(s) * (hi - lo) + lo; }

static float jtrapezoid(u64 *s, float max, float flat) {
    float side = (max - flat) / 2, a = jfloat(s) * (max - side);
    return a + jfloat(s) * side;
}

typedef struct { int bx, bz; double floor; const float *width; u64 *mask; } Carve;

static void ellipsoid(const Carve *c, double x, double y, double z, double h, double v) {
    if (fabs(x - c->bx - 8) > 16 + h * 2 || fabs(z - c->bz - 8) > 16 + h * 2) return;
    int x0 = MAX((int)floor(x - h) - c->bx - 1, 0), x1 = MIN((int)floor(x + h) - c->bx, 15), z0 = MAX((int)floor(z - h) - c->bz - 1, 0), z1 = MIN((int)floor(z + h) - c->bz, 15);
    int lo = MAX((int)floor(y - v) - 1, MINY + 1), hi = MIN((int)floor(y + v) + 1, MINY + HEIGHT - 8);
    for (int i = x0; i <= x1; i++)
        for (int k = z0; k <= z1; k++) {
            double dx = (c->bx + i + 0.5 - x) / h, dz = (c->bz + k + 0.5 - z) / h, r = dx * dx + dz * dz;
            if (r >= 1) continue;
            for (int j = hi; j > lo; j--) {
                double dy = (j - 0.5 - y) / v;
                if (c->width ? r * c->width[j - MINY - 1] + dy * dy / 6 < 1 : dy > c->floor && r + dy * dy < 1) c->mask[(i * 16 + k) * 6 + ((j - MINY) >> 6)] |= 1ull << ((j - MINY) & 63);
            }
        }
}

static bool in_reach(const Carve *c, double x, double z, int left, float r) {
    double dx = x - c->bx - 8, dz = z - c->bz - 8, far = r + 2.f + 16.f;
    return dx * dx + dz * dz - (double)left * left <= far * far;
}

static void tunnel(const Carve *c, i64 seed, double x, double y, double z, double h, double v, float r, float yaw, float pitch, int i, int end) {
    u64 q = jseed(seed);
    int fork = jint(&q, end / 2) + end / 4;
    bool steep = !jint(&q, 6);
    float dyaw = 0, dpitch = 0;
    for (; i < end; i++) {
        double size = 1.5 + (double)(msin((float)M_PI * (float)i / (float)end) * r);
        float flat = mcos(pitch), a, b;
        x += mcos(yaw) * flat, y += msin(pitch), z += msin(yaw) * flat;
        pitch = pitch * (steep ? 0.92f : 0.7f) + dpitch * 0.1f, yaw += dyaw * 0.1f;
        dpitch *= 0.9f, dyaw *= 0.75f;
        a = jfloat(&q), b = jfloat(&q), dpitch += (a - b) * jfloat(&q) * 2;
        a = jfloat(&q), b = jfloat(&q), dyaw += (a - b) * jfloat(&q) * 4;
        if (i == fork && r > 1) {
            for (int k = -1; k < 2; k += 2) {
                i64 sub = jlong(&q);
                tunnel(c, sub, x, y, z, h, v, jfloat(&q) * 0.5f + 0.5f, yaw + k * (float)M_PI_2, pitch / 3, i, end);
            }
            return;
        }
        if (!jint(&q, 4)) continue;
        if (!in_reach(c, x, z, end - i, r)) return;
        ellipsoid(c, x, y, z, size * h, size * v);
    }
}

static void caves(Carve *c, u64 *q, int bx, int bz, int max) {
    int n = jint(q, 15);
    n = jint(q, jint(q, n + 1) + 1);
    while (n--) {
        double x = bx + jint(q, 16), y = jint(q, max + 57) - 56, z = bz + jint(q, 16), h = jrange(q, 0.7f, 1.4f), v = jrange(q, 0.8f, 1.3f);
        int tunnels = 1;
        c->floor = jrange(q, -1, -0.4f);
        if (!jint(q, 4)) {
            double flat = jrange(q, 0.1f, 0.9f), size = 1.5 + (double)(msin((float)M_PI_2) * (1 + jfloat(q) * 6));
            ellipsoid(c, x + 1, y, z, size, size * flat);
            tunnels += jint(q, 4);
        }
        while (tunnels--) {
            float yaw = jfloat(q) * (float)(2 * M_PI), pitch = (jfloat(q) - 0.5f) / 4, r = jtrapezoid(q, 3, 1);
            if (!jint(q, 10)) {
                float a = jfloat(q);
                r *= a * jfloat(q) * 3 + 1;
            }
            int end = 112 - jint(q, 28);
            tunnel(c, jlong(q), x, y, z, h, v, r, yaw, pitch, 0, end);
        }
    }
}

static void canyon(Carve *c, u64 *q, int bx, int bz) {
    double x = bx + jint(q, 16), y = jint(q, 58) + 10, z = bz + jint(q, 16);
    float yaw = jfloat(q) * (float)(2 * M_PI), pitch = jrange(q, -0.125f, 0.125f), r = jtrapezoid(q, 6, 2), dyaw = 0, dpitch = 0, width[HEIGHT], w = 1;
    int end = 112.f * jrange(q, 0.75f, 1);
    u64 s = jseed(jlong(q));
    for (int i = 0; i < HEIGHT; i++) {
        if (!i || !jint(&s, 3)) w = jfloat(&s), w = 1 + w * jfloat(&s);
        width[i] = w * w;
    }
    c->width = width;
    for (int i = 0; i < end; i++) {
        double h = 1.5 + (double)(msin((float)i * (float)M_PI / (float)end) * r), v = h * 3;
        h *= jrange(&s, 0.75f, 1), v *= jrange(&s, 0.75f, 1);
        float flat = mcos(pitch), a, b;
        x += mcos(yaw) * flat, y += msin(pitch), z += msin(yaw) * flat;
        pitch = pitch * 0.7f + dpitch * 0.05f, yaw += dyaw * 0.05f;
        dpitch *= 0.8f, dyaw *= 0.5f;
        a = jfloat(&s), b = jfloat(&s), dpitch += (a - b) * jfloat(&s) * 2;
        a = jfloat(&s), b = jfloat(&s), dyaw += (a - b) * jfloat(&s) * 4;
        if (!jint(&s, 4)) continue;
        if (!in_reach(c, x, z, end - i, r)) break;
        ellipsoid(c, x, y, z, h, v);
    }
    c->width = nullptr;
}

static void carve(int cx, int cz, u64 *mask) {
    static const float chance[] = {0.15f, 0.07f, 0.01f};
    Carve c = {cx * 16, cz * 16, 0, nullptr, mask};
    memset(mask, 0, 256 * 6 * sizeof *mask);
    for (int i = 0; i < 3; i++) {
        i64 seed = (u64)W.seed + i;
        u64 q = jseed(seed), a = jlong(&q), b = jlong(&q);
        for (int x = cx - 8; x <= cx + 8; x++)
            for (int z = cz - 8; z <= cz + 8; z++) {
                q = jseed((u64)(i64)x * a ^ (u64)(i64)z * b ^ (u64)seed);
                if (jfloat(&q) > chance[i]) continue;
                if (i < 2) caves(&c, &q, x * 16, z * 16, i ? 47 : 180);
                else canyon(&c, &q, x * 16, z * 16);
            }
    }
}

static void thread_ready(void) {
    if (!T.mem) {
        T.mem = mmap(nullptr, ARENA_FLOATS * 4ul, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (T.mem == MAP_FAILED) die("out of memory");
        T.p = T.mem;
        gen = xalloc(sizeof *gen);
    }
    if (T.epoch != W.epoch) {
        for (int i = 0; i < T.ncache; i++) free(T.c[i].b);
        free(T.c);
        T.c = xalloc(W.caches * sizeof *T.c), T.ncache = W.caches, T.epoch = W.epoch, T.last = nullptr;
    }
}

static Chunk *generate(int cx, int cz) {
    static _Thread_local u64 stamp;
    thread_ready();
    Gen *g = gen;
    float *save = T.p, *den = tmp(CELLS);
    g->cx = cx, g->cz = cz, g->bx = cx * 16, g->bz = cz * 16;
    g->aqr = named_rng("aquifer");
    memset(g->vein, 0, sizeof g->vein);
    biomes_prepare(g);
    aquifer_init(g);
    Vol v = {16, HEIGHT, 16, g->bx, MINY, g->bz, 1, 1, 1};
    df_volume(W.density, &v, den);
    df_volume(W.surface, &(Vol){16, 1, 16, g->bx, 0, g->bz, 1, 1, 1}, g->sl);
    u16 *raw = (u16 *)tmp(CELLS / 2);
    u64 *mask = (u64 *)tmp(256 * 6 * 2);
    carve(cx, cz, mask);
    int top[256], hi = 0;
    for (int x = 0; x < 16; x++)
        for (int z = 0; z < 16; z++) {
            int i = x * 16 + z, t = -1;
            u16 *col = raw + i * HEIGHT;
            for (int y = HEIGHT - 1; y >= 0; y--) {
                col[y] = substance(g, g->bx + x, MINY + y, g->bz + z, den[i * HEIGHT + y]);
                if (t < 0 && col[y] != S_AIR) t = y;
            }
            top[i] = t, hi = MAX(hi, t);
        }
    g->vh = hi + 1;
    int cap = MIN(HEIGHT, MAX(hi, 192) + 1);
    Flat *c = xalloc(sizeof *c + cap * 512ul);
    c->cx = cx, c->cz = cz;
    memcpy(c->quart, g->quart, sizeof c->quart);
    for (int i = 0; i < cap * 256; i++) c->b[i] = S_AIR;
#define TOP(a, b) top[MIN(MAX(a, 0), 15) * 16 + MIN(MAX(b, 0), 15)]
    for (int x = 0; x < 16; x++)
        for (int z = 0; z < 16; z++) {
            int i = x * 16 + z, t = top[i];
            u16 *col = raw + i * HEIGHT;
            g->x = g->bx + x, g->z = g->bz + z;
            g->xz = ++stamp, g->yy = ++stamp;
            int bio = biome_at(g->quart, g, g->bx, g->bz, g->x, MINY + t + 1, g->z);
            c->biome[z << 4 | x] = bio;
            g->gradx = TOP(x + 1, z) - TOP(x - 1, z), g->gradz = TOP(x, z + 1) - TOP(x, z - 1);
            if (!strcmp(W.biome[bio].name, "eroded_badlands")) badlands_pillar(col, &t, g->x, g->z);
            Rng r = rat(W.rand, g->x, 0, g->z);
            g->depth = (double)noise(&W.surf, g->x, 0, g->z) * 2.75 + 3 + rdouble(&r) * 0.25;
            g->min = (int)floorf(g->sl[i]) + g->depth - 8;
            c->height[z << 4 | x] = t;
            c->top = MAX(c->top, t + 1);
            int above = 0, water = INT32_MIN, ceil_ = INT32_MAX;
            bool open = false;
            for (int y = t; y >= 0; y--) {
                u16 *o = c->b + (y << 8 | z << 4 | x);
                bool cut = mask[i * 6 + (y >> 6)] >> (y & 63) & 1;
                if (col[y] == S_AIR) {
                    above = 0, water = INT32_MIN, open &= cut;
                    continue;
                }
                if (col[y] != SOLID) {
                    if (water == INT32_MIN) water = MINY + y + 1;
                    *o = col[y], open &= cut;
                    continue;
                }
                if (ceil_ >= y) {
                    ceil_ = y;
                    while (ceil_ > 0 && col[ceil_ - 1] == SOLID) ceil_--;
                    if (!ceil_) ceil_ = -(1 << 15);
                }
                g->yy = ++stamp;
                g->above = ++above, g->below = y - ceil_ + 1, g->water = water, g->y = MINY + y;
                int s = apply(g, W.material);
                if (cut && s != S_BEDROCK) {
                    int f = substance(g, g->x, g->y, g->z, 0);
                    if (f != SOLID) {
                        open |= above == 1, *o = f;
                        continue;
                    }
                }
                if (open && s == S_DIRT) g->yy = ++stamp, g->above = 1, s = apply(g, W.material);
                open = false;
                if (s >= 0) *o = s;
            }
            while (t > 0 && c->b[t << 8 | z << 4 | x] == S_AIR) t--;
            c->height[z << 4 | x] = t;
        }
    T.p = save;
    return chunk_pack(c);
}

enum { TEX = 32, MIPS = 6, SUN = 2, CLOUD = SUN + 9, BLOCKTEX = CLOUD + 64, MAXTEX = 2048 };
enum { DOWN, UP, NORTH, SOUTH, WEST, EAST };
enum { PH_MOTION = 64, PH_FLUID = 128, PH_SOLID = 256, PH_SOURCE = 512, PH_WATER = 1024 };

static const signed char FACING[6][3] = {{0, -1, 0}, {0, 1, 0}, {0, 0, -1}, {0, 0, 1}, {-1, 0, 0}, {1, 0, 0}};
static const float SHADE[6] = {.5f, 1, .8f, .8f, .6f, .6f};

typedef struct { u16 x, y, z, light; u32 tex, color; } Vtx;

typedef struct {
    float p[4][3], uv[4][2];
    u16 layer;
    u8 dir, cull, shade, light;
    bool tint, ao, trans;
} Quad;

typedef struct {
    int n, nbox;
    float box[16][6];
    struct { int total, n; struct { int weight, n; Quad *q; } *v; } part[];
} State;

typedef struct {
    int layer, frames, time, n, last;
    bool lerp;
    int *seq;
    u8 *px;
} Anim;

static struct {
    char name[56];
    bool trans;
} tex[MAXTEX];
static u8 (*texels)[TEX * TEX * 4];
static u16 tex_hash[MAXTEX * 2];
static int ntex, fluid_tex[2][3];
static atomic_int nanim;
static Anim anims[128];

static struct {
    _Atomic(State *) *s;
    pthread_mutex_t lock;
    Arena mem;
    u8 *op, *emit, *cover, *fluid, *full, *solid;
    u16 *phys;
} model = {.lock = PTHREAD_MUTEX_INITIALIZER};

static int tex_find(const char *id) {
    id = bare(id);
    if (!strncmp(id, "block/", 6)) id += 6;
    for (u32 h = hash(id, strlen(id)) % LEN(tex_hash); tex_hash[h]; h = (h + 1) % LEN(tex_hash))
        if (!strcmp(tex[tex_hash[h]].name, id)) return tex_hash[h];
    return 0;
}

static u8 *png(const char *name, int *w, int *h) {
    size_t n;
    char *d = data_get(name, &n);
    png_image p = {.version = PNG_IMAGE_VERSION};
    if (!d || !png_image_begin_read_from_memory(&p, d, n)) return free(d), nullptr;
    p.format = PNG_FORMAT_RGBA;
    u8 *px = xalloc(PNG_IMAGE_SIZE(p));
    *w = p.width, *h = p.height;
    if (!png_image_finish_read(&p, nullptr, px, 0, nullptr)) die("damaged texture %s", name);
    free(d);
    return px;
}

static void frame_scale(u8 *o, const u8 *px, int w, int f) {
    for (int y = 0; y < TEX; y++)
        for (int x = 0; x < TEX; x++) memcpy(o + (y * TEX + x) * 4, px + ((y * w / TEX + f * w) * w + x * w / TEX) * 4, 4);
}

static void tex_load(int i, void *u) {
    (void)u;
    i += BLOCKTEX;
    int w, h;
    char *path = fmt("assets/minecraft/textures/block/%s.png", tex[i].name);
    u8 *px = png(path, &w, &h);
    if (!px) die("missing texture %s", tex[i].name);
    frame_scale(texels[i], px, w, 0);
    for (int k = 3; k < w * w * 4; k += 4) tex[i].trans |= px[k] && px[k] != 255;
    Arena a = nullptr;
    J *m = jar_json(&a, "%s.mcmeta", path), *an = m ? jget(m, "animation") : nullptr;
    if (an) {
        Anim *q = anims + atomic_fetch_add(&nanim, 1);
        J *fr = jget(an, "frames");
        *q = (Anim){.layer = i, .frames = h / w, .time = jnum(an, "frametime", 1), .last = -1, .lerp = jnum(an, "interpolate", 0)};
        for (J *k = fr ? fr->kid : nullptr; k; k = k->next) q->n++;
        q->seq = xalloc((q->n ? q->n : q->frames) * 4);
        int at = 0;
        for (J *k = fr ? fr->kid : nullptr; k; k = k->next) q->seq[at++] = k->t == 'n' ? k->n : jnum(k, "index", 0);
        for (; !fr && at < q->frames; at++) q->seq[at] = at;
        if (!q->n) q->n = q->frames;
        q->px = xalloc(q->frames * TEX * TEX * 4ul);
        for (int k = 0; k < q->frames; k++) frame_scale(q->px + k * TEX * TEX * 4, px, w, k);
    }
    afree(&a);
    free(path), free(px);
}

static void textures_init(void) {
    static const char dir[] = "assets/minecraft/textures/block/";
    int w, h;
    ntex = BLOCKTEX;
    for (int i = 0; i < jar.count; i++) {
        const char *n = (const char *)jar.e[i].name;
        int l = jar.e[i].nlen, d = sizeof dir - 1;
        if (l < d + 5 || memcmp(n, dir, d) || memcmp(n + l - 4, ".png", 4)) continue;
        if (ntex == MAXTEX || l - d - 4 >= (int)sizeof tex->name) die("too many textures");
        memcpy(tex[ntex].name, n + d, l - d - 4);
        u32 q = hash(tex[ntex].name, l - d - 4) % LEN(tex_hash);
        while (tex_hash[q]) q = (q + 1) % LEN(tex_hash);
        tex_hash[q] = ntex++;
    }
    texels = xalloc(ntex * sizeof *texels);
    for (int i = 0; i < TEX * TEX; i++) memcpy(texels[0] + i * 4, (i / TEX / 16 ^ i % TEX / 16) & 1 ? "\0\0\0\xff" : "\xf8\0\xf8\xff", 4);
    memset(texels[1], 255, sizeof *texels);
    u8 *f;
    static const char *sky[] = {"sun", "moon/full_moon", "moon/waning_gibbous", "moon/third_quarter", "moon/waning_crescent", "moon/new_moon", "moon/waxing_crescent", "moon/first_quarter", "moon/waxing_gibbous"};
    for (int i = 0; i < LEN(sky); i++, free(f)) {
        char *p = fmt("assets/minecraft/textures/environment/celestial/%s.png", sky[i]);
        if (!(f = png(p, &w, &h))) die("missing %s", p);
        frame_scale(texels[SUN + i], f, w, 0);
        free(p);
    }
    if (!(f = png("assets/minecraft/textures/environment/clouds.png", &w, &h)) || w != 256 || h != 256) die("missing clouds");
    for (int i = 0; i < 65536; i++) memcpy(texels[CLOUD + i / 8192 * 8 + i % 256 / 32] + (i / 256 % 32 * 32 + i % 32) * 4, f + i * 4, 4);
    free(f);
    parallel(ntex - BLOCKTEX, tex_load, nullptr);
    static const char *fl[] = {"water_still", "water_flow", "water_overlay", "lava_still", "lava_flow", "lava_flow"};
    for (int i = 0; i < 6; i++) fluid_tex[i / 3][i % 3] = tex_find(fl[i]);
}

static void mip(const u8 *s, u8 *d, int n) {
    for (int y = 0; y < n; y++)
        for (int x = 0; x < n; x++) {
            int c[4] = {}, a = 0;
            for (int i = 0; i < 4; i++) {
                const u8 *p = s + ((y * 2 + i / 2) * n * 2 + x * 2 + i % 2) * 4;
                for (int k = 0; k < 3; k++) c[k] += p[k] * p[3];
                a += p[3];
            }
            for (int k = 0; k < 3; k++) *d++ = a ? c[k] / a : 0;
            *d++ = a / 4;
        }
}

static void rot(float *p, int ax, float deg, float sc) {
    int a = (ax + 1) % 3, b = (ax + 2) % 3;
    float c = cosf(deg * (float)M_PI / 180), s = sinf(deg * (float)M_PI / 180), u = p[a], v = p[b];
    p[a] = (u * c - v * s) * sc, p[b] = (u * s + v * c) * sc;
}

static void face_uv(int d, const float *p, float *uv) {
    uv[0] = 16 * (d == NORTH ? 1 - p[0] : d == WEST ? p[2] : d == EAST ? 1 - p[2] : p[0]);
    uv[1] = 16 * (d == DOWN ? 1 - p[2] : d == UP ? p[2] : 1 - p[1]);
}

static int dir_of(const char *s) {
    static const char k[] = "dunswe";
    return s ? strchr(k, *s) - k : 6;
}

static Quad *model_bake(Arena *mem, Arena *keep, const J *v, int *n, State *s) {
    static const u8 corner[6][4] = {{4, 0, 1, 5}, {2, 6, 7, 3}, {3, 1, 0, 2}, {6, 4, 5, 7}, {2, 0, 4, 6}, {7, 5, 1, 3}};
    J *chain[16], *el = nullptr;
    int nc = 0, ao = -1, rx = jnum(v, "x", 0), ry = jnum(v, "y", 0), rz = jnum(v, "z", 0);
    bool lock = jnum(v, "uvlock", 0);
    for (const char *id = js(v, "model"); id && nc < 16; id = js(chain[nc - 1], "parent")) {
        if (!(chain[nc] = jar_json(mem, "assets/minecraft/models/%s.json", id))) break;
        if (!el) el = jget(chain[nc], "elements");
        if (ao < 0) ao = jnum(chain[nc], "ambientocclusion", -1);
        nc++;
    }
    *n = 0;
    for (J *e = el ? el->kid : nullptr; e; e = e->next)
        for (J *f = jget(e, "faces")->kid; f; f = f->next) ++*n;
    Quad *out = anew(keep, *n * sizeof *out + 1), *q = out;
    for (J *e = el ? el->kid : nullptr; e; e = e->next) {
        float b[2][3];
        J *a0 = jget(e, "from")->kid, *a1 = jget(e, "to")->kid, *r = jget(e, "rotation");
        for (int i = 0; i < 3; i++, a0 = a0->next, a1 = a1->next) b[0][i] = a0->n / 16, b[1][i] = a1->n / 16;
        if (s && !r && s->nbox < LEN(s->box)) {
            float *x = s->box[s->nbox++];
            for (int i = 0; i < 2; i++) {
                float p[3] = {b[i][0] - .5f, b[i][1] - .5f, b[i][2] - .5f};
                rot(p, 2, -rz, 1), rot(p, 0, -rx, 1), rot(p, 1, -ry, 1);
                for (int k = 0; k < 3; k++) {
                    float t = roundf((p[k] + .5f) * 4096) / 4096;
                    x[k] = i ? MIN(x[k], t) : t, x[k + 3] = i ? MAX(x[k + 3], t) : t;
                }
            }
        }
        for (J *f = jget(e, "faces")->kid; f; f = f->next, q++) {
            int d = dir_of(f->k), turn = jnum(f, "rotation", 0) / 90;
            J *uv = jget(f, "uv"), *t = jget(f, "texture");
            float w[4];
            for (int g = 0; t && t->t == 's' && *t->s == '#' && g < 16; g++) {
                const char *k = t->s + 1;
                t = nullptr;
                for (int i = 0; i < nc && !t; i++) {
                    J *m = jget(chain[i], "textures");
                    if (m) t = jget(m, k);
                }
            }
            *q = (Quad){.cull = dir_of(js(f, "cullface")), .light = jnum(e, "light_emission", 0), .tint = jget(f, "tintindex"), .ao = ao};
            if (t) q->layer = tex_find(t->t == 's' ? t->s : js(t, "sprite")), q->trans = tex[q->layer].trans || (t->t == '{' && jnum(t, "force_translucent", 0));
            if (uv) {
                J *u = uv->kid;
                for (int i = 0; i < 4; i++, u = u->next) w[i] = u->n;
            } else {
                float lo[2], hi[2];
                face_uv(d, b[0], lo), face_uv(d, b[1], hi);
                w[0] = MIN(lo[0], hi[0]), w[2] = MAX(lo[0], hi[0]), w[1] = MIN(lo[1], hi[1]), w[3] = MAX(lo[1], hi[1]);
            }
            for (int i = 0; i < 4; i++) {
                int c = corner[d][i], w4 = (i + turn) & 3;
                float *p = q->p[i];
                p[0] = b[c & 1][0], p[1] = b[c >> 1 & 1][1], p[2] = b[c >> 2][2];
                q->uv[i][0] = w[w4 >= 2 ? 2 : 0], q->uv[i][1] = w[w4 == 1 || w4 == 2 ? 3 : 1];
                if (r) {
                    J *o = jget(r, "origin")->kid;
                    float at[3] = {o->n / 16, o->next->n / 16, o->next->next->n / 16};
                    for (int k = 0; k < 3; k++) p[k] -= at[k];
                    if (js(r, "axis")) {
                        float g = jnum(r, "angle", 0);
                        rot(p, *js(r, "axis") - 'x', g, jnum(r, "rescale", 0) ? 1 / cosf(g * (float)M_PI / 180) : 1);
                    } else rot(p, 0, jnum(r, "x", 0), 1), rot(p, 1, jnum(r, "y", 0), 1), rot(p, 2, jnum(r, "z", 0), 1);
                    for (int k = 0; k < 3; k++) p[k] += at[k];
                }
                for (int k = 0; k < 3; k++) p[k] -= .5f;
                if (rz) rot(p, 2, -rz, 1);
                if (rx) rot(p, 0, -rx, 1);
                if (ry) rot(p, 1, -ry, 1);
                for (int k = 0; k < 3; k++) p[k] = roundf((p[k] + .5f) * 65536) / 65536;
            }
            if (q->cull < 6 && (rx | ry | rz)) {
                float c[3] = {FACING[q->cull][0], FACING[q->cull][1], FACING[q->cull][2]};
                rot(c, 2, -rz, 1), rot(c, 0, -rx, 1), rot(c, 1, -ry, 1);
                for (int k = 0; k < 6; k++)
                    if (c[0] * FACING[k][0] + c[1] * FACING[k][1] + c[2] * FACING[k][2] > .9f) q->cull = k;
            }
            float u[3], g[3], m[3], best = 0;
            for (int k = 0; k < 3; k++) u[k] = q->p[1][k] - q->p[0][k], g[k] = q->p[2][k] - q->p[1][k];
            for (int k = 0; k < 3; k++) m[k] = u[(k + 1) % 3] * g[(k + 2) % 3] - u[(k + 2) % 3] * g[(k + 1) % 3];
            for (int k = 0; k < 6; k++) {
                float s = m[0] * FACING[k][0] + m[1] * FACING[k][1] + m[2] * FACING[k][2];
                if (s > best + 1e-6f) best = s, q->dir = k;
            }
            q->shade = q->dir;
            if (js(e, "shade_direction_override")) q->shade = dir_of(js(e, "shade_direction_override"));
            if (lock && (rx | ry))
                for (int i = 0; i < 4; i++) face_uv(q->dir, q->p[i], q->uv[i]);
        }
    }
    return out;
}

static bool match_value(const Blk *b, int st, const char *k, const char *v) {
    int p = prop_index(b, k, strlen(k));
    size_t n, l;
    if (p < 0) return false;
    const char *s = state_str(b, st, p, &n);
    bool neg = *v == '!';
    for (v += neg; *v; v += l + (v[l] == '|')) {
        l = strcspn(v, "|");
        if (l == n && !memcmp(v, s, n)) return !neg;
    }
    return neg;
}

static bool match_when(const Blk *b, int st, const J *w) {
    for (J *k = w->kid; k; k = k->next) {
        if (k->t == '[') {
            bool any = false, all = true;
            for (J *c = k->kid; c; c = c->next) {
                bool m = match_when(b, st, c);
                any |= m, all &= m;
            }
            if (!(strcmp(k->k, "OR") ? all : any)) return false;
        } else if (!match_value(b, st, k->k, k->t == 's' ? k->s : k->n ? "true" : "false")) return false;
    }
    return true;
}

static bool match_variant(const Blk *b, int st, char *key) {
    while (*key) {
        size_t e = strcspn(key, "="), l = strcspn(key, ","), n;
        int p = prop_index(b, key, e);
        if (p < 0) return false;
        const char *s = state_str(b, st, p, &n);
        if (n != l - e - 1 || memcmp(s, key + e + 1, n)) return false;
        key += l + (key[l] == ',');
    }
    return true;
}

static State *state_bake(int st) {
    pthread_mutex_lock(&model.lock);
    State *s = atomic_load(model.s + st);
    if (s) return pthread_mutex_unlock(&model.lock), s;
    const Blk *b = blk + state_blk[st];
    Arena a = nullptr;
    J *j = jar_json(&a, "assets/minecraft/blockstates/%s.json", b->name), *use[64], *vs = j ? jget(j, "variants") : nullptr, *mp = j ? jget(j, "multipart") : nullptr;
    int n = 0;
    for (J *v = vs ? vs->kid : nullptr; v && !n; v = v->next)
        if (match_variant(b, st, v->k)) use[n++] = v;
    for (J *m = mp ? mp->kid : nullptr; m && n < 64; m = m->next)
        if (!jget(m, "when") || match_when(b, st, jget(m, "when"))) use[n++] = jget(m, "apply");
    s = anew(&model.mem, sizeof *s + n * sizeof *s->part);
    s->n = n, s->nbox = 0;
    int cover = 0;
    for (int i = 0; i < n; i++) {
        J *v = use[i]->t == '[' ? use[i]->kid : use[i];
        int c = 0;
        for (J *k = v; k; k = use[i]->t == '[' ? k->next : nullptr) c++;
        s->part[i].v = anew(&model.mem, c * sizeof *s->part->v);
        s->part[i].n = c, s->part[i].total = 0;
        for (int k = 0; k < c; k++, v = v->next) {
            s->part[i].total += s->part[i].v[k].weight = jnum(v, "weight", 1);
            s->part[i].v[k].q = model_bake(&a, &model.mem, v, &s->part[i].v[k].n, k ? nullptr : s);
        }
        for (int k = 0; k < s->part[i].v->n; k++) {
            const Quad *q = s->part[i].v->q + k;
            int ax = q->dir == WEST || q->dir == EAST ? 0 : q->dir < 2 ? 1 : 2, u = (ax + 1) % 3, w = (ax + 2) % 3;
            float at = q->dir & 1, lo[2] = {1, 1}, hi[2] = {};
            bool flat = true;
            for (int c2 = 0; c2 < 4; c2++) {
                flat &= q->p[c2][ax] == at;
                lo[0] = MIN(lo[0], q->p[c2][u]), hi[0] = MAX(hi[0], q->p[c2][u]), lo[1] = MIN(lo[1], q->p[c2][w]), hi[1] = MAX(hi[1], q->p[c2][w]);
            }
            if (flat && lo[0] <= 0 && lo[1] <= 0 && hi[0] >= 1 && hi[1] >= 1) cover |= 1 << q->dir;
        }
    }
    for (int i = 0; i < s->nbox; i++)
        if (strstr(b->name, "fence") || strstr(b->name, "wall")) s->box[i][4] = MAX(s->box[i][4], 1.5f);
    bool glass = strstr(b->name, "glass"), wet = b->flags & F_WATER || state_is(st, "waterlogged", "true") || strstr(b->name, "kelp") || strstr(b->name, "seagrass");
    model.fluid[st] = wet ? 1 : b->flags & F_LAVA ? 2 : 0;
    model.solid[st] = cover == 63 && !(b->flags & F_NOOCC);
    model.full[st] = cover == 63 && !(b->flags & F_NOCOL) && !glass;
    model.cover[st] = b->flags & F_NOOCC ? 0 : cover;
    model.op[st] = model.solid[st] ? 15 : model.fluid[st] || b->flags & F_LEAF || (cover == 63 && !glass) ? 1 : 0;
    model.emit[st] = emission(st);
    float lo[3] = {1, 1, 1}, hi[3] = {};
    for (int i = 0; i < s->nbox; i++)
        for (int k = 0; k < 3; k++) lo[k] = MIN(lo[k], s->box[i][k]), hi[k] = MAX(hi[k], s->box[i][k + 3]);
    bool hard = s->nbox && !(b->flags & (F_NOCOL | F_AIR)) && (hi[1] - lo[1] >= 1 || hi[0] - lo[0] + hi[1] - lo[1] + hi[2] - lo[2] >= 2.1875f) && strcmp(b->name, "snow") && strcmp(b->name, "big_dripleaf");
    bool level0 = model.fluid[st] && (prop_index(b, "level", 5) < 0 || state_is(st, "level", "0"));
    model.phys[st] = (b->flags & F_NOCOL ? 0 : cover) | (hard && strcmp(b->name, "bamboo_sapling") ? PH_MOTION : 0) | (model.fluid[st] ? PH_FLUID : 0) | (hard ? PH_SOLID : 0) | (level0 ? PH_SOURCE : 0) |
                     (model.fluid[st] == 1 ? PH_WATER : 0);
    afree(&a);
    atomic_store(model.s + st, s);
    pthread_mutex_unlock(&model.lock);
    return s;
}

static State *state_get(int st) {
    State *s = atomic_load_explicit(model.s + st, memory_order_acquire);
    return s ? s : state_bake(st);
}

static void models_init(void) {
    model.s = xalloc(nstates * sizeof *model.s);
    u8 **t[] = {&model.op, &model.emit, &model.cover, &model.fluid, &model.full, &model.solid};
    for (int i = 0; i < LEN(t); i++) *t[i] = xalloc(nstates);
    model.phys = xalloc(nstates * sizeof *model.phys);
}

typedef struct { int x, y, z; } P3;

typedef struct N {
    u8 op;
    int i[10];
    float f[4];
    double d[3];
    const u64 *set, *set2;
    struct N *k[8], *kid, *next;
    Noise ns[2];
} N;

typedef struct { u32 at; u16 st; } Edit;

typedef struct {
    atomic_int refs;
    int from[10];
    Edit e[];
} Decor;

enum { DW = 48, DL = DW * DW, SETMAX = 1 << 13 };
enum { H_WORLD_WG, H_FLOOR_WG, H_WORLD, H_FLOOR, H_MOTION, H_NOLEAF };

typedef struct {
    int n;
    P3 p[SETMAX];
    u16 h[SETMAX * 2];
} PSet;

typedef struct {
    Rng r;
    double spare;
    bool has;
    int cx, cz, ox, oz;
    const Chunk *nb[9];
    short h[6][DL];
    u16 b[DL * HEIGHT];
    u64 dirty[DL * HEIGHT / 64];
    PSet logs, leaves, roots, extra;
    P3 list[3][SETMAX], ends[256];
    int nlist[3], nend, endr[256];
    bool endw[256];
} Dec;

static _Thread_local Dec *dc;

#define KEEP(X) X(snow) X(ice) X(vine) X(podzol) X(bamboo) X(cocoa) X(bee_nest) X(creaking_heart) X(pale_hanging_moss) X(pale_moss_carpet) X(shelf_mushroom) X(cave_air) \
    X(mossy_cobblestone) X(cobblestone) X(chest) X(spawner) X(big_dripleaf) X(big_dripleaf_stem) X(frosted_ice) X(magma_block)
#define X(n) static u16 n##_;
KEEP(X)
#undef X

static struct {
    N *feat[320], *placed[320];
    char *fname[320], *pname[320];
    int nfeat, nplaced, nstep[12], missing;
    struct { N *p; u64 in[2]; } step[12][320];
    Perlin temp, info, frozen[3];
} F;

static struct { char k[64]; u64 b[22]; } tags[192];
static int ntags;

static bool has(const u64 *set, int st) { return set[state_blk[st] >> 6] >> (state_blk[st] & 63) & 1; }
static bool is(int a, int b) { return state_blk[a] == state_blk[b]; }
static bool air(int st) { return blk[state_blk[st]].flags & F_AIR; }

static const u64 *tag(const char *id) {
    id = bare(id);
    for (int i = 0; i < ntags; i++)
        if (!strcmp(tags[i].k, id)) return tags[i].b;
    if (ntags == LEN(tags)) die("too many block tags");
    int at = ntags++;
    snprintf(tags[at].k, sizeof tags[at].k, "%s", id);
    Arena a = nullptr;
    J *j = jar_json(&a, "data/minecraft/tags/block/%s.json", id);
    if (!j) die("missing block tag %s", id);
    for (J *v = jget(j, "values")->kid; v; v = v->next) {
        const char *s = v->t == 's' ? v->s : js(v, "id");
        const Blk *b = *s == '#' ? nullptr : block(s);
        if (*s == '#') {
            const u64 *o = tag(s + 1);
            for (int i = 0; i < 22; i++) tags[at].b[i] |= o[i];
        } else if (b) tags[at].b[(b - blk) >> 6] |= 1ull << ((b - blk) & 63);
    }
    afree(&a);
    return tags[at].b;
}

static const u64 *set_of(const J *j) {
    if (!j) return nullptr;
    if (j->t == 's' && *j->s == '#') return tag(j->s + 1);
    u64 *o = anew(&W.mem, 22 * 8);
    memset(o, 0, 22 * 8);
    for (const J *v = j->t == '[' ? j->kid : j; v; v = j->t == '[' ? v->next : nullptr) {
        const Blk *b = block(v->s);
        if (!b) die("unknown block %s", v->s);
        o[(b - blk) >> 6] |= 1ull << ((b - blk) & 63);
    }
    return o;
}

static int put_prop(int st, const char *k, int v) {
    const Blk *b = blk + state_blk[st];
    int p = prop_index(b, k, strlen(k)), m = 1;
    if (p < 0 || v < 0 || v >= b->nval[p]) return st;
    for (int q = b->nprop - 1; q > p; q--) m *= b->nval[q];
    return st + (v - state_val(b, st, p)) * m;
}

static int with(int st, const char *k, const char *v) {
    const Blk *b = blk + state_blk[st];
    int p = prop_index(b, k, strlen(k));
    return p < 0 ? st : put_prop(st, k, val_index(b, p, v, strlen(v)));
}

static const char *const SIDE[6] = {"down", "up", "north", "south", "west", "east"};
static const u8 FLAT[4] = {NORTH, EAST, SOUTH, WEST};

static int turn(int d) { return d == NORTH ? EAST : d == EAST ? SOUTH : d == SOUTH ? WEST : NORTH; }
static int axis_of(int st, int d) { return with(st, "axis", d < 2 ? "y" : d < 4 ? "z" : "x"); }
static P3 go(P3 p, int d, int n) { return (P3){p.x + FACING[d][0] * n, p.y + FACING[d][1] * n, p.z + FACING[d][2] * n}; }
static P3 off(P3 p, int x, int y, int z) { return (P3){p.x + x, p.y + y, p.z + z}; }

static int dnext(int bits) { return (int)(u32)(rlong(&dc->r) >> (64 - bits)); }

static int dint(int n) {
    if (!(n & (n - 1))) return (i64)n * dnext(31) >> 31;
    for (;;) {
        int v = dnext(31), r = v % n;
        if ((i64)v - r + n - 1 <= INT32_MAX) return r;
    }
}

static i64 dlong(void) {
    u64 hi = (u64)(i64)dnext(32) << 32;
    return hi + (u64)(i64)dnext(32);
}

static float dfloat(void) { return dnext(24) * 0x1p-24f; }
static bool dbool(void) { return dnext(1); }
static int drange(int a, int b) { return dint(b - a + 1) + a; }

static double ddouble(void) {
    i64 hi = (i64)dnext(26) << 27;
    return (hi + dnext(27)) * 0x1p-53;
}

static double dnormal(void) {
    if (dc->has) return dc->has = false, dc->spare;
    double a, b, s;
    do a = 2 * ddouble() - 1, b = 2 * ddouble() - 1, s = a * a + b * b;
    while (s >= 1 || s == 0);
    s = sqrt(-2 * log(s) / s);
    dc->spare = b * s, dc->has = true;
    return a * s;
}

static void shuffle(P3 *p, int n) {
    for (int i = n; i > 1; i--) {
        int k = dint(i);
        P3 t = p[i - 1];
        p[i - 1] = p[k], p[k] = t;
    }
}

static int dirs_shuffled(int *o, int mask) {
    int n = 0;
    for (int i = 0; i < 6; i++)
        if (mask >> i & 1) o[n++] = i;
    for (int i = n; i > 1; i--) {
        int k = dint(i), t = o[i - 1];
        o[i - 1] = o[k], o[k] = t;
    }
    return n;
}

static float simplex(const Perlin *p, double x, double y) {
    const double f = 0.5 * (sqrt(3) - 1), g = (3 - sqrt(3)) / 6;
    int i = floor(x + (x + y) * f), j = floor(y + (x + y) * f);
    double t = (i + j) * g, X = x - (i - t), Y = y - (j - t), s = 0;
    int a = X > Y;
    double c[3][2] = {{X, Y}, {X - a + g, Y - !a + g}, {X - 1 + 2 * g, Y - 1 + 2 * g}};
    int h[3] = {P((i & 255) + P(j)), P((i & 255) + a + P((j & 255) + !a)), P((i & 255) + 1 + P((j & 255) + 1))};
    for (int k = 0; k < 3; k++) {
        double r = 0.5 - c[k][0] * c[k][0] - c[k][1] * c[k][1];
        if (r >= 0) r *= r, s += r * r * (GRAD[h[k] % 12][0] * c[k][0] + GRAD[h[k] % 12][1] * c[k][1]);
    }
    return 70.0 * s;
}

static bool inside(P3 p) { return (unsigned)(p.x - dc->ox) < DW && (unsigned)(p.z - dc->oz) < DW && (unsigned)(p.y - MINY) < HEIGHT; }
static int cell(P3 p) { return (p.y - MINY) * DL + (p.z - dc->oz) * DW + p.x - dc->ox; }
static int get(P3 p) { return inside(p) ? dc->b[cell(p)] : S_AIR; }
static int phys(int st) { return state_get(st), model.phys[st]; }
static int top_at(int t, int x, int z) { return dc->h[t][CLAMP(z - dc->oz, 0, DW - 1) * DW + CLAMP(x - dc->ox, 0, DW - 1)]; }

static bool counts(int t, int st) {
    int p = phys(st);
    if (t == H_WORLD || t == H_WORLD_WG) return !air(st);
    if (t == H_FLOOR || t == H_FLOOR_WG) return p & PH_MOTION;
    return p & (PH_MOTION | PH_FLUID) && !(t == H_NOLEAF && blk[state_blk[st]].flags & F_LEAF);
}

static void set(P3 p, int st) {
    if (!inside(p)) return;
    int c = cell(p), i = c % DL;
    if (dc->b[c] == st) return;
    dc->b[c] = st, dc->dirty[c >> 6] |= 1ull << (c & 63);
    for (int t = H_WORLD; t <= H_NOLEAF; t++) {
        short *h = dc->h[t] + i;
        if (p.y < *h - 1) continue;
        if (counts(t, st)) *h = p.y + 1;
        else if (p.y == *h - 1)
            while (*h > MINY && !counts(t, dc->b[(*h - 1 - MINY) * DL + i])) --*h;
    }
}

static bool empty(P3 p) { return air(get(p)); }
static bool sturdy(int st, int d) { return phys(st) >> d & 1 && !(blk[state_blk[st]].flags & F_LEAF); }
static bool attach(int st, int d) { return phys(st) >> d & 1; }
static bool solid(int st) { return phys(st) & PH_SOLID; }
static bool source(int st) { return phys(st) & PH_SOURCE; }
static bool watery(int st) { return phys(st) & PH_WATER; }

static bool centre(int st, int d) {
    if (sturdy(st, d)) return true;
    const State *s = state_get(st);
    if (blk[state_blk[st]].flags & (F_NOCOL | F_LEAF)) return false;
    for (int i = 0; i < s->nbox; i++) {
        const float *b = s->box[i];
        if ((d == UP ? b[4] >= 1 : b[1] <= 0) && b[0] <= .4375f && b[2] <= .4375f && b[3] >= .5625f && b[5] >= .5625f) return true;
    }
    return false;
}

static int biome_near(P3 p) {
    int k = (CLAMP((p.z >> 4) - dc->cz, -1, 1) + 1) * 3 + CLAMP((p.x >> 4) - dc->cx, -1, 1) + 1;
    const Chunk *c = dc->nb[k];
    p.x = CLAMP(p.x, c->cx * 16, c->cx * 16 + 15), p.z = CLAMP(p.z, c->cz * 16, c->cz * 16 + 15);
    return biome_at(c->quart, nullptr, c->cx * 16, c->cz * 16, p.x, p.y, p.z);
}

static float temperature(int bio, P3 p) {
    const Biome *b = W.biome + bio;
    float t = b->temp;
    if (b->frozen) {
        float s = 0;
        for (int i = 0; i < 3; i++) s += simplex(F.frozen + i, p.x * 0.05 * F.frozen[i].freq, p.z * 0.05 * F.frozen[i].freq) * F.frozen[i].amp;
        if ((double)(s * 7.0f) + (double)simplex(&F.info, p.x * 0.2, p.z * 0.2) < 0.3 && simplex(&F.info, p.x * 0.09, p.z * 0.09) < 0.8) t = .2f;
    }
    int y = W.sea + 17;
    if (p.y <= y) return t;
    return t - (simplex(&F.temp, (float)p.x / 8.0f, (float)p.z / 8.0f) * 8.0f + (float)p.y - (float)y) * 0.05f / 40.0f;
}

static bool freezes(P3 p, P3 at) { return temperature(biome_near(p), at) < 0.15f && (unsigned)(at.y - MINY) < HEIGHT && is(get(at), S_WATER) && source(get(at)); }

enum { G_ANY, G_PLANT, G_DRY, G_DOUBLE, G_CANE, G_CACTUS, G_MUSHROOM, G_LILY, G_SEAGRASS, G_TALLSEA, G_KELP, G_LITTER, G_CARPET, G_BAMBOO, G_VINE, G_AZALEA, G_PROPAGULE,
       G_ROOTS, G_MOSS, G_SPORE, G_DRIP, G_STEM, G_SMALLDRIP, G_PICKLE, G_CFLOWER, G_SNOW, G_FACES, G_CAVEVINE };
static u8 grows[LEN(blk)];

static void grows_init(void) {
    static const struct { u8 g; const char *n; } G[] = {
        {G_PLANT, "oak_sapling spruce_sapling birch_sapling jungle_sapling acacia_sapling cherry_sapling dark_oak_sapling pale_oak_sapling poplar_sapling short_grass fern bush firefly_bush "
                  "dandelion golden_dandelion torchflower poppy blue_orchid allium azure_bluet red_tulip orange_tulip white_tulip pink_tulip oxeye_daisy cornflower lily_of_the_valley open_eyeblossom "
                  "closed_eyeblossom pink_petals wildflowers sweet_berry_bush"},
        {G_DRY, "dead_bush short_dry_grass tall_dry_grass"}, {G_DOUBLE, "tall_grass large_fern sunflower lilac rose_bush peony pitcher_plant"}, {G_CANE, "sugar_cane"}, {G_CACTUS, "cactus"},
        {G_MUSHROOM, "brown_mushroom red_mushroom"}, {G_LILY, "lily_pad"}, {G_SEAGRASS, "seagrass"}, {G_TALLSEA, "tall_seagrass"}, {G_KELP, "kelp kelp_plant"}, {G_LITTER, "leaf_litter"},
        {G_CARPET, "moss_carpet pale_moss_carpet"}, {G_BAMBOO, "bamboo bamboo_sapling"}, {G_VINE, "vine"}, {G_AZALEA, "azalea flowering_azalea"}, {G_PROPAGULE, "mangrove_propagule"},
        {G_ROOTS, "hanging_roots"}, {G_MOSS, "pale_hanging_moss"}, {G_SPORE, "spore_blossom"}, {G_DRIP, "big_dripleaf"}, {G_STEM, "big_dripleaf_stem"}, {G_SMALLDRIP, "small_dripleaf"},
        {G_PICKLE, "sea_pickle"}, {G_CFLOWER, "cactus_flower"}, {G_SNOW, "snow"}, {G_FACES, "glow_lichen sculk_vein"}, {G_CAVEVINE, "cave_vines cave_vines_plant"}};
    for (int i = 0; i < LEN(G); i++)
        for (const char *s = G[i].n; *s; s += strspn(s, " ")) {
            char n[48];
            int l = strcspn(s, " ");
            snprintf(n, sizeof n, "%.*s", l, s), s += l;
            const Blk *b = block(n);
            if (b) grows[b - blk] = G[i].g;
        }
}

static bool survives(int st, P3 p) {
    P3 under = off(p, 0, -1, 0);
    int g = grows[state_blk[st]], b = get(under), a = get(off(p, 0, 1, 0));
    switch (g) {
    case G_PLANT: return has(tag("supports_vegetation"), b);
    case G_DRY: return has(tag("supports_dry_vegetation"), b);
    case G_DOUBLE: return state_is(st, "half", "upper") ? is(b, st) && state_is(b, "half", "lower") : has(tag("supports_vegetation"), b);
    case G_CANE:
        if (is(b, st)) return true;
        for (int i = 0; has(tag("supports_sugar_cane"), b) && i < 4; i++) {
            int s = get(go(under, FLAT[i], 1));
            if (watery(s) || is(s, frosted_ice_)) return true;
        }
        return false;
    case G_CACTUS:
        for (int i = 0; i < 4; i++) {
            int s = get(go(p, FLAT[i], 1));
            if (solid(s) || is(s, S_LAVA)) return false;
        }
        return (is(b, st) || has(tag("supports_cactus"), b)) && !is(a, S_WATER) && !is(a, S_LAVA);
    case G_MUSHROOM: return centre(b, UP);
    case G_LILY: return ((source(b) && watery(b)) || has(tag("supports_lily_pad"), b)) && !(phys(get(p)) & PH_FLUID);
    case G_SEAGRASS: return sturdy(b, UP) && !has(tag("cannot_support_seagrass"), b);
    case G_TALLSEA: return state_is(st, "half", "upper") ? is(b, st) : sturdy(b, UP) && !has(tag("cannot_support_seagrass"), b) && source(get(p)) && watery(get(p));
    case G_KELP: return !has(tag("cannot_support_kelp"), b) && (grows[state_blk[b]] == G_KELP || sturdy(b, UP));
    case G_LITTER: return sturdy(b, UP);
    case G_CARPET: return !air(b);
    case G_BAMBOO: return has(tag("supports_bamboo"), b);
    case G_VINE:
        for (int d = UP; d <= EAST; d++)
            if (state_is(st, SIDE[d], "true") && attach(get(go(p, d, 1)), d ^ 1)) return true;
        return false;
    case G_AZALEA: return has(tag("supports_azalea"), b);
    case G_PROPAGULE: return state_is(st, "hanging", "true") ? has(tag("supports_hanging_mangrove_propagule"), a) : has(tag("supports_mangrove_propagule"), b);
    case G_ROOTS: return sturdy(a, DOWN);
    case G_MOSS: return attach(a, DOWN) || is(a, st);
    case G_SPORE: return centre(a, DOWN) && !watery(get(p));
    case G_DRIP: return is(b, st) || is(b, big_dripleaf_stem_) || has(tag("supports_big_dripleaf"), b);
    case G_STEM: return (is(b, st) || has(tag("supports_big_dripleaf"), b)) && (is(a, st) || is(a, big_dripleaf_));
    case G_SMALLDRIP:
        if (state_is(st, "half", "upper")) return is(b, st) && state_is(b, "half", "lower");
        return has(tag("supports_small_dripleaf"), b) || (source(get(p)) && watery(get(p)) && has(tag("supports_vegetation"), b));
    case G_PICKLE: return phys(b) >> UP & 1;
    case G_CFLOWER: return has(tag("support_override_cactus_flower"), b) || centre(b, UP);
    case G_SNOW:
        if (has(tag("cannot_support_snow_layer"), b)) return false;
        return has(tag("support_override_snow_layer"), b) || attach(b, UP);
    case G_CAVEVINE: return grows[state_blk[a]] == G_CAVEVINE || sturdy(a, DOWN);
    case G_FACES: {
        bool any = false;
        for (int d = 0; d < 6; d++)
            if (state_is(st, SIDE[d], "true")) {
                if (!attach(get(go(p, d, 1)), d ^ 1)) return false;
                any = true;
            }
        return any;
    }
    }
    return true;
}

static N *nnew(int op) {
    N *n = anew(&W.mem, sizeof *n);
    *n = (N){.op = op};
    return n;
}

static const char *kind(const J *j, const char *k) {
    const char *t = js(j, k);
    return t ? bare(t) : "";
}

enum { I_CONST, I_UNIFORM, I_TRI, I_TRAP, I_BIAS, I_CLAMP, I_NORMAL, I_LIST, I_HBIAS, I_HVERY };

static int bound(const J *j) { return !j ? 0 : j->t == 'n' ? (int)j->n : anchor(j); }

static N *ints(const J *j) {
    if (!j || j->t == 'n') {
        N *n = nnew(I_CONST);
        n->i[0] = j ? j->n : 0;
        return n;
    }
    const char *t = kind(j, "type");
    N *n = nnew(I_UNIFORM);
    if (!*t || !strcmp(t, "constant")) return n->op = I_CONST, n->i[0] = bound(*t ? jget(j, "value") : j), n;
    const J *lo = jget(j, "min_inclusive"), *hi = jget(j, "max_inclusive");
    bool high = lo && lo->t == '{';
    n->i[0] = bound(lo ? lo : jget(j, "min")), n->i[1] = bound(hi ? hi : jget(j, "max")), n->i[2] = jnum(j, high ? "inner" : "plateau", high ? 1 : 0);
    if (!strcmp(t, "trapezoid")) n->op = high || n->i[0] != -n->i[1] || (n->i[2] = jnum(j, "plateau", 0)) ? I_TRAP : I_TRI, n->i[2] = jnum(j, "plateau", 0);
    else if (!strcmp(t, "biased_to_bottom")) n->op = high ? I_HBIAS : I_BIAS;
    else if (!strcmp(t, "very_biased_to_bottom")) n->op = I_HVERY;
    else if (!strcmp(t, "clamped")) n->op = I_CLAMP, n->k[0] = ints(jget(j, "source"));
    else if (!strcmp(t, "clamped_normal")) n->op = I_NORMAL, n->f[0] = jnum(j, "mean", 0), n->f[1] = jnum(j, "deviation", 0);
    else if (!strcmp(t, "weighted_list")) {
        n->op = I_LIST, n->i[0] = 0;
        N **q = &n->kid;
        for (J *e = jget(j, "distribution")->kid; e; e = e->next, q = &(*q)->next) *q = ints(jget(e, "data")), n->i[0] += (*q)->i[5] = jnum(e, "weight", 1);
    } else if (strcmp(t, "uniform")) die("unknown number provider %s", t);
    return n;
}

static int nextin(int a, int b) { return a >= b ? a : dint(b - a + 1) + a; }

static int val(const N *n) {
    int a = n->i[0], b = n->i[1], c = n->i[2];
    switch (n->op) {
    case I_UNIFORM: return a > b ? a : drange(a, b);
    case I_TRI: return a = dint(b + 1), a - dint(b + 1);
    case I_TRAP: {
        if (a > b) return a;
        if (c >= b - a) return drange(a, b);
        int s = (b - a - c) / 2, v = a + drange(0, b - a - s);
        return v + drange(0, s);
    }
    case I_BIAS: return a + dint(dint(b - a + 1) + 1);
    case I_CLAMP: return CLAMP(val(n->k[0]), a, b);
    case I_NORMAL: return CLAMP(n->f[0] + (float)dnormal() * n->f[1], (float)a, (float)b);
    case I_LIST: {
        const N *e = n->kid;
        for (int r = dint(a); (r -= e->i[5]) >= 0;) e = e->next;
        return val(e);
    }
    case I_HBIAS:
        if (b - a - c + 1 <= 0) return a;
        return dint(dint(b - a - c + 1) + c) + a;
    case I_HVERY:
        if (b - a - c + 1 <= 0) return a;
        b = nextin(a + c, b), b = nextin(a, b - 1);
        return nextin(a, b - 1 + c);
    }
    return a;
}

enum { B_TRUE, B_SET, B_FLUID, B_STURDY, B_SOLID, B_REPL, B_SURVIVE, B_ALL, B_ANY, B_NOT, B_VOLUME, B_BELOW, B_HEIGHT, B_BOUNDS };

static int heightmap(const J *j) {
    static const char *n[] = {"WORLD_SURFACE_WG", "OCEAN_FLOOR_WG", "WORLD_SURFACE", "OCEAN_FLOOR", "MOTION_BLOCKING", "MOTION_BLOCKING_NO_LEAVES"};
    const char *s = js(j, "heightmap");
    for (int i = 0; s && i < 6; i++)
        if (!strcmp(n[i], s)) return i;
    die("unknown heightmap %s", s ? s : "");
}

static void triple(const J *j, int *o) {
    if (j) o[0] = j->kid->n, o[1] = j->kid->next->n, o[2] = j->kid->next->next->n;
}

static int dir_named(const char *s) {
    for (int i = 0; s && i < 6; i++)
        if (!strcmp(SIDE[i], s)) return i;
    return UP;
}

static N *pred(const J *j) {
    if (!j) return nnew(B_TRUE);
    const char *t = kind(j, js(j, "type") ? "type" : "predicate_type");
    N *n = nnew(B_TRUE);
    triple(jget(j, "offset"), n->i);
    if (!strcmp(t, "matching_blocks")) n->op = B_SET, n->set = set_of(jget(j, "blocks"));
    else if (!strcmp(t, "block_match")) n->op = B_SET, n->set = set_of(jget(j, "block"));
    else if (!strcmp(t, "matching_block_tag") || !strcmp(t, "tag_match")) n->op = B_SET, n->set = tag(js(j, "tag"));
    else if (!strcmp(t, "matching_fluids")) n->op = B_FLUID, n->i[3] = !strcmp(kind(j, "fluids"), "empty") ? 0 : jget(j, "state") ? 2 : 1;
    else if (!strcmp(t, "has_sturdy_face")) n->op = B_STURDY, n->i[3] = dir_named(js(j, "direction"));
    else if (!strcmp(t, "solid")) n->op = B_SOLID;
    else if (!strcmp(t, "replaceable")) n->op = B_REPL;
    else if (!strcmp(t, "would_survive")) n->op = B_SURVIVE, n->i[3] = state_of(jget(j, "state"));
    else if (!strcmp(t, "all_of") || !strcmp(t, "any_of")) {
        n->op = t[1] == 'l' ? B_ALL : B_ANY;
        N **q = &n->kid;
        for (J *e = jget(j, jget(j, "rules") ? "rules" : "predicates")->kid; e; e = e->next, q = &(*q)->next) *q = pred(e);
    } else if (!strcmp(t, "not")) n->op = B_NOT, n->kid = pred(jget(j, "predicate"));
    else if (!strcmp(t, "volume_match")) n->op = B_VOLUME, triple(jget(j, "min"), n->i), triple(jget(j, "max"), n->i + 3), n->kid = pred(jget(j, "match"));
    else if (!strcmp(t, "below_heightmap")) n->op = B_BELOW, n->i[3] = heightmap(j);
    else if (!strcmp(t, "height_range") || !strcmp(t, "height_match")) n->op = B_HEIGHT, n->i[3] = bound(jget(j, "min_inclusive")), n->i[4] = bound(jget(j, "max_inclusive"));
    else if (!strcmp(t, "inside_world_bounds")) n->op = B_BOUNDS;
    else if (strcmp(t, "true") && strcmp(t, "always_true")) die("unknown block test %s", t);
    return n;
}

static bool test(const N *n, P3 at) {
    P3 p = off(at, n->i[0], n->i[1], n->i[2]);
    switch (n->op) {
    case B_SET: return has(n->set, get(p));
    case B_FLUID: return !n->i[3] ? !(phys(get(p)) & PH_FLUID) : watery(get(p)) && (n->i[3] == 1 || source(get(p)));
    case B_STURDY: return sturdy(get(p), n->i[3]);
    case B_SOLID: return solid(get(p));
    case B_REPL: return blk[state_blk[get(p)]].flags & F_REPL;
    case B_SURVIVE: return survives(n->i[3], p);
    case B_ALL:
        for (const N *k = n->kid; k; k = k->next)
            if (!test(k, at)) return false;
        return true;
    case B_ANY:
        for (const N *k = n->kid; k; k = k->next)
            if (test(k, at)) return true;
        return false;
    case B_NOT: return !test(n->kid, at);
    case B_VOLUME:
        for (int x = n->i[0]; x <= n->i[3]; x++)
            for (int z = n->i[2]; z <= n->i[5]; z++)
                for (int y = n->i[1]; y <= n->i[4]; y++)
                    if (!test(n->kid, off(at, x, y, z))) return false;
        return true;
    case B_BELOW: return at.y < top_at(n->i[3], at.x, at.z);
    case B_HEIGHT: return at.y >= n->i[3] && at.y <= n->i[4];
    case B_BOUNDS: return (unsigned)(p.y - MINY) < HEIGHT;
    }
    return true;
}

enum { S_ONE, S_WEIGHTED, S_NOISE, S_DUAL, S_THRESHOLD, S_RANDINT, S_RULES, S_ROTATED, S_RANDBLOCK, S_COPY };

static N *states(const J *j);

static N *state_list(const J *j, int *n) {
    N *o = nullptr, **q = &o;
    for (J *e = j->kid; e; e = e->next, q = &(*q)->next, ++*n) *q = states(e);
    return o;
}

static N *states(const J *j) {
    N *n = nnew(S_ONE);
    if (j->t == 's' && !block(j->s)) {
        Arena a = nullptr;
        J *f = jar_json(&a, "data/minecraft/worldgen/block_state_provider/%s.json", bare(j->s));
        if (!f) die("unknown state provider %s", j->s);
        n = states(f);
        afree(&a);
        return n;
    }
    if (j->t == 's' || !js(j, "type")) return n->i[0] = state_of(j), n;
    const char *t = kind(j, "type");
    n->d[0] = (double)(float)jnum(j, "scale", 1), n->f[1] = jnum(j, "slow_scale", 1);
    if (jget(j, "noise")) noise_build(n->ns, jget(j, "noise"), nullptr, jnum(j, "seed", 0));
    if (!strcmp(t, "simple")) return states(jget(j, "state"));
    if (!strcmp(t, "weighted")) {
        n->op = S_WEIGHTED;
        N **q = &n->kid;
        for (J *e = jget(j, "entries")->kid; e; e = e->next, q = &(*q)->next) *q = states(jget(e, "data")), n->i[0] += (*q)->i[5] = jnum(e, "weight", 1);
    } else if (!strcmp(t, "noise") || !strcmp(t, "dual_noise")) {
        n->op = *t == 'n' ? S_NOISE : S_DUAL;
        n->kid = state_list(jget(j, "states"), n->i);
        if (n->op == S_DUAL) noise_build(n->ns + 1, jget(j, "slow_noise"), nullptr, jnum(j, "seed", 0)), n->i[1] = jget(j, "variety")->kid->n, n->i[2] = jget(j, "variety")->kid->next->n;
    } else if (!strcmp(t, "noise_threshold")) {
        n->op = S_THRESHOLD, n->f[2] = jnum(j, "threshold", 0), n->f[3] = jnum(j, "high_chance", 0);
        n->k[0] = states(jget(j, "default_state")), n->k[1] = state_list(jget(j, "low_states"), n->i), n->k[2] = state_list(jget(j, "high_states"), n->i + 1);
    } else if (!strcmp(t, "randomized_int")) {
        n->op = S_RANDINT, n->k[0] = states(jget(j, "source")), n->k[1] = ints(jget(j, "values"));
        const char *p = js(j, "property");
        n->set = memcpy(anew(&W.mem, strlen(p) + 1), p, strlen(p) + 1);
    } else if (!strcmp(t, "rule_based")) {
        n->op = S_RULES, n->k[0] = jget(j, "fallback") ? states(jget(j, "fallback")) : nullptr;
        N **q = &n->kid;
        for (J *e = jget(j, "rules")->kid; e; e = e->next, q = &(*q)->next) *q = nnew(0), (*q)->k[0] = pred(jget(e, "if_true")), (*q)->k[1] = states(jget(e, "then"));
    } else if (!strcmp(t, "rotated")) n->op = S_ROTATED, n->k[0] = states(jget(j, "state")), n->i[0] = js(j, "direction") ? dir_named(js(j, "direction")) : -1;
    else if (!strcmp(t, "copy_properties")) n->op = S_COPY, n->k[0] = states(jget(j, "source"));
    else if (!strcmp(t, "random_block")) {
        n->op = S_RANDBLOCK;
        const u64 *s = set_of(jget(j, "blocks"));
        N **q = &n->kid;
        for (int i = 0; i < nblk; i++)
            if (s[i >> 6] >> (i & 63) & 1) *q = nnew(S_ONE), (*q)->i[0] = blk[i].first + blk[i].def, q = &(*q)->next, n->i[0]++;
    } else die("unknown state provider %s", t);
    return n;
}

static const N *nth(const N *l, int i) {
    while (i--) l = l->next;
    return l;
}

static int noise_pick(float v, int n) { return CLAMP((1.0f + v) / 2.0f, 0.0f, 0.9999f) * (float)n; }

static int pick(const N *n, P3 p) {
    switch (n->op) {
    case S_WEIGHTED: {
        const N *e = n->kid;
        for (int r = dint(n->i[0]); (r -= e->i[5]) >= 0;) e = e->next;
        return pick(e, p);
    }
    case S_NOISE: return nth(n->kid, noise_pick(noise(n->ns, p.x * n->d[0], p.y * n->d[0], p.z * n->d[0]), n->i[0]))->i[0];
    case S_DUAL: {
        float s = n->f[1];
#define SLOW(x_, z_) noise(n->ns + 1, (double)((float)(x_) * s), (double)((float)p.y * s), (double)((float)(z_) * s))
        double v = CLAMP(((double)SLOW(p.x, p.z) + 1) / 2, 0, 1);
        int c = n->i[1] + v * (n->i[2] + 1 - n->i[1]), at = noise_pick(noise(n->ns, p.x * n->d[0], p.y * n->d[0], p.z * n->d[0]), c);
        return nth(n->kid, noise_pick(SLOW(p.x + at * 54545, p.z + at * 34234), n->i[0]))->i[0];
    }
    case S_THRESHOLD:
        if ((double)noise(n->ns, p.x * n->d[0], p.y * n->d[0], p.z * n->d[0]) < (double)n->f[2]) return nth(n->k[1], dint(n->i[0]))->i[0];
        if (dfloat() < n->f[3]) return nth(n->k[2], dint(n->i[1]))->i[0];
        return n->k[0]->i[0];
    case S_RANDINT: {
        int s = pick(n->k[0], p);
        char v[12];
        snprintf(v, sizeof v, "%d", val(n->k[1]));
        return with(s, (const char *)n->set, v);
    }
    case S_RULES:
        for (const N *r = n->kid; r; r = r->next) {
            int s = test(r->k[0], p) ? pick(r->k[1], p) : -1;
            if (s >= 0) return s;
        }
        return n->k[0] ? pick(n->k[0], p) : -1;
    case S_ROTATED: {
        int d = n->i[0] < 0 ? dint(6) : n->i[0];
        return with(axis_of(pick(n->k[0], p), d), "facing", SIDE[d]);
    }
    case S_RANDBLOCK: return nth(n->kid, dint(n->i[0]))->i[0];
    case S_COPY: {
        int s = pick(n->k[0], p), o = get(p);
        const Blk *b = blk + state_blk[o];
        for (int i = 0; i < b->nprop; i++) {
            char k[32], v[32];
            size_t l;
            const char *w = state_str(b, o, i, &l);
            snprintf(k, sizeof k, "%.*s", (int)strcspn(b->prop[i], "="), b->prop[i]), snprintf(v, sizeof v, "%.*s", (int)l, w);
            s = with(s, k, v);
        }
        return s;
    }
    }
    return n->i[0];
}

static int pick_must(const N *n, P3 p) {
    int s = pick(n, p);
    return s < 0 ? get(p) : s;
}

enum { M_COUNT, M_RARITY, M_SQUARE, M_HEIGHTMAP, M_RANGE, M_OFFSET, M_SCAN, M_WATER, M_RELATIVE, M_NOISELEVEL, M_NOISECOUNT, M_CHANCE, M_CHOICE, M_PRED, M_BIOME, M_CUBOID };

static N *modifier(const J *j) {
    const char *t = kind(j, "type");
    N *n = nnew(M_COUNT);
    if (!strcmp(t, "count")) n->k[0] = ints(jget(j, "count"));
    else if (!strcmp(t, "rarity_filter")) n->op = M_RARITY, n->f[0] = 1.0f / (float)jnum(j, "chance", 1);
    else if (!strcmp(t, "in_square")) n->op = M_SQUARE;
    else if (!strcmp(t, "heightmap")) n->op = M_HEIGHTMAP, n->i[0] = heightmap(j);
    else if (!strcmp(t, "height_range")) n->op = M_RANGE, n->k[0] = ints(jget(j, "height"));
    else if (!strcmp(t, "offset")) n->op = M_OFFSET, n->k[0] = ints(jget(j, "x")), n->k[1] = ints(jget(j, "y")), n->k[2] = ints(jget(j, "z"));
    else if (!strcmp(t, "environment_scan"))
        n->op = M_SCAN, n->i[0] = dir_named(js(j, "direction_of_search")), n->i[1] = jnum(j, "max_steps", 1), n->k[0] = pred(jget(j, "target_condition")), n->k[1] = pred(jget(j, "allowed_search_condition"));
    else if (!strcmp(t, "surface_water_depth_filter")) n->op = M_WATER, n->i[0] = jnum(j, "max_water_depth", 0);
    else if (!strcmp(t, "surface_relative_threshold_filter")) n->op = M_RELATIVE, n->i[0] = heightmap(j), n->i[1] = jnum(j, "min_inclusive", INT32_MIN), n->i[2] = jnum(j, "max_inclusive", INT32_MAX);
    else if (!strcmp(t, "noise_threshold_count")) n->op = M_NOISELEVEL, n->d[0] = jnum(j, "noise_level", 0), n->i[0] = jnum(j, "below_noise", 0), n->i[1] = jnum(j, "above_noise", 0);
    else if (!strcmp(t, "noise_based_count")) n->op = M_NOISECOUNT, n->i[0] = jnum(j, "noise_to_count_ratio", 0), n->d[0] = jnum(j, "noise_factor", 1), n->d[1] = jnum(j, "noise_offset", 0);
    else if (!strcmp(t, "random_chance")) n->op = M_CHANCE, n->f[0] = jnum(j, "chance", 0);
    else if (!strcmp(t, "randomly_selected")) {
        n->op = M_CHOICE;
        N **q = &n->kid;
        for (J *e = jget(j, "placements")->kid; e; e = e->next, q = &(*q)->next, n->i[0]++) *q = modifier(e);
    } else if (!strcmp(t, "block_predicate_filter")) n->op = M_PRED, n->k[0] = pred(jget(j, "predicate"));
    else if (!strcmp(t, "biome")) n->op = M_BIOME;
    else if (!strcmp(t, "cuboid")) n->op = M_CUBOID, n->k[0] = ints(jget(j, "xz_size")), n->k[1] = ints(jget(j, "y_size")), n->i[0] = jnum(j, "include_edges", 1), n->i[1] = jnum(j, "include_interior", 1);
    else die("unknown placement %s", t);
    return n;
}

enum { E_NONE, E_BLOCK, E_COLUMN, E_DISK, E_SELECT, E_SIMPLE, E_WEIGHTED, E_COIN, E_SEQ, E_OVERLAY, E_ORE, E_SPRING, E_FREEZE, E_BAMBOO, E_VINES, E_BROWN, E_RED, E_FALLEN, E_TREE, E_BLOB,
       E_PATCH, E_SPREAD, E_PILE, E_FACES, E_SPIKE, E_LAKE, E_ROOM, E_GEODE, E_ROOTS, E_DRIP, E_CLUSTER, E_MAGMA };
enum { T_STRAIGHT, T_FORKING, T_GIANT, T_JUNGLE, T_DARK, T_FANCY, T_BENDING, T_UPWARD, T_CHERRY, T_POPLAR };
enum { L_BLOB, L_SPRUCE, L_PINE, L_ACACIA, L_BUSH, L_FANCY, L_JUNGLE, L_MEGAPINE, L_DARK, L_SPREAD, L_CHERRY, L_POPLAR };
enum { A_GROUND, A_LEAVES, A_LOGS, A_BEES, A_COCOA, A_HEART, A_LEAFVINE, A_MOSS, A_LITTER, A_SHELF, A_TRUNKVINE };

static N *feature(const J *j);

static N *reals(const J *j) {
    N *n = nnew(0);
    const char *t = kind(j, "type");
    n->f[0] = j->t == 'n' ? j->n : jnum(j, *t == 'u' ? "min_inclusive" : "mean", 0);
    if (*t == 'u') n->op = 1, n->f[1] = jnum(j, "max_exclusive", 0);
    else if (*t) n->op = 2, n->f[1] = jnum(j, "deviation", 0), n->f[2] = jnum(j, "min", 0), n->f[3] = jnum(j, "max", 0);
    return n;
}

static int named(const char *t, const char *const *v, int n, const char *what) {
    for (int i = 0; i < n; i++)
        if (!strcmp(v[i], t)) return i;
    die("unknown %s %s", what, t);
}

static N *placed(const J *j) {
    char *key = nullptr;
    if (j->t == 's') {
        for (int i = 0; i < F.nplaced; i++)
            if (!strcmp(F.pname[i], bare(j->s))) return F.placed[i];
        key = strcpy(anew(&W.mem, strlen(j->s) + 1), bare(j->s));
    }
    Arena a = nullptr;
    const J *b = key ? jar_json(&a, "data/minecraft/worldgen/placed_feature/%s.json", key) : j;
    if (!b || F.nplaced == LEN(F.placed)) die("missing placed feature %s", key ? key : "");
    N *n = nnew(0), **q = &n->kid;
    if (key) F.pname[F.nplaced] = key, F.placed[F.nplaced++] = n;
    n->set = memset(anew(&W.mem, 16), 0, 16);
    n->k[0] = feature(jget(b, "feature"));
    for (J *e = jget(b, "placement") ? jget(b, "placement")->kid : nullptr; e; e = e->next, q = &(*q)->next) *q = modifier(e);
    afree(&a);
    return n;
}

static int sides(const J *j) {
    int m = 0;
    for (J *e = j ? j->kid : nullptr; e; e = e->next) m = m * 8 + 1 + dir_named(e->s);
    return m;
}

static N *decorator(const J *j) {
    static const char *const v[] = {"alter_ground", "attached_to_leaves", "attached_to_logs", "beehive", "cocoa", "creaking_heart", "leave_vine", "pale_moss", "place_on_ground", "shelf_mushroom", "trunk_vine"};
    N *n = nnew(named(kind(j, "type"), v, LEN(v), "tree decorator"));
    const J *s = jget(j, "provider");
    if (!s) s = jget(j, "block_provider");
    if (!s) s = jget(j, "block_state_provider");
    if (s) n->k[0] = states(s);
    n->f[0] = jnum(j, "probability", 0);
    n->i[0] = sides(jget(j, "directions"));
    if (n->op == A_LEAVES) n->i[1] = jnum(j, "exclusion_radius_xz", 0), n->i[2] = jnum(j, "exclusion_radius_y", 0), n->i[3] = jnum(j, "required_empty_blocks", 1);
    if (n->op == A_LITTER) n->i[1] = jnum(j, "tries", 128), n->i[2] = jnum(j, "radius", 2), n->i[3] = jnum(j, "height", 1);
    if (n->op == A_MOSS) {
        n->f[0] = jnum(j, "leaves_probability", 0), n->f[1] = jnum(j, "trunk_probability", 0), n->f[2] = jnum(j, "ground_probability", 0);
        n->k[1] = feature(&(J){.t = 's', .s = "pale_moss_patch"});
    }
    return n;
}

static N *decorators(const J *j) {
    N *o = nullptr, **q = &o;
    for (J *e = j ? j->kid : nullptr; e; e = e->next, q = &(*q)->next) *q = decorator(e);
    return o;
}

static N *trunk(const J *j) {
    static const char *const v[] = {"straight_trunk_placer", "forking_trunk_placer", "giant_trunk_placer", "mega_jungle_trunk_placer", "dark_oak_trunk_placer", "fancy_trunk_placer",
                                    "bending_trunk_placer", "upwards_branching_trunk_placer", "cherry_trunk_placer", "poplar_trunk_placer"};
    N *n = nnew(named(kind(j, "type"), v, LEN(v), "trunk placer"));
    n->i[0] = jnum(j, "base_height", 0), n->i[1] = jnum(j, "height_rand_a", 0), n->i[2] = jnum(j, "height_rand_b", 0);
    if (n->op == T_BENDING) n->i[3] = jnum(j, "min_height_for_leaves", 1), n->k[0] = ints(jget(j, "bend_length"));
    if (n->op == T_UPWARD) n->k[0] = ints(jget(j, "extra_branch_steps")), n->k[1] = ints(jget(j, "extra_branch_length")), n->f[0] = jnum(j, "place_branch_per_log_probability", 0), n->set = set_of(jget(j, "can_grow_through"));
    if (n->op == T_CHERRY) {
        n->k[0] = ints(jget(j, "branch_count")), n->k[1] = ints(jget(j, "branch_horizontal_length")), n->k[2] = ints(jget(j, "branch_start_offset_from_top")), n->k[3] = ints(jget(j, "branch_end_offset_from_top"));
        *(n->k[4] = nnew(I_UNIFORM)) = *n->k[2], n->k[4]->i[1]--;
    }
    if (n->op == T_POPLAR) n->k[0] = ints(jget(j, "trunk_height_above_branches")), n->k[1] = ints(jget(j, "branch_amount"));
    return n;
}

static N *foliage(const J *j) {
    static const char *const v[] = {"blob_foliage_placer", "spruce_foliage_placer", "pine_foliage_placer", "acacia_foliage_placer", "bush_foliage_placer", "fancy_foliage_placer",
                                    "jungle_foliage_placer", "mega_pine_foliage_placer", "dark_oak_foliage_placer", "random_spread_foliage_placer", "cherry_foliage_placer", "poplar_foliage_placer"};
    N *n = nnew(named(kind(j, "type"), v, LEN(v), "foliage placer"));
    const J *h = jget(j, n->op == L_SPRUCE ? "trunk_height" : n->op == L_MEGAPINE ? "crown_height" : n->op == L_SPREAD ? "foliage_height" : "height");
    n->k[0] = ints(jget(j, "radius")), n->k[1] = ints(jget(j, "offset")), n->k[2] = ints(h);
    n->i[0] = jnum(j, "leaf_placement_attempts", 0);
    if (n->op == L_CHERRY)
        n->f[0] = jnum(j, "wide_bottom_layer_hole_chance", 0), n->f[1] = jnum(j, "corner_hole_chance", 0), n->f[2] = jnum(j, "hanging_leaves_chance", 0), n->f[3] = jnum(j, "hanging_leaves_extension_chance", 0);
    if (n->op == L_POPLAR) n->f[0] = jnum(j, "side_hole_chance", 0);
    return n;
}

static N *placed_list(const J *j) {
    N *o = nullptr, **q = &o;
    for (const J *e = j->t == '[' ? j->kid : j; e; e = j->t == '[' ? e->next : nullptr, q = &(*q)->next) {
        const J *f = jget(e, "data") ? jget(e, "data") : jget(e, "chance") ? jget(e, "feature") : e;
        *q = nnew(0), (*q)->k[0] = placed(f), (*q)->i[0] = jnum(e, "weight", 1), (*q)->f[0] = jnum(e, "chance", 0);
    }
    return o;
}

static N *feature(const J *j) {
    if (j->t == 's') {
        for (int i = 0; i < F.nfeat; i++)
            if (!strcmp(F.fname[i], bare(j->s))) return F.feat[i];
        char *key = strcpy(anew(&W.mem, strlen(j->s) + 1), bare(j->s));
        Arena a = nullptr;
        J *f = jar_json(&a, "data/minecraft/worldgen/feature/%s.json", key);
        if (!f || F.nfeat == LEN(F.feat)) die("missing feature %s", key);
        int at = F.nfeat++;
        F.fname[at] = key, F.feat[at] = nnew(E_NONE);
        *F.feat[at] = *feature(f);
        afree(&a);
        return F.feat[at];
    }
    const char *t = kind(j, "type");
    N *n = nnew(E_NONE), **q = &n->kid;
    const J *to = jget(j, "state") ? jget(j, "state") : jget(j, "state_provider") ? jget(j, "state_provider") : jget(j, "block");
    if (!strcmp(t, "simple_block")) n->op = E_BLOCK, n->k[0] = states(jget(j, "to_place"));
    else if (!strcmp(t, "block_column")) {
        n->op = E_COLUMN, n->k[0] = pred(jget(j, "allowed_placement")), n->i[0] = dir_named(js(j, "direction")), n->i[1] = jnum(j, "prioritize_tip", 0);
        for (J *e = jget(j, "layers")->kid; e; e = e->next, q = &(*q)->next) *q = nnew(0), (*q)->k[0] = ints(jget(e, "height")), (*q)->k[1] = states(jget(e, "provider"));
    } else if (!strcmp(t, "disk")) n->op = E_DISK, n->k[0] = states(to), n->k[1] = pred(jget(j, "target")), n->k[2] = ints(jget(j, "radius")), n->i[0] = jnum(j, "half_height", 0);
    else if (!strcmp(t, "random_selector")) n->op = E_SELECT, n->kid = placed_list(jget(j, "features")), n->k[0] = placed(jget(j, "default"));
    else if (!strcmp(t, "random_boolean_selector")) n->op = E_COIN, n->k[0] = placed(jget(j, "feature_true")), n->k[1] = placed(jget(j, "feature_false"));
    else if (!strcmp(t, "simple_random_selector") || !strcmp(t, "weighted_random_selector") || !strcmp(t, "sequence") || !strcmp(t, "overlay")) {
        n->op = *t == 'w' ? E_WEIGHTED : *t == 'o' ? E_OVERLAY : t[1] == 'i' ? E_SIMPLE : E_SEQ, n->kid = placed_list(jget(j, "features"));
        for (N *e = n->kid; e; e = e->next) n->i[0] += e->i[0];
    } else if (!strcmp(t, "ore")) {
        n->op = E_ORE, n->i[0] = jnum(j, "size", 0), n->f[0] = jnum(j, "discard_chance_on_air_exposure", 0);
        for (J *e = jget(j, "targets")->kid; e; e = e->next, q = &(*q)->next) *q = nnew(0), (*q)->k[0] = pred(jget(e, "target")), (*q)->i[0] = state_of(jget(e, "state"));
    } else if (!strcmp(t, "spring_feature")) {
        const Blk *b = block(js(to, "id"));
        n->op = E_SPRING, n->i[0] = b->first + b->def, n->i[1] = jnum(j, "requires_block_below", 1), n->i[2] = jnum(j, "rock_count", 4), n->i[3] = jnum(j, "hole_count", 1), n->set = set_of(jget(j, "valid_blocks"));
    } else if (!strcmp(t, "freeze_top_layer")) n->op = E_FREEZE;
    else if (!strcmp(t, "bamboo")) n->op = E_BAMBOO, n->f[0] = jnum(j, "probability", 0);
    else if (!strcmp(t, "vines")) n->op = E_VINES;
    else if (!strcmp(t, "huge_brown_mushroom") || !strcmp(t, "huge_red_mushroom"))
        n->op = t[5] == 'b' ? E_BROWN : E_RED, n->k[0] = states(jget(j, "cap_provider")), n->k[1] = states(jget(j, "stem_provider")), n->k[2] = pred(jget(j, "can_place_on")), n->i[0] = jnum(j, "foliage_radius", 2);
    else if (!strcmp(t, "fallen_tree")) n->op = E_FALLEN, n->k[0] = states(jget(j, "trunk_provider")), n->k[1] = ints(jget(j, "log_length")), n->k[2] = decorators(jget(j, "stump_decorators")), n->k[3] = decorators(jget(j, "log_decorators"));
    else if (!strcmp(t, "tree")) {
        const J *z = jget(j, "minimum_size"), *r = jget(j, "root_placer");
        bool three = !strncmp(kind(z, "type"), "three", 5);
        n->op = E_TREE, n->k[0] = trunk(jget(j, "trunk_placer")), n->k[1] = foliage(jget(j, "foliage_placer")), n->k[2] = states(jget(j, "trunk_provider")), n->k[3] = states(jget(j, "foliage_provider"));
        n->k[4] = states(jget(j, "below_trunk_provider")), n->kid = decorators(jget(j, "decorators")), n->i[0] = jnum(j, "ignore_vines", 0), n->i[1] = jnum(z, "min_clipped_height", 999);
        N *s = n->k[5] = nnew(three);
        s->i[0] = jnum(z, "limit", 1), s->i[1] = jnum(z, "upper_limit", 1), s->i[2] = jnum(z, "lower_size", 0), s->i[3] = jnum(z, "middle_size", 1), s->i[4] = jnum(z, "upper_size", 1);
        if (r) {
            const J *m = jget(r, "mangrove_root_placement"), *up = jget(r, "above_root_placement");
            N *o = n->k[6] = nnew(0);
            o->k[0] = ints(jget(r, "trunk_offset_y")), o->k[1] = states(jget(r, "root_provider")), o->k[2] = states(jget(m, "muddy_roots_provider"));
            o->k[3] = up ? states(jget(up, "above_root_provider")) : nullptr, o->f[1] = jnum(up, "above_root_placement_chance", 0);
            o->set = set_of(jget(m, "can_grow_through")), o->set2 = set_of(jget(m, "muddy_roots_in"));
            o->i[0] = jnum(m, "max_root_width", 8), o->i[1] = jnum(m, "max_root_length", 15), o->f[0] = jnum(m, "random_skew_chance", 0);
        }
    } else if (!strcmp(t, "block_blob")) n->op = E_BLOB, n->i[0] = state_of(to), n->k[0] = pred(jget(j, "can_place_on"));
    else if (!strcmp(t, "vegetation_patch") || !strcmp(t, "waterlogged_vegetation_patch")) {
        n->op = E_PATCH, n->i[0] = *t == 'w', n->i[1] = !strcmp(kind(j, "surface"), "ceiling") ? UP : DOWN, n->i[2] = jnum(j, "vertical_range", 1);
        n->set = set_of(jget(j, "replaceable")), n->k[0] = states(jget(j, "ground_state")), n->k[1] = placed(jget(j, "vegetation_feature")), n->k[2] = ints(jget(j, "depth")), n->k[3] = ints(jget(j, "xz_radius"));
        n->f[0] = jnum(j, "extra_bottom_block_chance", 0), n->f[1] = jnum(j, "extra_edge_column_chance", 0), n->f[2] = jnum(j, "vegetation_chance", 0);
    } else if (!strcmp(t, "random_neighbor_spread"))
        n->op = E_SPREAD, n->k[0] = states(to), n->k[1] = pred(jget(j, "can_replace")), n->k[2] = ints(jget(j, "attempts")), n->k[3] = ints(jget(j, "xz_offset")), n->k[4] = ints(jget(j, "y_offset")), n->set = set_of(jget(j, "accepted_neighbors"));
    else if (!strcmp(t, "block_pile")) n->op = E_PILE, n->k[0] = states(to);
    else if (!strcmp(t, "multiface_growth")) {
        n->op = E_FACES, n->i[0] = state_of(jget(j, "block")), n->i[1] = jnum(j, "search_range", 10), n->f[0] = jnum(j, "chance_of_spreading", 0.5), n->set = set_of(jget(j, "can_be_placed_on"));
        n->i[2] = (jnum(j, "can_place_on_ceiling", 0) ? 1 << UP : 0) | (jnum(j, "can_place_on_floor", 0) ? 1 << DOWN : 0) | (jnum(j, "can_place_on_wall", 0) ? 60 : 0);
    } else if (!strcmp(t, "spike")) n->op = E_SPIKE, n->i[0] = state_of(to), n->k[0] = pred(jget(j, "can_place_on")), n->k[1] = pred(jget(j, "can_replace"));
    else if (!strcmp(t, "lake")) n->op = E_LAKE, n->k[0] = states(jget(j, "fluid")), n->k[1] = states(jget(j, "barrier")), n->k[2] = pred(jget(j, "can_place_feature")), n->k[3] = pred(jget(j, "can_replace_with_air_or_fluid")), n->k[4] = pred(jget(j, "can_replace_with_barrier"));
    else if (!strcmp(t, "monster_room")) n->op = E_ROOM;
    else if (!strcmp(t, "geode")) {
        const J *b = jget(j, "blocks"), *l = jget(j, "layers"), *c = jget(j, "crack");
        static const char *const p[] = {"filling_provider", "inner_layer_provider", "alternate_inner_layer_provider", "middle_layer_provider", "outer_layer_provider"};
        n->op = E_GEODE, n->set = set_of(jget(b, "cannot_replace")), n->set2 = set_of(jget(b, "invalid_blocks")), n->i[0] = jnum(j, "invalid_blocks_threshold", 1);
        for (int i = 0; i < 5; i++) n->k[i] = states(jget(b, p[i]));
        n->kid = state_list(jget(b, "inner_placements"), n->i + 1), n->k[5] = ints(jget(j, "outer_wall_distance"));
        N *g = n->k[6] = nnew(0);
        g->d[0] = jnum(l, "filling", 1.7), g->d[1] = jnum(l, "inner_layer", 2.2), g->d[2] = jnum(l, "middle_layer", 3.2), g->k[0] = nnew(0), g->k[0]->d[0] = jnum(l, "outer_layer", 4.2);
        g->f[0] = jnum(j, "use_alternate_layer0_chance", 0), g->f[1] = jnum(j, "use_potential_placements_chance", 0.35), g->i[0] = jnum(j, "placements_require_layer0_alternate", 1);
        g->k[0]->d[1] = jnum(c, "generate_crack_chance", 1), g->k[0]->d[2] = jnum(c, "base_crack_size", 2), g->i[1] = jnum(c, "crack_point_offset", 2);
        g->k[1] = jget(j, "distribution_points") ? ints(jget(j, "distribution_points")) : ints(json(&W.mem, strcpy(anew(&W.mem, 80), "{\"type\":\"uniform\",\"min_inclusive\":3,\"max_inclusive\":4}")));
        g->k[2] = jget(j, "point_offset") ? ints(jget(j, "point_offset")) : ints(json(&W.mem, strcpy(anew(&W.mem, 80), "{\"type\":\"uniform\",\"min_inclusive\":1,\"max_inclusive\":2}")));
        g->i[2] = jnum(j, "min_gen_offset", -16), g->i[3] = jnum(j, "max_gen_offset", 16), g->d[0] += 0, n->d[0] = jnum(j, "noise_multiplier", 0.05);
        noise_build(n->ns, json(&W.mem, strcpy(anew(&W.mem, 80), "{\"base_octave\":-4,\"base_amplitude\":0.955388882960065}")), nullptr, W.seed);
    } else if (!strcmp(t, "root_system")) {
        n->op = E_ROOTS, n->k[0] = pred(jget(j, "allowed_tree_position")), n->k[1] = placed(jget(j, "feature")), n->k[2] = states(jget(j, "root_state_provider")), n->k[3] = states(jget(j, "hanging_root_state_provider"));
        n->set = set_of(jget(j, "root_replaceable"));
        static const char *const k[] = {"root_column_max_height", "required_vertical_space_for_tree", "allowed_vertical_water_for_tree", "level_test_distance", "max_level_deviation", "root_placement_attempts", "root_radius",
                                        "hanging_root_placement_attempts", "hanging_root_radius", "hanging_roots_vertical_span"};
        for (int i = 0; i < LEN(k); i++) n->i[i] = jnum(j, k[i], 0);
    } else if (!strcmp(t, "speleothem")) {
        n->op = E_DRIP, n->i[0] = state_of(jget(j, "base_block")), n->i[1] = state_of(jget(j, "pointed_block")), n->set = set_of(jget(j, "replaceable_blocks"));
        n->f[0] = jnum(j, "chance_of_taller_generation", .2), n->f[1] = jnum(j, "chance_of_directional_spread", .7), n->f[2] = jnum(j, "chance_of_spread_radius2", .5), n->f[3] = jnum(j, "chance_of_spread_radius3", .5);
    } else if (!strcmp(t, "speleothem_cluster")) {
        n->op = E_CLUSTER, n->i[0] = state_of(jget(j, "base_block")), n->i[1] = state_of(jget(j, "pointed_block")), n->set = set_of(jget(j, "replaceable_blocks"));
        n->k[0] = ints(jget(j, "height")), n->k[1] = ints(jget(j, "radius")), n->k[2] = ints(jget(j, "speleothem_block_layer_thickness")), n->k[3] = reals(jget(j, "wetness")), n->k[4] = reals(jget(j, "density"));
        n->i[2] = jnum(j, "max_distance_from_edge_affecting_chance_of_speleothem", 1), n->i[3] = jnum(j, "floor_to_ceiling_search_range", 1), n->i[4] = jnum(j, "max_distance_from_center_affecting_height_bias", 1);
        n->i[5] = jnum(j, "height_deviation", 1), n->i[6] = jnum(j, "max_stalagmite_stalactite_height_diff", 0), n->f[0] = jnum(j, "chance_of_speleothem_at_max_distance_from_center", 0);
    } else if (!strcmp(t, "underwater_magma"))
        n->op = E_MAGMA, n->i[0] = jnum(j, "floor_search_range", 5), n->i[1] = jnum(j, "placement_radius_around_floor", 1), n->f[0] = jnum(j, "placement_probability_per_valid_position", .5);
    else F.missing++;
    return n;
}

static bool place(const N *f, P3 p);

static bool run(const N *f, const N *m, P3 p, const N *top) {
    if (!m) return place(f->k[0], p);
    bool any = false;
    int n = 0;
    P3 q = p;
#define NEXT(at) (any |= run(f, m->next, at, top))
    switch (m->op) {
    case M_COUNT: n = val(m->k[0]); break;
    case M_NOISELEVEL: n = simplex(&F.info, p.x / 200.0, p.z / 200.0) < m->d[0] ? m->i[0] : m->i[1]; break;
    case M_NOISECOUNT: n = ceil((simplex(&F.info, p.x / m->d[0], p.z / m->d[0]) + m->d[1]) * m->i[0]); break;
    case M_RARITY:
    case M_CHANCE: n = dfloat() < m->f[0]; break;
    case M_SQUARE: q.x += dint(16), q.z += dint(16), n = 1; break;
    case M_HEIGHTMAP: q.y = top_at(m->i[0], p.x, p.z), n = q.y > MINY; break;
    case M_RANGE: q.y = val(m->k[0]), n = 1; break;
    case M_OFFSET: q.x += val(m->k[0]), q.y += val(m->k[1]), q.z += val(m->k[2]), n = 1; break;
    case M_SCAN:
        if (!test(m->k[1], q)) break;
        for (int i = 0; i < m->i[1]; i++) {
            if (test(m->k[0], q)) return NEXT(q);
            q = go(q, m->i[0], 1);
            if ((unsigned)(q.y - MINY) >= HEIGHT) return false;
            if (!test(m->k[1], q)) break;
        }
        n = test(m->k[0], q);
        break;
    case M_WATER: n = top_at(H_WORLD, p.x, p.z) - top_at(H_FLOOR, p.x, p.z) <= m->i[0]; break;
    case M_RELATIVE: {
        i64 h = top_at(m->i[0], p.x, p.z);
        n = h + m->i[1] <= p.y && p.y <= h + m->i[2];
        break;
    }
    case M_CHOICE: {
        N one = *nth(m->kid, dint(m->i[0]));
        one.next = m->next;
        return run(f, &one, p, top);
    }
    case M_PRED: n = test(m->k[0], p); break;
    case M_BIOME: {
        int b = biome_near(p);
        n = !top || top->set[b >> 6] >> (b & 63) & 1;
        break;
    }
    case M_CUBOID: {
        int h = val(m->k[1]), w = val(m->k[0]), l = val(m->k[0]);
        for (int x = 0; x < w; x++)
            for (int y = 0; y < h; y++)
                for (int z = 0; z < l; z++) {
                    int e = (!x || x == w - 1) + (!y || y == h - 1) + (!z || z == l - 1);
                    if ((e > 1 && !m->i[0]) || (!e && !m->i[1])) continue;
                    NEXT(off(p, x, y, z));
                }
        return any;
    }
    }
    for (int i = 0; i < n; i++) NEXT(q);
    return any;
}

static bool put_feature(const N *f, P3 p) { return run(f, f->kid, p, nullptr); }

static void set_clear(PSet *s) {
    if (s->n) memset(s->h, 0, sizeof s->h);
    s->n = 0;
}

static u32 set_slot(const PSet *s, P3 p) {
    u32 h = ((u32)p.x * 73856093u ^ (u32)p.y * 19349663u ^ (u32)p.z * 83492791u) * 2654435761u >> 18;
    while (s->h[h] && memcmp(s->p + s->h[h] - 1, &p, sizeof p)) h = (h + 1) & (SETMAX * 2 - 1);
    return h;
}

static bool set_has(const PSet *s, P3 p) { return s->h[set_slot(s, p)]; }

static void set_add(PSet *s, P3 p) {
    u32 h = set_slot(s, p);
    if (s->h[h] || s->n == SETMAX) return;
    s->p[s->n++] = p, s->h[h] = s->n;
}

static int u64_cmp(const void *a, const void *b) { return (*(const u64 *)a > *(const u64 *)b) - (*(const u64 *)a < *(const u64 *)b); }

static int set_list(const PSet *s, P3 *o) {
    static _Thread_local u64 key[SETMAX];
    u32 cap = 16;
    while (s->n > cap * 3 / 4) cap *= 2;
    for (int i = 0; i < s->n; i++) {
        u32 h = ((u32)s->p[i].y + (u32)s->p[i].z * 31u) * 31u + (u32)s->p[i].x;
        key[i] = (u64)(s->p[i].y - MINY) << 40 | (u64)((h ^ h >> 16) & (cap - 1)) << 16 | i;
    }
    qsort(key, s->n, sizeof *key, u64_cmp);
    for (int i = 0; i < s->n; i++) o[i] = s->p[key[i] & 0xffff];
    return s->n;
}

static bool tree_free(int st) { return air(st) || has(tag("replaceable_by_trees"), st); }
static bool log_ok(const N *t, P3 p) { return tree_free(get(p)) || (t->k[0]->op == T_UPWARD && has(t->k[0]->set, get(p))); }
static bool log_free(const N *t, P3 p) { return log_ok(t, p) || has(tag("logs"), get(p)); }

static bool put_log(const N *t, P3 p, int d) {
    if (!log_ok(t, p)) return false;
    int s = pick_must(t->k[2], p);
    set_add(&dc->logs, p), set(p, d < 0 ? s : axis_of(s, d));
    return true;
}

static void put_soil(const N *t, P3 p) {
    int s = pick(t->k[4], p);
    if (s >= 0) set_add(&dc->logs, p), set(p, s);
}

static void put_end(P3 p, int r, bool wide) {
    if (dc->nend < LEN(dc->ends)) dc->ends[dc->nend] = p, dc->endr[dc->nend] = r, dc->endw[dc->nend++] = wide;
}

static bool limb(const N *t, P3 a, P3 b, bool build) {
    if (!build && !memcmp(&a, &b, sizeof a)) return true;
    int d[3] = {b.x - a.x, b.y - a.y, b.z - a.z}, n = MAX(abs(d[0]), MAX(abs(d[1]), abs(d[2])));
    float s[3] = {(float)d[0] / (float)n, (float)d[1] / (float)n, (float)d[2] / (float)n};
    for (int i = 0; i <= n; i++) {
        P3 p = off(a, floorf(.5f + (float)i * s[0]), floorf(.5f + (float)i * s[1]), floorf(.5f + (float)i * s[2]));
        int x = abs(p.x - a.x), z = abs(p.z - a.z);
        if (build) put_log(t, p, !MAX(x, z) ? UP : x == MAX(x, z) ? EAST : SOUTH);
        else if (!log_free(t, p)) return false;
    }
    return true;
}

static void soil4(const N *t, P3 p) {
    p.y--;
    put_soil(t, p), put_soil(t, off(p, 1, 0, 0)), put_soil(t, off(p, 0, 0, 1)), put_soil(t, off(p, 1, 0, 1));
}

static void cherry_branch(const N *t, int h, P3 o, int dir, int start, bool stem) {
    const N *k = t->k[0];
    P3 c = off(o, 0, start, 0);
    int end = h - 1 + val(k->k[3]);
    bool out = stem || end < start;
    P3 e = off(go(o, dir, val(k->k[1]) + out), 0, end, 0);
    for (int i = 0; i < (out ? 2 : 1); i++) c = go(c, dir, 1), put_log(t, c, dir);
    int v = e.y > c.y ? UP : DOWN;
    for (int m; (m = abs(e.x - c.x) + abs(e.y - c.y) + abs(e.z - c.z));) {
        bool up = dfloat() < (float)abs(e.y - c.y) / (float)m;
        c = go(c, up ? v : dir, 1);
        put_log(t, c, up ? -1 : dir);
    }
    put_end(off(e, 0, 1, 0), 0, false);
}

static void put_trunk(const N *t, int h, P3 o) {
    const N *k = t->k[0];
    P3 p = o, low = off(o, 0, -1, 0);
    switch (k->op) {
    case T_STRAIGHT:
        put_soil(t, low);
        for (int i = 0; i < h; i++) put_log(t, off(o, 0, i, 0), -1);
        return put_end(off(o, 0, h, 0), 0, false);
    case T_FORKING: {
        put_soil(t, low);
        int d = FLAT[dint(4)], bend = h - dint(4) - 1, n = 3 - dint(3), at = INT32_MIN;
        for (int i = 0; i < h; i++) {
            if (i >= bend && n > 0) p = go(p, d, 1), n--;
            p.y = o.y + i;
            if (put_log(t, p, -1)) at = p.y + 1;
        }
        if (at != INT32_MIN) put_end((P3){p.x, at, p.z}, 1, false);
        int e = FLAT[dint(4)];
        if (e == d) return;
        p = o, at = INT32_MIN;
        int s = bend - dint(2) - 1;
        n = 1 + dint(3);
        for (int i = s; i < h && n > 0; i++, n--) {
            if (i < 1) continue;
            p = go(p, e, 1), p.y = o.y + i;
            if (put_log(t, p, -1)) at = p.y + 1;
        }
        if (at != INT32_MIN) put_end((P3){p.x, at, p.z}, 0, false);
        return;
    }
    case T_GIANT:
    case T_JUNGLE:
        soil4(t, o);
        for (int i = 0; i < h; i++) {
            static const u8 at[4][2] = {{0, 0}, {1, 0}, {1, 1}, {0, 1}};
            for (int c = 0; c < (i < h - 1 ? 4 : 1); c++) {
                P3 q = off(o, at[c][0], i, at[c][1]);
                if (log_free(t, q)) put_log(t, q, -1);
            }
        }
        put_end(off(o, 0, h, 0), 0, true);
        if (k->op == T_GIANT) return;
        for (int y = h - 2 - dint(4); y > h / 2; y -= 2 + dint(4)) {
            float a = dfloat() * 6.2831855f;
            int x = 0, z = 0;
            for (int i = 0; i < 5; i++) x = 1.5f + mcos(a) * (float)i, z = 1.5f + msin(a) * (float)i, put_log(t, off(o, x, y - 3 + i / 2, z), -1);
            put_end(off(o, x, y, z), -2, false);
        }
        return;
    case T_DARK: {
        soil4(t, o);
        int d = FLAT[dint(4)], bend = h - dint(4), n = 2 - dint(3), y = o.y + h - 1;
        for (int i = 0; i < h; i++) {
            if (i >= bend && n > 0) p = go(p, d, 1), n--;
            p.y = o.y + i;
            if (!air(get(p)) && !(blk[state_blk[get(p)]].flags & F_LEAF)) continue;
            put_log(t, p, -1), put_log(t, off(p, 1, 0, 0), -1), put_log(t, off(p, 0, 0, 1), -1), put_log(t, off(p, 1, 0, 1), -1);
        }
        put_end((P3){p.x, y, p.z}, 0, true);
        for (int x = -1; x <= 2; x++)
            for (int z = -1; z <= 2; z++) {
                if ((x >= 0 && x <= 1 && z >= 0 && z <= 1) || dint(3) > 0) continue;
                int l = dint(3) + 2;
                for (int i = 0; i < l; i++) put_log(t, (P3){o.x + x, y - i - 1, o.z + z}, -1);
                put_end((P3){o.x + x, y, o.z + z}, 0, false);
            }
        return;
    }
    case T_FANCY: {
        int H = h + 2, stem = floor(H * 0.618), per = MIN(1, (int)floor(1.382 + pow(H / 13.0, 2))), limit = o.y + stem, base[256], n = 0;
        put_soil(t, low);
        P3 at[256];
        at[n] = off(o, 0, H - 5, 0), base[n++] = limit;
        for (int y = H - 5; y >= 0; y--) {
            float half = (float)H / 2.0f, d = half - (float)y, r = sqrtf(half * half - d * d);
            if ((float)y < (float)H * .3f) continue;
            if (d == 0) r = half;
            else if (fabsf(d) >= half) r = 0;
            r *= .5f;
            for (int i = 0; i < per; i++) {
                double l = (double)r * ((double)dfloat() + 0.328), a = (double)(dfloat() * 2.0f) * M_PI;
                P3 q = off(o, floor(l * sin(a) + 0.5), y - 1, floor(l * cos(a) + 0.5));
                if (!limb(t, q, off(q, 0, 5, 0), false)) continue;
                int dx = o.x - q.x, dz = o.z - q.z;
                double w = q.y - sqrt(dx * dx + dz * dz) * 0.381;
                P3 b = {o.x, w > limit ? limit : (int)w, o.z};
                if (limb(t, b, q, false) && n < LEN(at)) at[n] = q, base[n++] = b.y;
            }
        }
        limb(t, o, off(o, 0, stem, 0), true);
        for (int i = 0; i < n; i++) {
            P3 b = {o.x, base[i], o.z};
            if (memcmp(&b, at + i, sizeof b) && base[i] - o.y >= H * 0.2) limb(t, b, at[i], true);
        }
        for (int i = 0; i < n; i++)
            if (base[i] - o.y >= H * 0.2) put_end(at[i], 0, false);
        return;
    }
    case T_BENDING: {
        int d = FLAT[dint(4)];
        put_soil(t, low);
        for (int i = 0; i <= h - 1; i++) {
            if (i + 1 >= h - 1 + dint(2)) p = go(p, d, 1);
            if (tree_free(get(p))) put_log(t, p, -1);
            if (i >= k->i[3]) put_end(p, 0, false);
            p.y++;
        }
        int n = val(k->k[0]);
        for (int i = 0; i <= n; i++) {
            if (tree_free(get(p))) put_log(t, p, -1);
            put_end(p, 0, false), p = go(p, d, 1);
        }
        return;
    }
    case T_UPWARD:
        for (int i = 0; i < h; i++) {
            p = off(o, 0, i, 0);
            if (put_log(t, p, -1) && i < h - 1 && dfloat() < k->f[0]) {
                int d = FLAT[dint(4)], l = val(k->k[1]), s = MAX(0, l - val(k->k[1]) - 1), n = val(k->k[0]), y = p.y + s;
                P3 q = p;
                for (int c = s; c < h && n > 0; c++, n--) {
                    if (c < 1) continue;
                    q = go(q, d, 1), q.y = p.y + c, y = q.y;
                    if (put_log(t, q, -1)) y++;
                    put_end(q, 0, false);
                }
                if (y - p.y > 1) put_end((P3){q.x, y, q.z}, 0, false), put_end((P3){q.x, y - 2, q.z}, 0, false);
            }
            if (i == h - 1) put_end(off(o, 0, h, 0), 0, false);
        }
        return;
    case T_CHERRY: {
        put_soil(t, low);
        int a = MAX(0, h - 1 + val(k->k[2])), b = MAX(0, h - 1 + val(k->k[4]));
        b += b >= a;
        int n = val(k->k[0]), top = n == 3 ? h : n >= 2 ? MAX(a, b) + 1 : a + 1;
        for (int i = 0; i < top; i++) put_log(t, off(o, 0, i, 0), -1);
        if (n == 3) put_end(off(o, 0, top, 0), 0, false);
        int d = FLAT[dint(4)];
        cherry_branch(t, h, o, d, a, a < top - 1);
        if (n >= 2) cherry_branch(t, h, o, d ^ 1, b, b < top - 1);
        return;
    }
    case T_POPLAR: {
        put_soil(t, low);
        int fork = h - val(k->k[0]);
        for (int i = 0; i < h; i++) {
            put_log(t, off(o, 0, i, 0), -1);
            int d[6], m = 0;
            dirs_shuffled(d, 63);
            for (int c = 0; c < 6; c++)
                if (d[c] > 1) d[m++] = d[c];
            if (fork - 1 == i)
                for (int c = 0, n = val(k->k[1]); c < n && c < 4; c++) put_log(t, go(off(o, 0, i, 0), d[c], 1), d[c]);
        }
        return put_end(off(o, 0, fork, 0), 0, false);
    }
    }
}

static bool put_leaf(const N *t, P3 p) {
    int o = get(p);
    if (state_is(o, "persistent", "true") || !tree_free(o)) return false;
    int s = pick_must(t->k[3], p);
    s = with(s, "waterlogged", watery(o) && source(o) ? "true" : "false");
    set_add(&dc->leaves, p), set(p, s);
    return true;
}

static bool leaf_skip(const N *l, int x, int y, int z, int r, bool wide) {
    if (l->op == L_DARK && !y && wide && (x == -r || x >= r) && (z == -r || z >= r)) return true;
    x = wide ? MIN(abs(x), abs(x - 1)) : abs(x), z = wide ? MIN(abs(z), abs(z - 1)) : abs(z);
    bool corner = x == r && z == r;
    switch (l->op) {
    case L_BLOB: return corner && (!dint(2) || !y);
    case L_BUSH: return corner && !dint(2);
    case L_SPRUCE:
    case L_PINE: return corner && r > 0;
    case L_ACACIA: return !y ? (x > 1 || z > 1) && x && z : corner && r > 0;
    case L_FANCY: return (x + .5f) * (x + .5f) + (z + .5f) * (z + .5f) > r * r;
    case L_JUNGLE:
    case L_MEGAPINE: return x + z >= 7 || x * x + z * z > r * r;
    case L_DARK: return y == -1 && !wide ? corner : y == 1 && x + z > r * 2 - 2;
    case L_CHERRY:
        if (y == -1 && (x == r || z == r) && dfloat() < l->f[0]) return true;
        if (r > 2) return corner || (x + z > r * 2 - 2 && dfloat() < l->f[1]);
        return corner && dfloat() < l->f[1];
    }
    return false;
}

static void leaf_row(const N *t, P3 p, int r, int y, bool wide) {
    for (int x = -r; x <= r + wide; x++)
        for (int z = -r; z <= r + wide; z++)
            if (!leaf_skip(t->k[1], x, y, z, r, wide)) put_leaf(t, off(p, x, y, z));
}

static bool leaf_hang(const N *t, P3 p, P3 stem, float chance) {
    return abs(p.x - stem.x) + abs(p.y - stem.y) + abs(p.z - stem.z) < 7 && dfloat() <= chance && put_leaf(t, p);
}

static void leaf_row_hanging(const N *t, P3 p, int r, int y, bool wide) {
    leaf_row(t, p, r, y, wide);
    for (int i = 0; i < 4; i++) {
        int d = FLAT[i], w = turn(d);
        P3 c = go(go(off(p, 0, y - 1, 0), w, r + (wide && w & 1)), d, -r);
        for (int k = -r; k < r + wide; k++, c = go(c, d, 1))
            if (set_has(&dc->leaves, off(c, 0, 1, 0)) && leaf_hang(t, c, off(p, 0, -1, 0), t->k[1]->f[2])) leaf_hang(t, off(c, 0, -1, 0), off(p, 0, -1, 0), t->k[1]->f[3]);
    }
}

static bool rhomb(int r, int x, int z, int y, int h, bool flip, int hole) {
    bool cut = flip ? (x > 0 && z > 0) || (x < 0 && z < 0) : (x > 0 && z < 0) || (x < 0 && z > 0), part = h - 1 == y || h - 2 == y;
    return abs(x) + abs(z) <= r * 2 - ((cut ? r - 1 : part ? r + 1 : r) + hole);
}

static void poplar_row(const N *t, P3 p, int r, int y, bool wide, int h, bool flip) {
    for (int x = -r; x <= r + wide; x++)
        for (int z = -r; z <= r + wide; z++) {
            if ((h - 1 == y || h - 2 == y) && (abs(x) == r || abs(z) == r)) continue;
            int hole = dfloat() <= t->k[1]->f[0];
            if (rhomb(r, x, z, y, h, flip, hole)) put_leaf(t, off(p, x, y, z));
        }
}

static void put_foliage(const N *t, P3 at, int extra, bool wide, int h, int radius) {
    const N *l = t->k[1];
    int o = val(l->k[1]), r = radius + extra;
    P3 up = off(at, 0, o, 0);
    switch (l->op) {
    case L_BLOB:
        for (int y = o; y >= o - h; y--) leaf_row(t, at, MAX(r - 1 - y / 2, 0), y, wide);
        break;
    case L_BUSH:
        for (int y = o; y >= o - h; y--) leaf_row(t, at, r - 1 - y, y, wide);
        break;
    case L_FANCY:
        for (int y = o; y >= o - h; y--) leaf_row(t, at, radius + (y != o && y != o - h), y, wide);
        break;
    case L_SPRUCE:
        for (int y = o, c = dint(2), m = 1, z = 0; y >= -h; y--) {
            leaf_row(t, at, c, y, wide);
            if (c >= m) c = z, z = 1, m = MIN(m + 1, r);
            else c++;
        }
        break;
    case L_PINE:
        for (int y = o, c = 0; y >= o - h; y--) {
            leaf_row(t, at, c, y, wide);
            if (c >= 1 && y == o - h + 1) c--;
            else if (c < r) c++;
        }
        break;
    case L_ACACIA: leaf_row(t, up, r, -1 - h, wide), leaf_row(t, up, radius - 1, -h, wide), leaf_row(t, up, r - 1, 0, wide); break;
    case L_JUNGLE: {
        int n = wide ? h : 1 + dint(2);
        for (int y = o; y >= o - n; y--) leaf_row(t, at, r + 1 - y, y, wide);
        break;
    }
    case L_MEGAPINE:
        for (int y = at.y - h + o, last = 0; y <= at.y + o; y++) {
            int d = at.y - y, w = r + (int)floorf((float)d / (float)h * 3.5f);
            leaf_row(t, (P3){at.x, y, at.z}, d > 0 && w == last && !(y & 1) ? w + 1 : w, 0, wide);
            last = w;
        }
        break;
    case L_DARK:
        leaf_row(t, up, radius + 2, -1, wide);
        if (!wide) return leaf_row(t, up, radius + 1, 0, wide);
        leaf_row(t, up, radius + 3, 0, wide), leaf_row(t, up, radius + 2, 1, wide);
        if (dbool()) leaf_row(t, up, radius, 2, wide);
        break;
    case L_SPREAD:
        for (int i = 0; i < l->i[0]; i++) {
            int v[6];
            for (int k = 0; k < 6; k++) v[k] = dint(k / 2 == 1 ? h : radius);
            put_leaf(t, off(at, v[0] - v[1], v[2] - v[3], v[4] - v[5]));
        }
        break;
    case L_CHERRY:
        r--;
        leaf_row(t, up, r - 2, h - 3, wide), leaf_row(t, up, r - 1, h - 4, wide);
        for (int y = h - 5; y >= 0; y--) leaf_row(t, up, r, y, wide);
        leaf_row_hanging(t, up, r, -1, wide), leaf_row_hanging(t, up, r - 1, -2, wide);
        break;
    case L_POPLAR: {
        bool flip = dbool();
        r--;
        poplar_row(t, up, r - 2, h - 1, wide, h, flip), poplar_row(t, up, r - 1, h - 2, wide, h, flip), poplar_row(t, up, r - 1, h - 3, wide, h, flip);
        for (int y = h - 4; y >= 1; y--) poplar_row(t, up, r, y, wide, h, flip);
        for (int x = -r; x <= r + wide; x++)
            for (int z = -r; z <= r + wide; z++) {
                P3 q = off(up, x, h - 4, z);
                if (!rhomb(r, x, z, h - 4, h, flip, 2) || !((!z && r - abs(x) >= 4) || (!x && r - abs(z) >= 4)) || get(q) != pick_must(t->k[3], q)) continue;
                set_add(&dc->leaves, q), set(q, axis_of(pick_must(t->k[2], q), z ? SOUTH : EAST));
            }
        poplar_row(t, up, r - 1, 0, wide, h, flip), poplar_row(t, up, CLAMP(r - 2, 1, 2), -1, wide, h, flip);
        break;
    }
    }
}

static bool root_ok(const N *r, P3 p) { return tree_free(get(p)) || has(r->set, get(p)); }

static bool grow_roots(const N *r, P3 p, int d, P3 o, P3 *v, int *n, int depth) {
    int most = r->i[1], wide = r->i[0], dist = abs(p.x - o.x) + abs(p.y - o.y) + abs(p.z - o.z), c = 0;
    if (depth == most || *n > most) return false;
    P3 low = off(p, 0, -1, 0), side = go(p, d, 1), q[2];
    if (dist > wide - 3 && dist <= wide) {
        q[c++] = low;
        if (dfloat() < r->f[0]) q[c++] = off(side, 0, -1, 0);
    } else if (dist > wide || dfloat() < r->f[0]) q[c++] = low;
    else q[c++] = dbool() ? side : low;
    for (int i = 0; i < c; i++) {
        if (!root_ok(r, q[i])) continue;
        v[(*n)++] = q[i];
        if (!grow_roots(r, q[i], d, o, v, n, depth + 1)) return false;
    }
    return true;
}

static int soaked(P3 p, int s) { return with(s, "waterlogged", watery(get(p)) ? "true" : "false"); }

static bool put_roots(const N *r, P3 p, P3 o) {
    P3 all[128];
    int n = 0;
    for (P3 q = p; q.y < o.y; q.y++)
        if (!root_ok(r, q)) return false;
    all[n++] = off(o, 0, -1, 0);
    for (int i = 0; i < 4; i++) {
        P3 one[24], q = go(o, FLAT[i], 1);
        int m = 0;
        if (!grow_roots(r, q, FLAT[i], o, one, &m, 0)) return false;
        memcpy(all + n, one, m * sizeof *one), n += m, all[n++] = q;
    }
    for (int i = 0; i < n; i++) {
        P3 q = all[i], a = off(q, 0, 1, 0);
        if (has(r->set2, get(q))) {
            set_add(&dc->roots, q), set(q, soaked(q, pick_must(r->k[2], q)));
            continue;
        }
        if (!root_ok(r, q)) continue;
        set_add(&dc->roots, q), set(q, soaked(q, pick_must(r->k[1], q)));
        if (r->k[3] && dfloat() < r->f[1] && empty(a)) set_add(&dc->roots, a), set(a, soaked(a, pick_must(r->k[3], a)));
    }
    return true;
}

static void deco_set(P3 p, int st) { set_add(&dc->extra, p), set(p, st); }
static void put_vine(P3 p, int d) { deco_set(p, with(vine_, SIDE[d], "true")); }
static bool shelf(P3 p) { return is(get(p), shelf_mushroom_); }

static bool shelf_near(P3 p) {
    for (int i = 0; i < 4; i++)
        if (shelf(go(p, FLAT[i], 1))) return true;
    return false;
}

static bool shelf_fits(P3 p) {
    if (!(blk[state_blk[get(p)]].flags & F_REPL) || is(get(p), S_WATER)) return false;
    for (int i = 0; i < 4; i++)
        if (is(get(go(p, FLAT[i], 1)), S_WATER)) return false;
    return true;
}

static void put_shelf(P3 p, int d) { deco_set(p, put_prop(with(shelf_mushroom_, "facing", SIDE[d]), "age", dint(2))); }

static void moss_hanger(P3 p) {
    for (; empty(off(p, 0, -1, 0)) && !(dfloat() < .5f); p.y--) deco_set(p, with(pale_hanging_moss_, "tip", "false"));
    deco_set(p, with(pale_hanging_moss_, "tip", "true"));
}

static int side_pick(int dirs) {
    int n = 0;
    for (int d = dirs; d; d /= 8) n++;
    for (int k = n - 1 - dint(n); k--;) dirs /= 8;
    return dirs % 8 - 1;
}

static void soil_circle(const N *a, P3 p) {
    for (int x = -2; x <= 2; x++)
        for (int z = -2; z <= 2; z++) {
            if (abs(x) == 2 && abs(z) == 2) continue;
            for (int y = 2; y >= -3; y--) {
                P3 q = off(p, x, y, z);
                int s = pick(a->k[0], q);
                if (s >= 0) {
                    deco_set(q, s);
                    break;
                }
                if (!empty(q) && y < 0) break;
            }
        }
}

static void decorate_tree(const N *a) {
    P3 *logs = dc->list[0], *leaves = dc->list[1], *roots = dc->list[2];
    int nl = dc->nlist[0], nf = dc->nlist[1], nr = dc->nlist[2];
    static _Thread_local P3 mix[SETMAX * 2];
    switch (a->op) {
    case A_GROUND:
    case A_LITTER: {
        int n = 0;
        if (!nr || (nl && roots[0].y == logs[0].y)) memcpy(mix, logs, nl * sizeof *mix), n = nl;
        if (nr) memcpy(mix + n, roots, nr * sizeof *mix), n += nr;
        if (!n) return;
        int y = mix[0].y;
        if (a->op == A_GROUND) {
            for (int i = 0; i < n; i++) {
                P3 p = mix[i];
                if (p.y != y) continue;
                soil_circle(a, off(p, -1, 0, -1)), soil_circle(a, off(p, 2, 0, -1)), soil_circle(a, off(p, -1, 0, 2)), soil_circle(a, off(p, 2, 0, 2));
                for (int k = 0; k < 5; k++) {
                    int v = dint(64), x = v % 8, z = v / 8;
                    if (!x || x == 7 || !z || z == 7) soil_circle(a, off(p, x - 3, 0, z - 3));
                }
            }
            return;
        }
        int lo[2] = {mix[0].x, mix[0].z}, hi[2] = {mix[0].x, mix[0].z}, r = a->i[2], h = a->i[3];
        for (int i = 0; i < n; i++)
            if (mix[i].y == y) lo[0] = MIN(lo[0], mix[i].x), hi[0] = MAX(hi[0], mix[i].x), lo[1] = MIN(lo[1], mix[i].z), hi[1] = MAX(hi[1], mix[i].z);
        for (int i = 0; i < a->i[1]; i++) {
            int x = drange(lo[0] - r, hi[0] + r), v = drange(y - h, y + h), z = drange(lo[1] - r, hi[1] + r);
            P3 p = {x, v + 1, z};
            int s = get(p), b = get(off(p, 0, -1, 0));
            if ((air(s) || is(s, vine_)) && (phys(b), model.solid[b]) && top_at(H_NOLEAF, x, z) <= p.y) deco_set(p, pick_must(a->k[0], p));
        }
        return;
    }
    case A_LEAVES: {
        static _Thread_local PSet used;
        set_clear(&used);
        memcpy(mix, leaves, nf * sizeof *mix), shuffle(mix, nf);
        for (int i = 0; i < nf; i++) {
            int d = side_pick(a->i[0]);
            P3 p = go(mix[i], d, 1);
            if (set_has(&used, p) || dfloat() >= a->f[0]) continue;
            bool ok = true;
            for (int k = 1; ok && k <= a->i[3]; k++) ok = empty(go(mix[i], d, k));
            if (!ok) continue;
            for (int x = -a->i[1]; x <= a->i[1]; x++)
                for (int y = -a->i[2]; y <= a->i[2]; y++)
                    for (int z = -a->i[1]; z <= a->i[1]; z++) set_add(&used, off(p, x, y, z));
            deco_set(p, pick_must(a->k[0], p));
        }
        return;
    }
    case A_LOGS:
        memcpy(mix, logs, nl * sizeof *mix), shuffle(mix, nl);
        for (int i = 0; i < nl; i++) {
            P3 p = go(mix[i], side_pick(a->i[0]), 1);
            if (dfloat() <= a->f[0] && empty(p)) deco_set(p, pick_must(a->k[0], p));
        }
        return;
    case A_BEES: {
        if (!nl || dfloat() >= a->f[0]) return;
        int y = nf ? MAX(leaves[0].y - 1, logs[0].y + 1) : MIN(logs[0].y + 1 + dint(3), logs[nl - 1].y), n = 0;
        for (int i = 0; i < nl; i++)
            for (int k = 1; logs[i].y == y && k < 4; k++) mix[n++] = go(logs[i], FLAT[k], 1);
        if (n) shuffle(mix, n);
        for (int i = 0; i < n; i++)
            if (empty(mix[i]) && empty(go(mix[i], SOUTH, 1))) {
                deco_set(mix[i], with(bee_nest_, "facing", "south"));
                for (int k = 2 + dint(2); k--;) dint(599);
                break;
            }
        return;
    }
    case A_COCOA:
        if (dfloat() >= a->f[0]) return;
        for (int i = 0; i < nl && logs[i].y - logs[0].y <= 2; i++)
            for (int k = 0; k < 4; k++) {
                if (dfloat() > .25f) continue;
                P3 p = go(logs[i], FLAT[k] ^ 1, 1);
                if (empty(p)) deco_set(p, with(put_prop(cocoa_, "age", dint(3)), "facing", SIDE[FLAT[k]]));
            }
        return;
    case A_HEART:
        if (!nl || dfloat() >= a->f[0]) return;
        memcpy(mix, logs, nl * sizeof *mix), shuffle(mix, nl);
        for (int i = 0; i < nl; i++) {
            bool in = true;
            for (int d = 0; in && d < 6; d++) in = has(tag("logs"), get(go(mix[i], d, 1)));
            if (!in) continue;
            deco_set(mix[i], with(with(creaking_heart_, "creaking_heart_state", "dormant"), "natural", "true"));
            break;
        }
        return;
    case A_LEAFVINE:
        for (int i = 0; i < nf; i++)
            for (int k = 0; k < 4; k++) {
                static const u8 d[4] = {WEST, EAST, NORTH, SOUTH};
                P3 p = go(leaves[i], d[k], 1);
                if (dfloat() >= a->f[0] || !empty(p)) continue;
                put_vine(p, d[k] ^ 1);
                for (int c = 4; p.y--, c > 0 && empty(p); c--) put_vine(p, d[k] ^ 1);
            }
        return;
    case A_TRUNKVINE:
        for (int i = 0; i < nl; i++)
            for (int k = 0; k < 4; k++) {
                static const u8 d[4] = {WEST, EAST, NORTH, SOUTH};
                P3 p = go(logs[i], d[k], 1);
                if (dint(3) > 0 && empty(p)) put_vine(p, d[k] ^ 1);
            }
        return;
    case A_MOSS: {
        if (!nl) return;
        memcpy(mix, logs, nl * sizeof *mix), shuffle(mix, nl);
        P3 low = mix[0];
        for (int i = 1; i < nl; i++)
            if (mix[i].y < low.y) low = mix[i];
        if (dfloat() < a->f[2]) place(a->k[1], off(low, 0, 1, 0));
        for (int i = 0; i < nl + nf; i++) {
            P3 p = off(i < nl ? logs[i] : leaves[i - nl], 0, -1, 0);
            if (dfloat() < a->f[i < nl] && empty(p)) moss_hanger(p);
        }
        return;
    }
    case A_SHELF:
        if (dfloat() >= a->f[0] || !nl) return;
        if (logs[0].y == logs[nl - 1].y) {
            bool x = logs[0].x != logs[nl - 1].x;
            for (int i = 0; i < nl; i++)
                for (int k = 0; k < 2; k++) {
                    int d = (x ? NORTH : EAST) ^ k;
                    if (dfloat() > .25f) continue;
                    P3 p = go(logs[i], d, 1);
                    if (shelf_fits(p) && !shelf_near(p) && !shelf_near(logs[i])) put_shelf(p, d);
                }
            return;
        }
        int d = FLAT[dint(4)], two[2] = {d, turn(d)};
        for (int i = 0; i < nl; i++)
            for (int k = 0; logs[i].y - logs[0].y >= 1 && logs[i].y - logs[0].y <= 4 && k < 2; k++) {
                P3 p = go(logs[i], two[k], 1);
                if (dfloat() > .25f || !shelf_fits(p) || shelf(off(p, 0, -1, 0))) continue;
                put_shelf(p, two[k]);
                break;
            }
    }
}

static void run_decorators(const N *a) {
    dc->nlist[0] = set_list(&dc->logs, dc->list[0]), dc->nlist[1] = set_list(&dc->leaves, dc->list[1]), dc->nlist[2] = set_list(&dc->roots, dc->list[2]);
    for (; a; a = a->next) decorate_tree(a);
}

static void sets_clear(void) { set_clear(&dc->logs), set_clear(&dc->leaves), set_clear(&dc->roots), set_clear(&dc->extra); }

static bool tree(const N *t, P3 p) {
    const N *k = t->k[0], *l = t->k[1], *z = t->k[5];
    sets_clear(), dc->nend = 0;
    int h = k->i[0] + dint(k->i[1] + 1);
    h += dint(k->i[2] + 1);
    int fh = l->op == L_ACACIA ? 0 : l->op == L_DARK ? 4 : l->op == L_SPRUCE ? MAX(4, h - val(l->k[2])) : val(l->k[2]), r = val(l->k[0]);
    if (l->op == L_PINE) r += dint(MAX(h - fh + 1, 1));
    P3 o = t->k[6] ? off(p, 0, val(t->k[6]->k[0]), 0) : p;
    if (MIN(p.y, o.y) < MINY + 1 || MAX(p.y, o.y) + h + 1 > MINY + HEIGHT) return false;
    int most = h;
    for (int y = 0; y <= h + 1 && most == h; y++) {
        int s = y < z->i[0] ? z->i[2] : !z->op || y >= h - z->i[1] ? z->i[4] : z->i[3];
        for (int x = -s; x <= s && most == h; x++)
            for (int w = -s; w <= s; w++) {
                P3 q = off(o, x, y, w);
                if (log_free(t, q) && (t->i[0] || !is(get(q), vine_))) continue;
                most = y - 2;
                break;
            }
    }
    if (most < h && most < t->i[1]) return false;
    if (t->k[6] && !put_roots(t->k[6], p, o)) return false;
    put_trunk(t, most, o);
    for (int i = 0; i < dc->nend; i++) put_foliage(t, dc->ends[i], dc->endr[i], dc->endw[i], fh, r);
    if (!dc->logs.n && !dc->leaves.n) return false;
    if (t->kid) run_decorators(t->kid);
    static _Thread_local P3 q[2][SETMAX];
    int n = dc->logs.n;
    memcpy(q[0], dc->logs.p, n * sizeof **q);
    for (int d = 1, c = 0; d < 7 && n; d++, c ^= 1) {
        int m = 0;
        for (int i = 0; i < n; i++)
            for (int e = 0; e < 6; e++) {
                P3 a = go(q[c][i], e, 1);
                int s = get(a);
                const Blk *b = blk + state_blk[s];
                if (!(b->flags & F_LEAF) || state_val(b, s, 0) + 1 <= d) continue;
                set(a, put_prop(s, "distance", d - 1));
                if (m < SETMAX) q[!c][m++] = a;
            }
        n = m;
    }
    return true;
}

static P3 put_fallen(const N *t, P3 p, int d) {
    int s = pick_must(t->k[0], p);
    set(p, d < 0 ? s : axis_of(s, d)), set_add(&dc->logs, p);
    return p;
}

static bool on_ground(P3 p) { return sturdy(get(off(p, 0, -1, 0)), UP); }

static void fallen(const N *t, P3 o) {
    sets_clear(), put_fallen(t, o, -1);
    if (t->k[2]) run_decorators(t->k[2]);
    int d = FLAT[dint(4)], n = val(t->k[1]) - 2, gap = 0;
    P3 p = off(go(o, d, 2 + dint(2)), 0, 1, 0);
    for (int i = 0; i < 6 && !(tree_free(get(p)) && on_ground(p)); i++) p.y--;
    for (int i = 0; i < n; i++) {
        P3 q = go(p, d, i);
        if (!tree_free(get(q))) return;
        gap = on_ground(q) ? 0 : gap + 1;
        if (gap > 2) return;
    }
    sets_clear();
    for (int i = 0; i < n; i++) put_fallen(t, go(p, d, i), d);
    if (t->k[3]) run_decorators(t->k[3]);
}

static int face_dirs(int *o, int mask, int skip) {
    static const u8 order[6] = {UP, DOWN, NORTH, EAST, SOUTH, WEST};
    int n = 0;
    for (int i = 0; i < 6; i++)
        if (mask >> order[i] & 1 && order[i] != skip) o[n++] = order[i];
    for (int i = n; i > 1; i--) {
        int k = dint(i), t = o[i - 1];
        o[i - 1] = o[k], o[k] = t;
    }
    return n;
}

static int face_state(int block, P3 p, int d) {
    int s = get(p);
    if ((is(s, block) && state_is(s, SIDE[d], "true")) || !attach(get(go(p, d, 1)), d ^ 1)) return -1;
    return with(is(s, block) ? s : with(block, "waterlogged", watery(s) && source(s) ? "true" : "false"), SIDE[d], "true");
}

static bool face_grow(const N *f, P3 p, const int *d, int n) {
    for (int i = 0; i < n; i++) {
        if (!has(f->set, get(go(p, d[i], 1)))) continue;
        int s = face_state(f->i[0], p, d[i]);
        if (s < 0) return false;
        set(p, s);
        if (dfloat() >= f->f[0]) return true;
        int e[6], m = dirs_shuffled(e, 63);
        for (int k = 0; k < m; k++) {
            if (e[k] >> 1 == d[i] >> 1 || state_is(s, SIDE[e[k]], "true")) continue;
            P3 at[3] = {p, go(p, e[k], 1), go(go(p, e[k], 1), d[i], 1)};
            int face[3] = {e[k], d[i], e[k] ^ 1};
            for (int t = 0; t < 3; t++) {
                int o = get(at[t]), v;
                if (!(air(o) || is(o, f->i[0]) || (is(o, S_WATER) && source(o))) || (v = face_state(f->i[0], at[t], face[t])) < 0) continue;
                return set(at[t], v), true;
            }
        }
        return true;
    }
    return false;
}

static int carpet_sides(int s, P3 p) {
    bool base = state_is(s, "base", "true");
    int up = get(off(p, 0, 1, 0)), dn = get(off(p, 0, -1, 0));
    for (int i = 0; i < 4; i++) {
        const char *k = SIDE[FLAT[i]], *v = attach(get(go(p, FLAT[i], 1)), FLAT[i] ^ 1) ? "low" : "none";
        if (*v == 'l' && is(up, s) && !state_is(up, k, "none") && !state_is(up, "base", "true")) v = "tall";
        if (*v == 'l' && !base && is(dn, s) && state_is(dn, k, "none")) v = "none";
        s = with(s, k, v);
    }
    return s;
}

static void put_carpet(P3 p) {
    P3 up = off(p, 0, 1, 0);
    set(p, carpet_sides(pale_moss_carpet_, p));
    int o = get(up);
    if (is(o, pale_moss_carpet_) ? state_is(o, "base", "true") : !(air(o) || blk[state_blk[o]].flags & F_REPL)) return;
    int s = carpet_sides(with(pale_moss_carpet_, "base", "false"), up);
    u32 r = mix13((u64)p.x << 40 ^ (u64)(u32)p.z << 12 ^ p.y ^ W.seed);
    bool any = false;
    for (int i = 0; i < 4; i++) {
        if (r >> i & 1) s = with(s, SIDE[FLAT[i]], "none");
        any |= !state_is(s, SIDE[FLAT[i]], "none");
    }
    if (any && s != o) set(up, s), set(p, carpet_sides(get(p), p));
}

static bool put_block(const N *f, P3 p) {
    int s = pick(f->k[0], p);
    if (s < 0 || !survives(s, p)) return false;
    int g = grows[state_blk[s]];
    if (is(s, pale_moss_carpet_)) return put_carpet(p), true;
    if (g != G_DOUBLE && g != G_TALLSEA && g != G_SMALLDRIP) return set(p, s), true;
    P3 up = off(p, 0, 1, 0);
    int a = get(up);
    if (!air(a) && !((phys(s) & (PH_WATER | PH_FLUID | PH_SOURCE)) == (phys(a) & (PH_WATER | PH_FLUID | PH_SOURCE)) && blk[state_blk[a]].flags & F_REPL)) return false;
    set(p, with(soaked(p, s), "half", "lower")), set(up, with(soaked(up, s), "half", "upper"));
    return true;
}

static bool column(const N *f, P3 p) {
    int h[16], n = 0, all = 0, at = 0;
    for (const N *l = f->kid; l; l = l->next) all += h[n++] = val(l->k[0]);
    if (!all) return false;
    while (at < all && test(f->k[0], go(p, f->i[0], at + 1))) at++;
    for (int i = f->i[1] ? 0 : n - 1, cut = all - at; cut > 0 && i >= 0 && i < n; i += f->i[1] ? 1 : -1) {
        int m = MIN(h[i], cut);
        cut -= m, h[i] -= m;
    }
    n = 0;
    for (const N *l = f->kid; l; l = l->next, n++)
        for (int i = 0; i < h[n]; i++, p = go(p, f->i[0], 1)) set(p, pick_must(l->k[1], p));
    return true;
}

static bool ore(const N *f, P3 p) {
    enum { MAX = 64, SIDE_MAX = 32 };
    int size = f->i[0], n = 0;
    float a = dfloat() * 3.1415927f, r = (float)size / 8.0f;
    int pad = ceilf((((float)size / 16.0f) * 2.0f + 1.0f) / 2.0f), wide = 2 * ((int)ceilf(r) + pad);
    double sx = sin((double)a) * (double)r, sz = cos((double)a) * (double)r, y0 = p.y + dint(3) - 2, y1 = p.y + dint(3) - 2, v[MAX][4], most = 0;
    int bx = p.x - (int)ceilf(r) - pad, by = p.y - 2 - pad, bz = p.z - (int)ceilf(r) - pad;
    if (size > MAX || wide > SIDE_MAX) die("ore vein is too large");
    bool any = false;
    for (int z = 0; !any && z < wide; z++)
        for (int x = 0; !any && x < wide; x++) any = by <= top_at(H_FLOOR_WG, bx + x, bz + z);
    if (!any) return false;
    for (int i = 0; i < size; i++) {
        float t = (float)i / (float)size;
        double w = ddouble() * size / 16.0;
        v[i][0] = p.x + sx + (double)t * ((p.x - sx) - (p.x + sx)), v[i][1] = y0 + (double)t * (y1 - y0), v[i][2] = p.z + sz + (double)t * ((p.z - sz) - (p.z + sz));
        v[i][3] = ((double)(msin(3.1415927f * t) + 1.0f) * w + 1) / 2, most = fmax(most, v[i][3]);
    }
    double dx = (p.x - sx) - (p.x + sx), dz = (p.z - sz) - (p.z + sz), dy = y1 - y0, step = sqrt(dx * dx + dy * dy + dz * dz) / size;
    for (int i = 0; i < size - 1; i++)
        for (int k = i + 1; v[i][3] > 0 && k < size; k++) {
            if (v[k][3] <= 0) continue;
            double l = (k - i) * step, d = v[i][3] - v[k][3];
            if (d * d > l * l) {
                if (d > 0) v[k][3] = -1;
                else {
                    v[i][3] = -1;
                    break;
                }
            }
            if (l > most) break;
        }
    int lo[SIDE_MAX][SIDE_MAX], hi[SIDE_MAX][SIDE_MAX];
    for (int x = 0; x < wide; x++)
        for (int z = 0; z < wide; z++) lo[x][z] = INT32_MAX, hi[x][z] = INT32_MIN;
    for (int i = 0; i < size; i++) {
        double w = v[i][3], x = v[i][0], y = v[i][1], z = v[i][2];
        if (w < 0) continue;
        int x0 = MAX((int)floor(x - w), bx), z0 = MAX((int)floor(z - w), bz), x1 = CLAMP((int)floor(x + w), x0, bx + wide - 1), z1 = CLAMP((int)floor(z + w), z0, bz + wide - 1);
        for (int cx = x0; cx <= x1; cx++) {
            double ex = cx + 0.5 - x, left = w * w - ex * ex;
            for (int cz = z0; left > 0 && cz <= z1; cz++) {
                double ez = cz + 0.5 - z, q = left - ez * ez;
                if (q <= 0) continue;
                q = sqrt(q);
                int a0 = MAX((int)floor(y - 0.5 - q) + 1, MINY), a1 = MIN((int)ceil(y - 0.5 + q) - 1, MINY + HEIGHT - 1);
                if (a0 <= a1) lo[cx - bx][cz - bz] = MIN(lo[cx - bx][cz - bz], a0), hi[cx - bx][cz - bz] = MAX(hi[cx - bx][cz - bz], a1);
            }
        }
    }
    for (int x = 0; x < wide; x++)
        for (int z = 0; z < wide; z++)
            for (int y = lo[x][z]; lo[x][z] != INT32_MAX && y <= hi[x][z]; y++) {
                P3 q = {bx + x, y, bz + z};
                if (!inside(q)) continue;
                for (const N *t = f->kid; t; t = t->next) {
                    if (!test(t->k[0], q)) continue;
                    bool ok = f->f[0] <= 0 || (f->f[0] < 1 && dfloat() >= f->f[0]);
                    for (int d = 0, bad = 0; !ok && !bad; d++)
                        if (d == 6) ok = true;
                        else bad = empty(go(q, d, 1));
                    if (ok) set(q, t->i[0]), n++;
                    break;
                }
            }
    return n;
}

static bool mushroom(const N *f, P3 p) {
    int h = dint(3) + 4, r = f->i[0];
    if (!dint(12)) h *= 2;
    if (p.y < MINY + 1 || p.y + h + 1 > MINY + HEIGHT - 1 || !test(f->k[2], off(p, 0, -1, 0))) return false;
    for (int y = 0; y <= h; y++) {
        int w = f->op == E_BROWN && y > 3 ? r : 0;
        for (int x = -w; x <= w; x++)
            for (int z = -w; z <= w; z++) {
                int s = get(off(p, x, y, z));
                if (!air(s) && !(blk[state_blk[s]].flags & F_LEAF)) return false;
            }
    }
#define GROW(at, st) do { P3 q_ = at; int s_ = st; if (empty(q_) || has(tag("replaceable_by_mushrooms"), get(q_))) set(q_, s_); } while (0)
#define SIDES(s, u, w, e, n, z) with(with(with(with(with(s, "up", u ? "true" : "false"), "west", w ? "true" : "false"), "east", e ? "true" : "false"), "north", n ? "true" : "false"), "south", z ? "true" : "false")
    for (int y = f->op == E_BROWN ? h : h - 3; y <= h; y++) {
        int w = f->op == E_BROWN || y < h ? r : r - 1, in = r - 2;
        for (int x = -w; x <= w; x++)
            for (int z = -w; z <= w; z++) {
                bool ex = abs(x) == w, ez = abs(z) == w;
                int c = pick_must(f->k[0], p);
                if (f->op == E_BROWN) {
                    if (ex && ez) continue;
                    c = SIDES(c, true, (x == -w || (ez && x == 1 - w)), (x == w || (ez && x == w - 1)), (z == -w || (ex && z == 1 - w)), (z == w || (ex && z == w - 1)));
                } else {
                    if (y < h && ex == ez) continue;
                    c = SIDES(c, (y >= h - 1), (x < -in), (x > in), (z < -in), (z > in));
                }
                GROW(off(p, x, y, z), c);
            }
    }
    for (int y = 0; y < h; y++) GROW(off(p, 0, y, 0), pick_must(f->k[1], p));
    return true;
}

static int hash_order(P3 *p, int n) {
    P3 t[1024];
    u64 key[1024];
    u32 cap = 16;
    while (n > cap * 3 / 4) cap *= 2;
    for (int i = 0; i < n; i++) {
        u32 h = ((u32)p[i].y + (u32)p[i].z * 31u) * 31u + (u32)p[i].x;
        key[i] = (u64)((h ^ h >> 16) & (cap - 1)) << 16 | i, t[i] = p[i];
    }
    qsort(key, n, sizeof *key, u64_cmp);
    for (int i = 0; i < n; i++) p[i] = t[key[i] & 0xffff];
    return n;
}

static bool patch(const N *f, P3 p) {
    P3 v[1024], w[1024];
    int rx = val(f->k[3]) + 1, rz = val(f->k[3]) + 1, d = f->i[1], n = 0;
    for (int x = -rx; x <= rx; x++)
        for (int z = -rz; z <= rz; z++) {
            bool ex = abs(x) == rx, ez = abs(z) == rz;
            if ((ex && ez) || ((ex || ez) && (f->f[1] == 0 || dfloat() > f->f[1]))) continue;
            P3 q = off(p, x, 0, z);
            for (int i = 0; empty(q) && i < f->i[2]; i++) q = go(q, d, 1);
            for (int i = 0; !empty(q) && i < f->i[2]; i++) q = go(q, d ^ 1, 1);
            P3 g = go(q, d, 1), top = g;
            if (!empty(q) || !sturdy(get(g), d ^ 1)) continue;
            int deep = val(f->k[2]);
            bool ok = true;
            if (f->f[0] > 0 && dfloat() < f->f[0]) deep++;
            for (int i = 0; i < deep; i++) {
                int s = pick_must(f->k[0], g), o = get(g);
                if (is(s, o)) continue;
                if (!has(f->set, o)) {
                    ok = i;
                    break;
                }
                set(g, s), g = go(g, d, 1);
            }
            if (ok && n < LEN(v)) v[n++] = top;
        }
    hash_order(v, n);
    if (f->i[0]) {
        int m = 0;
        for (int i = 0; i < n; i++) {
            bool out = false;
            for (int k = 0; k < 5 && !out; k++) {
                int e = k < 4 ? FLAT[k] : DOWN;
                out = !sturdy(get(go(v[i], e, 1)), e ^ 1);
            }
            if (!out) w[m++] = v[i];
        }
        n = hash_order(w, m), memcpy(v, w, n * sizeof *v);
        for (int i = 0; i < n; i++) set(v[i], S_WATER);
    }
    for (int i = 0; i < n; i++) {
        if (!(f->f[2] > 0 && dfloat() < f->f[2])) continue;
        P3 q = go(f->i[0] ? off(v[i], 0, -1, 0) : v[i], d ^ 1, 1);
        if (put_feature(f->k[1], q) && f->i[0]) set(v[i], with(get(v[i]), "waterlogged", "true"));
    }
    return n;
}

static bool spike(const N *f, P3 p) {
#define ICY(q) do { P3 i_ = q; if (empty(i_) || test(f->k[1], i_)) set(i_, f->i[0]); } while (0)
    while (empty(p) && p.y > MINY + 2) p.y--;
    if (!test(f->k[0], p)) return false;
    p.y += dint(4);
    int h = dint(4) + 7, w = h / 4 + dint(2);
    if (w > 1 && !dint(60)) p.y += 10 + dint(30);
    for (int y = 0; y < h; y++) {
        float r = (1.0f - (float)y / (float)h) * (float)w;
        int c = ceilf(r);
        for (int x = -c; x <= c; x++)
            for (int z = -c; z <= c; z++) {
                float a = abs(x) - .25f, b = abs(z) - .25f;
                if (((x || z) && a * a + b * b > r * r) || ((abs(x) == c || abs(z) == c) && dfloat() > .75f)) continue;
                ICY(off(p, x, y, z));
                if (y && c > 1) ICY(off(p, x, -y, z));
            }
    }
    w = CLAMP(w - 1, 0, 1);
    for (int x = -w; x <= w; x++)
        for (int z = -w; z <= w; z++) {
            P3 q = off(p, x, -1, z);
            for (int n = abs(x) == 1 && abs(z) == 1 ? dint(5) : 50; q.y > 50 && (empty(q) || test(f->k[1], q) || get(q) == f->i[0]);) {
                set(q, f->i[0]), q.y--;
                if (--n <= 0) q.y -= dint(5) + 1, n = dint(5);
            }
        }
    return true;
}

static bool lake(const N *f, P3 p) {
    static _Thread_local bool m[18][18][10];
    if (p.y <= MINY + 4) return false;
    p = off(p, -8, -4, -8);
    memset(m, 0, sizeof m);
    for (int n = dint(4) + 4; n--;) {
        double w = ddouble() * 6 + 3, h = ddouble() * 4 + 2, l = ddouble() * 6 + 3, a = ddouble() * (16 - w - 2) + 1 + w / 2, b = ddouble() * (8 - h - 4) + 2 + h / 2, c = ddouble() * (16 - l - 2) + 1 + l / 2;
        for (int x = 1; x < 15; x++)
            for (int z = 1; z < 15; z++)
                for (int y = 1; y < 7; y++) {
                    double dx = (x - a) / (w / 2), dy = (y - b) / (h / 2), dz = (z - c) / (l / 2);
                    if (dx * dx + dy * dy + dz * dz < 1) m[x + 1][z + 1][y + 1] = true;
                }
    }
#define EDGE(x, z, y) (!m[x + 1][z + 1][y + 1] && (m[x + 2][z + 1][y + 1] || m[x][z + 1][y + 1] || m[x + 1][z + 2][y + 1] || m[x + 1][z][y + 1] || m[x + 1][z + 1][y + 2] || m[x + 1][z + 1][y]))
#define EACH for (int x = 0; x < 16; x++) for (int z = 0; z < 16; z++) for (int y = 0; y < 8; y++)
    int fl = pick_must(f->k[0], p);
    EACH {
        if (!EDGE(x, z, y)) continue;
        P3 q = off(p, x, y, z);
        int s = get(q);
        if ((y >= 4 && blk[state_blk[s]].flags & (F_WATER | F_LAVA)) || (y < 4 && !solid(s) && s != fl) || !test(f->k[2], q)) return false;
    }
    EACH if (m[x + 1][z + 1][y + 1] && test(f->k[3], off(p, x, y, z))) set(off(p, x, y, z), y < 4 ? fl : cave_air_);
    int edge = pick_must(f->k[1], p);
    if (!air(edge)) EACH {
        P3 q = off(p, x, y, z);
        if (EDGE(x, z, y) && (y < 4 || dint(2)) && solid(get(q)) && test(f->k[4], q)) set(q, edge);
    }
    if (is(fl, S_WATER))
        for (int x = 0; x < 16; x++)
            for (int z = 0; z < 16; z++) {
                P3 q = off(p, x, 4, z);
                if (freezes(q, q) && test(f->k[3], q)) set(q, ice_);
            }
    return true;
}

static bool room(P3 p) {
    const u64 *keep = tag("features_cannot_replace");
    int w = dint(2) + 2, l = dint(2) + 2, open = 0;
    for (int x = -w - 1; x <= w + 1; x++)
        for (int y = -1; y <= 4; y++)
            for (int z = -l - 1; z <= l + 1; z++) {
                P3 q = off(p, x, y, z);
                if ((y == -1 || y == 4) && !solid(get(q))) return false;
                open += !y && (abs(x) == w + 1 || abs(z) == l + 1) && empty(q) && empty(off(q, 0, 1, 0));
            }
    if (open < 1 || open > 5) return false;
#define SAFE(q, st) do { P3 r_ = q; int v_ = st; if (!has(keep, get(r_))) set(r_, v_); } while (0)
    for (int x = -w - 1; x <= w + 1; x++)
        for (int y = 3; y >= -1; y--)
            for (int z = -l - 1; z <= l + 1; z++) {
                P3 q = off(p, x, y, z);
                int s = get(q);
                if (abs(x) == w + 1 || y == -1 || abs(z) == l + 1) {
                    if (q.y >= MINY && !solid(get(off(q, 0, -1, 0)))) set(q, cave_air_);
                    else if (solid(s) && !is(s, chest_)) SAFE(q, y == -1 && dint(4) ? mossy_cobblestone_ : cobblestone_);
                } else if (!is(s, chest_) && !is(s, spawner_)) SAFE(q, cave_air_);
            }
    for (int i = 0; i < 2; i++)
        for (int k = 0; k < 3; k++) {
            int x = dint(w * 2 + 1) - w, z = dint(l * 2 + 1) - l, n = 0, wall = 0;
            P3 q = off(p, x, 0, z);
            if (!empty(q)) continue;
            for (int d = 0; d < 4; d++)
                if (solid(get(go(q, FLAT[d], 1)))) n++, wall = FLAT[d];
            if (n != 1) continue;
            SAFE(q, with(chest_, "facing", SIDE[wall ^ 1]));
            dlong();
            break;
        }
    SAFE(p, spawner_);
    dint(4);
    return true;
}

static bool geode(const N *f, P3 p) {
    const N *g = f->k[6], *c = g->k[0];
    const u64 *keep = f->set;
    P3 pt[8], crack[3], bud[4096];
    int n = MIN(val(g->k[1]), (int)LEN(pt)), add[8], bad = 0, nc = 0, nb = 0;
    double wide = (double)n / f->k[5]->i[1], fill = 1 / sqrt(g->d[0]), in = 1 / sqrt(g->d[1] + wide), mid = 1 / sqrt(g->d[2] + wide), out = 1 / sqrt(c->d[0] + wide);
    double split = 1 / sqrt(c->d[2] + ddouble() / 2 + (n > 3 ? wide : 0));
    bool cut = (double)dfloat() < c->d[1];
    for (int i = 0; i < n; i++) {
        int x = val(f->k[5]), y = val(f->k[5]), z = val(f->k[5]);
        pt[i] = off(p, x, y, z);
        int s = get(pt[i]);
        if ((air(s) || has(f->set2, s)) && ++bad > f->i[0]) return false;
        add[i] = val(g->k[2]);
    }
    if (cut) {
        int s = dint(4), o = n * 2 + 1;
        for (; nc < 3; nc++) crack[nc] = off(p, s == 0 || s == 2 ? o : 0, (int[]){7, 5, 1}[nc], s == 1 || s == 2 ? o : 0);
    }
#define DIST(a, b, e) (1 / sqrt((double)((a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)) + (e)))
    for (int z = g->i[2]; z <= g->i[3]; z++)
        for (int y = g->i[2]; y <= g->i[3]; y++)
            for (int x = g->i[2]; x <= g->i[3]; x++) {
                P3 q = off(p, x, y, z);
                double w = (double)noise(f->ns, q.x, q.y, q.z) * f->d[0], s = 0, t = 0;
                for (int i = 0; i < n; i++) s += DIST(q, pt[i], add[i]) + w;
                if (s < out) continue;
                for (int i = 0; i < nc; i++) t += DIST(q, crack[i], g->i[1]) + w;
                if (s >= fill) SAFE(q, pick_must(f->k[0], q));
                else if (cut && t >= split) SAFE(q, S_AIR);
                else if (s >= in) {
                    bool alt = (double)dfloat() < (double)g->f[0];
                    SAFE(q, pick_must(f->k[alt ? 2 : 1], q));
                    if ((!g->i[0] || alt) && (double)dfloat() < (double)g->f[1] && nb < LEN(bud)) bud[nb++] = q;
                } else SAFE(q, pick_must(f->k[s >= mid ? 3 : 4], q));
            }
    for (int i = 0; i < nb; i++) {
        int s = nth(f->kid, dint(f->i[1]))->i[0];
        for (int d = 0; d < 6; d++) {
            P3 q = go(bud[i], d, 1);
            int o = get(q);
            if (!air(o) && !(is(o, S_WATER) && source(o))) continue;
            SAFE(q, with(with(s, "facing", SIDE[d]), "waterlogged", air(o) ? "false" : "true"));
            break;
        }
    }
    return true;
}

static bool roots_system(const N *f, P3 p) {
    if (!empty(p)) return false;
    P3 q = p;
    for (int i = 0; i < f->i[0]; i++) {
        q.y++;
        if (top_at(H_WORLD, q.x, q.z) < q.y) break;
        bool ok = test(f->k[0], q);
        for (int k = 1; ok && k <= f->i[1]; k++) {
            int s = get(off(q, 0, k, 0));
            ok = air(s) || (k + 1 <= f->i[2] && watery(s));
        }
        for (int k = 0; ok && f->i[3] > 0 && k < 4; k++) {
            P3 a = go(q, FLAT[k], f->i[3]);
            ok = !empty(off(a, 0, -f->i[4], 0)) && empty(off(a, 0, f->i[4], 0));
        }
        if (!ok) continue;
        int b = get(off(q, 0, -1, 0));
        if (is(b, S_LAVA) || !solid(b)) break;
        if (!put_feature(f->k[1], q)) continue;
        for (int y = p.y; y < p.y + i; y++)
            for (int k = 0; k < f->i[5]; k++) {
                int r = f->i[6], x = dint(r), z;
                x -= dint(r), z = dint(r), z -= dint(r);
                P3 a = {p.x + x, y, p.z + z};
                if (has(f->set, get(a))) set(a, pick_must(f->k[2], a));
            }
        for (int k = 0; k < f->i[7]; k++) {
            int r = f->i[8], h = f->i[9], x = dint(r), y, z;
            x -= dint(r), y = dint(h), y -= dint(h), z = dint(r), z -= dint(r);
            P3 a = off(p, x, y, z);
            if (!empty(a)) continue;
            int s = pick_must(f->k[3], a);
            if (survives(s, a) && sturdy(get(off(a, 0, 1, 0)), DOWN)) set(a, s);
        }
        break;
    }
    return true;
}

static bool wet_or_air(P3 p) { return empty(p) || is(get(p), S_WATER); }

static bool scan(P3 p, int range, int d, int *y) {
    for (int i = 1; i < range && wet_or_air(p); i++) p = go(p, d, 1);
    return *y = p.y, !wet_or_air(p);
}

static bool put_base(const N *f, P3 p) { return has(f->set, get(p)) && (set(p, f->i[0]), true); }

static void grow_spike(const N *f, P3 p, int d, int n, bool merge) {
    int b = get(go(p, d ^ 1, 1));
    if (!is(b, f->i[0]) && !has(f->set, b)) return;
    for (int i = n; i > 0; i--, p = go(p, d, 1))
        set(p, with(with(with(f->i[1], "vertical_direction", SIDE[d]), "thickness", i == 1 ? merge ? "tip_merge" : "tip" : i == 2 ? "frustum" : i == n ? "base" : "middle"), "waterlogged",
                    watery(get(p)) ? "true" : "false"));
}

static bool dripstone(const N *f, P3 p) {
    P3 a = off(p, 0, 1, 0), b = off(p, 0, -1, 0);
    bool up = is(get(a), f->i[0]) || has(f->set, get(a)), dn = is(get(b), f->i[0]) || has(f->set, get(b));
    if (!up && !dn) return false;
    int d = up && dn ? dbool() ? DOWN : UP : up ? DOWN : UP;
    P3 root = go(p, d ^ 1, 1);
    put_base(f, root);
    for (int i = 0; i < 4; i++) {
        if (dfloat() > f->f[1]) continue;
        P3 q = go(root, FLAT[i], 1);
        put_base(f, q);
        if (dfloat() > f->f[2]) continue;
        put_base(f, q = go(q, dint(6), 1));
        if (dfloat() <= f->f[3]) put_base(f, go(q, dint(6), 1));
    }
    grow_spike(f, p, d, dfloat() < f->f[0] && wet_or_air(go(p, d, 1)) ? 2 : 1, false);
    return true;
}

static float real(const N *n) {
    if (!n->op) return n->f[0];
    if (n->op == 1) return n->f[0] + dfloat() * (n->f[1] - n->f[0]);
    return CLAMP(n->f[0] + (float)dnormal() * n->f[1], n->f[2], n->f[3]);
}

static int spike_height(const N *f, int x, int z, float dense, int h) {
    if (dfloat() > dense) return 0;
    float mean = mapd(CLAMP(abs(x) + abs(z), 0, f->i[4]), 0, f->i[4], h / 2.0, 0);
    return CLAMP(mean + (float)dnormal() * (float)f->i[5], 0.f, (float)h);
}

static bool cluster(const N *f, P3 p) {
    if (!wet_or_air(p)) return false;
    int h = val(f->k[0]);
    float wet = real(f->k[3]), dense = real(f->k[4]);
    int rx = val(f->k[1]), rz = val(f->k[1]);
    for (int x = -rx; x <= rx; x++)
        for (int z = -rz; z <= rz; z++) {
            double odds = (float)mapd(CLAMP(MIN(rx - abs(x), rz - abs(z)), 0, f->i[2]), 0, f->i[2], f->f[0], 1);
            P3 c = off(p, x, 0, z);
            int top, low, a = 0, b = 0;
            if (!wet_or_air(c)) continue;
            bool ht = scan(c, f->i[3], UP, &top), hl = scan(c, f->i[3], DOWN, &low);
            if (!ht && !hl) continue;
#define AT(y_) ((P3){c.x, y_, c.z})
            if (dfloat() < wet && hl) {
                P3 w = AT(low);
                int s = get(w);
                bool ok = !is(s, S_WATER) && !is(s, f->i[0]) && !is(s, f->i[1]) && !watery(get(off(w, 0, 1, 0)));
                for (int k = 0; ok && k < 5; k++) {
                    int o = get(go(w, k < 4 ? FLAT[k] : DOWN, 1));
                    ok = has(tag("base_stone_overworld"), o) || watery(o);
                }
                if (ok) set(w, S_WATER), low--;
            }
            bool hang = ddouble() < odds;
            if (ht && hang && !is(get(AT(top)), S_LAVA)) {
                for (int k = 0, n = val(f->k[2]); k < n && put_base(f, AT(top + k)); k++);
                a = spike_height(f, x, z, dense, hl ? MIN(h, top - low) : h);
            }
            bool rise = ddouble() < odds;
            if (hl && rise && !is(get(AT(low)), S_LAVA)) {
                for (int k = 0, n = val(f->k[2]); k < n && put_base(f, AT(low - k)); k++);
                b = ht ? MAX(0, a + drange(-f->i[6], f->i[6])) : spike_height(f, x, z, dense, h);
            }
            if (ht && hl && top - a <= low + b) {
                int m = nextin(MAX(top - a, low + 1), MIN(low + b, top - 1) + 1);
                a = top - m, b = m - 1 - low;
            }
            int na = 0, nb = 0;
            while (ht && na < a && wet_or_air(AT(top - 1 - na))) na++;
            while (hl && nb < b && wet_or_air(AT(low + 1 + nb))) nb++;
            a = ht ? na : a, b = hl ? nb : b;
            bool merge = dbool() && a > 0 && b > 0 && ht && hl && a + b == top - low - 1;
            if (ht) grow_spike(f, AT(top - 1), DOWN, a, merge);
            if (hl) grow_spike(f, AT(low + 1), UP, b, merge);
        }
    return true;
}

static bool magma(const N *f, P3 p) {
    int y, n = 0, r = f->i[1];
    if (!is(get(p), S_WATER)) return false;
    P3 q = p, v[256];
    for (int i = 1; i < f->i[0] && is(get(q), S_WATER); i++) q.y--;
    if (is(get(q), S_WATER)) return false;
    y = q.y;
    for (int z = -r; z <= r; z++)
        for (int k = -r; k <= r; k++)
            for (int x = -r; x <= r; x++) {
                if (dfloat() >= f->f[0]) continue;
                P3 a = {p.x + x, y + k, p.z + z};
                bool ok = !wet_or_air(a) && phys(get(off(a, 0, -1, 0))) >> UP & 1;
                for (int d = 0; ok && d < 4; d++) ok = phys(get(go(a, FLAT[d], 1))) >> (FLAT[d] ^ 1) & 1;
                if (ok && n < LEN(v)) set(a, magma_block_), v[n++] = a;
            }
    return n;
}

static bool place(const N *f, P3 p) {
    bool any = false;
    switch (f->op) {
    case E_BLOCK: return put_block(f, p);
    case E_COLUMN: return column(f, p);
    case E_DISK: {
        int r = val(f->k[2]);
        for (int z = -r; z <= r; z++)
            for (int x = -r; x <= r; x++)
                for (int y = f->i[0]; x * x + z * z <= r * r && y >= -f->i[0]; y--) {
                    P3 q = off(p, x, y, z);
                    int s = test(f->k[1], q) ? pick(f->k[0], q) : -1;
                    if (s >= 0) set(q, s), any = true;
                }
        return any;
    }
    case E_SELECT:
        for (const N *e = f->kid; e; e = e->next)
            if (dfloat() < e->f[0]) return put_feature(e->k[0], p);
        return put_feature(f->k[0], p);
    case E_COIN: return put_feature(f->k[!dbool()], p);
    case E_SIMPLE: {
        int n = 0;
        for (const N *e = f->kid; e; e = e->next) n++;
        return put_feature(nth(f->kid, dint(n))->k[0], p);
    }
    case E_WEIGHTED: {
        const N *e = f->kid;
        for (int r = dint(f->i[0]); (r -= e->i[0]) >= 0;) e = e->next;
        return put_feature(e->k[0], p);
    }
    case E_SEQ:
        for (const N *e = f->kid; e; e = e->next)
            if (!put_feature(e->k[0], p)) return false;
        return true;
    case E_OVERLAY:
        for (const N *e = f->kid; e; e = e->next) any |= put_feature(e->k[0], p);
        return any;
    case E_ORE: return ore(f, p);
    case E_SPRING: {
        int rock = 0, hole = 0, s = get(p);
        if (!has(f->set, get(off(p, 0, 1, 0))) || (f->i[1] && !has(f->set, get(off(p, 0, -1, 0)))) || !(air(s) || has(f->set, s))) return false;
        for (int d = 0; d < 6; d++)
            if (d != UP) rock += has(f->set, get(go(p, d, 1))), hole += empty(go(p, d, 1));
        if (rock != f->i[2] || hole != f->i[3]) return false;
        return set(p, f->i[0]), true;
    }
    case E_FREEZE:
        for (int x = 0; x < 16; x++)
            for (int z = 0; z < 16; z++) {
                P3 q = off(p, x, 0, z);
                q.y = top_at(H_MOTION, q.x, q.z);
                P3 b = off(q, 0, -1, 0);
                int bio = biome_near(q);
                float t = temperature(bio, q);
                if (freezes(q, b)) set(b, ice_);
                if (!W.biome[bio].wet || t >= .15f || !(empty(q) || is(get(q), snow_)) || !survives(snow_, q)) continue;
                set(q, snow_), set(b, with(get(b), "snowy", "true"));
            }
        return true;
    case E_BAMBOO: {
        if (!empty(p)) return false;
        if (!survives(bamboo_, p)) return true;
        int h = dint(12) + 5, y = 0;
        if (dfloat() < f->f[0]) {
            int r = dint(4) + 1;
            for (int x = -r; x <= r; x++)
                for (int z = -r; z <= r; z++) {
                    P3 q = {p.x + x, 0, p.z + z};
                    q.y = top_at(H_WORLD, q.x, q.z) - 1;
                    if (x * x + z * z <= r * r && has(tag("beneath_bamboo_podzol_replaceable"), get(q))) set(q, podzol_);
                }
        }
        int s = with(bamboo_, "age", "1");
        for (; y < h && empty(off(p, 0, y, 0)); y++) set(off(p, 0, y, 0), s);
        if (y >= 3) set(off(p, 0, y, 0), with(with(s, "leaves", "large"), "stage", "1")), set(off(p, 0, y - 1, 0), with(s, "leaves", "large")), set(off(p, 0, y - 2, 0), with(s, "leaves", "small"));
        return true;
    }
    case E_VINES:
        for (int d = UP; empty(p) && d <= EAST; d++)
            if (attach(get(go(p, d, 1)), d ^ 1)) return set(p, with(vine_, SIDE[d], "true")), true;
        return false;
    case E_BROWN:
    case E_RED: return mushroom(f, p);
    case E_FALLEN: return fallen(f, p), true;
    case E_TREE: return tree(f, p);
    case E_BLOB:
        while (p.y > MINY + 3 && !test(f->k[0], off(p, 0, -1, 0))) p.y--;
        if (p.y <= MINY + 3) return false;
        for (int i = 0; i < 3; i++) {
            int a = dint(2), b = dint(2), c = dint(2);
            float r = (float)(a + b + c) * .333f + .5f;
            for (int x = -a; x <= a; x++)
                for (int y = -b; y <= b; y++)
                    for (int z = -c; z <= c; z++)
                        if (x * x + y * y + z * z <= r * r) set(off(p, x, y, z), f->i[0]);
            a = dint(2), b = dint(2), c = dint(2), p = off(p, a - 1, -b, c - 1);
        }
        return true;
    case E_PATCH: return patch(f, p);
    case E_SPREAD:
        set(p, pick_must(f->k[0], p));
        for (int n = val(f->k[2]); n-- > 0;) {
            int x = val(f->k[3]), y = val(f->k[4]), z = val(f->k[3]), m = 0;
            P3 q = off(p, x, y, z);
            if (!test(f->k[1], q)) continue;
            for (int d = 0; d < 6 && m < 2; d++) m += has(f->set, get(go(q, d, 1)));
            if (m == 1) set(q, pick_must(f->k[0], q));
        }
        return true;
    case E_PILE: {
        if (p.y < MINY + 5) return false;
        int a = 2 + dint(2), b = 2 + dint(2);
        for (int z = -b; z <= b; z++)
            for (int y = 0; y < 2; y++)
                for (int x = -a; x <= a; x++) {
                    float u = dfloat() * 10.0f;
                    u -= dfloat() * 6.0f;
                    if ((float)(x * x + z * z) > u && (double)dfloat() >= 0.031) continue;
                    P3 q = off(p, x, y, z), g = off(q, 0, -1, 0);
                    if (empty(q) && (strcmp(blk[state_blk[get(g)]].name, "dirt_path") ? sturdy(get(g), UP) : dbool())) set(q, pick_must(f->k[0], q));
                }
        return true;
    }
    case E_FACES: {
        if (!wet_or_air(p)) return false;
        int d[6], e[6], n = face_dirs(d, f->i[2], -1);
        if (face_grow(f, p, d, n)) return true;
        for (int i = 0; i < n; i++) {
            int m = face_dirs(e, f->i[2], d[i] ^ 1);
            P3 q = go(p, d[i], 1);
            if ((wet_or_air(q) || is(get(q), f->i[0])) && face_grow(f, q, e, m)) return true;
        }
        return false;
    }
    case E_SPIKE: return spike(f, p);
    case E_LAKE: return lake(f, p);
    case E_ROOM: return room(p);
    case E_GEODE: return geode(f, p);
    case E_ROOTS: return roots_system(f, p);
    case E_DRIP: return dripstone(f, p);
    case E_CLUSTER: return cluster(f, p);
    case E_MAGMA: return magma(f, p);
    }
    return false;
}

static u8 links[768][768];

static void link_visit(int i, int n, u8 *seen, int *out, int *no) {
    if (seen[i]) return;
    seen[i] = 1;
    for (int k = 0; k < n; k++)
        if (links[i][k]) link_visit(k, n, seen, out, no);
    out[(*no)++] = i;
}

static int int_cmp(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

static void features_init(void) {
    static int node[768], out[768];
    static u8 seen[768];
    static u64 where[768][2];
    static N *top[768];
    memset(&F, 0, sizeof F), memset(tags, 0, sizeof tags), memset(links, 0, sizeof links), memset(seen, 0, sizeof seen), memset(where, 0, sizeof where);
    ntags = 0;
    grows_init();
#define X(n) n##_ = ST(#n);
    KEEP(X)
#undef X
    static const char *const used[] = {"supports_vegetation", "supports_dry_vegetation", "supports_sugar_cane", "supports_cactus", "supports_lily_pad", "cannot_support_seagrass", "cannot_support_kelp",
        "supports_bamboo", "supports_azalea", "supports_mangrove_propagule", "supports_hanging_mangrove_propagule", "supports_big_dripleaf", "supports_small_dripleaf", "support_override_cactus_flower",
        "cannot_support_snow_layer", "support_override_snow_layer", "replaceable_by_trees", "logs", "replaceable_by_mushrooms", "features_cannot_replace", "beneath_bamboo_podzol_replaceable", "base_stone_overworld"};
    for (int i = 0; i < LEN(used); i++) tag(used[i]);
    u64 s = jseed(1234);
    perlin_init(&F.temp, nullptr, &s, 1, 1, 0), s = jseed(2345), perlin_init(&F.info, nullptr, &s, 1, 1, 0), s = jseed(3456);
    for (int i = 0; i < 3; i++) perlin_init(F.frozen + i, nullptr, &s, (double[]){1, .5, .25}[i], (float[]){.142857149f, .2857143f, .5714286f}[i], 0);
    int n = 0, no = 0, nt = 0;
    for (int pass = 0; pass < 2; pass++) {
        for (int b = 0; b < W.nbiome; b++) {
            Arena a = nullptr;
            J *l = jget(jar_json(&a, "data/minecraft/worldgen/biome/%s.json", W.biome[b].name), "features");
            int step = 0, last = -1;
            for (J *st = l ? l->kid : nullptr; st; st = st->next, step++)
                for (J *e = st->kid; e; e = e->next) {
                    N *p = placed(e);
                    int f = 0, i = 0;
                    while (f < nt && top[f] != p) f++;
                    if (f == nt && ++nt == LEN(top)) die("too many world features");
                    top[f] = p;
                    ((u64 *)p->set)[b >> 6] |= 1ull << (b & 63);
                    while (i < n && node[i] != (step << 16 | f)) i++;
                    if (i == n && ++n == LEN(node)) die("too many world features");
                    node[i] = step << 16 | f;
                    if (!pass) continue;
                    where[i][b >> 6] |= 1ull << (b & 63);
                    if (last >= 0) links[last][i] = 1;
                    last = i;
                }
            afree(&a);
        }
        if (!pass) qsort(node, n, sizeof *node, int_cmp);
    }
    for (int i = 0; i < n; i++) link_visit(i, n, seen, out, &no);
    while (no--) {
        int i = out[no], st = node[i] >> 16;
        if (st >= LEN(F.step) || F.nstep[st] == LEN(*F.step)) die("too many world features");
        F.step[st][F.nstep[st]].p = top[node[i] & 0xffff];
        memcpy(F.step[st][F.nstep[st]++].in, where[i], sizeof *where);
    }
}

static Decor *decorate(Chunk *const *nb) {
    if (!dc) dc = xalloc(sizeof *dc);
    const Chunk *mid = nb[4];
    int x0 = mid->cx * 16, z0 = mid->cz * 16;
    dc->cx = mid->cx, dc->cz = mid->cz, dc->ox = x0 - 16, dc->oz = z0 - 16;
    memcpy(dc->nb, nb, sizeof dc->nb), memset(dc->dirty, 0, sizeof dc->dirty);
    u64 in[2] = {};
    for (int k = 0; k < 9; k++) {
        const Chunk *c = nb[k];
        int at0 = (k / 3) * 16 * DW + (k % 3) * 16;
        for (int y = 0; y < HEIGHT; y++)
            for (int z = 0; z < 16; z++) {
                u16 *o = dc->b + y * DL + at0 + z * DW;
                if (y < c->top) chunk_row(c, y << 8 | z << 4, o);
                else
                    for (int x = 0; x < 16; x++) o[x] = S_AIR;
            }
        for (int i = 0; i < LEN(c->quart); i++) in[c->quart[i] >> 6] |= 1ull << (c->quart[i] & 63);
        for (int i = 0; i < 256; i++) {
            int col = at0 + (i >> 4) * DW + (i & 15);
            for (int t = H_WORLD; t <= H_NOLEAF; t++) {
                int y = c->height[i] + 1;
                while (y > 0 && !counts(t, dc->b[(y - 1) * DL + col])) y--;
                dc->h[t][col] = y + MINY;
            }
            dc->h[H_WORLD_WG][col] = dc->h[H_WORLD][col], dc->h[H_FLOOR_WG][col] = dc->h[H_FLOOR][col];
        }
    }
    dc->r = rseed(W.seed);
    u64 a = dlong() | 1, b = dlong() | 1, base = ((u64)(i64)x0 * a + (u64)(i64)z0 * b) ^ (u64)W.seed;
    for (int st = 0; st < LEN(F.step); st++)
        for (int i = 0; i < F.nstep[st]; i++) {
            const N *f = F.step[st][i].p;
            if (!((F.step[st][i].in[0] & in[0]) | (F.step[st][i].in[1] & in[1]))) continue;
            dc->r = rseed(base + (u64)(i64)(i + 10000 * st)), dc->has = false;
            run(f, f->kid, (P3){x0, MINY, z0}, f);
        }
    int n[10] = {}, all = 0;
#define DIRTY for (int w = 0; w < LEN(dc->dirty); w++) for (u64 m = dc->dirty[w]; m; m &= m - 1)
#define WHERE int c = w * 64 + __builtin_ctzll(m), x = c % DW, z = c / DW % DW, y = c / DL, k = z / 16 * 3 + x / 16; if (at(nb[k], x & 15, y + MINY, z & 15) == dc->b[c]) continue
    DIRTY {
        WHERE;
        n[k + 1]++, all++;
    }
    Decor *d = xalloc(sizeof *d + all * sizeof *d->e);
    atomic_init(&d->refs, 1);
    for (int k = 0; k < 9; k++) d->from[k + 1] = n[k + 1] += n[k];
    DIRTY {
        WHERE;
        d->e[n[k]++] = (Edit){y << 8 | (z & 15) << 4 | (x & 15), dc->b[c]};
    }
    return d;
}

static void decor_drop(Decor *d) {
    if (d && atomic_fetch_sub(&d->refs, 1) == 1) free(d);
}

static int rank(int st) {
    int f = blk[state_blk[st]].flags;
    return f & F_AIR ? 3 : f & F_LEAF ? 2 : f & (F_REPL | F_NOCOL) && !(f & (F_WATER | F_LAVA)) ? 1 : 3;
}

static Chunk *assemble(const Chunk *raw, Decor *const *nb) {
    static _Thread_local u64 hit[CELLS / 64];
    static const u8 order[9] = {4, 1, 3, 5, 7, 0, 2, 6, 8};
    Flat *c = chunk_flat(raw, HEIGHT);
    memset(hit, 0, sizeof hit);
    for (int i = 0; i < 9; i++) {
        const Decor *d = nb[order[i]];
        int k = 8 - order[i];
        for (const Edit *e = d->e + d->from[k]; e < d->e + d->from[k + 1]; e++) {
            u64 bit = 1ull << (e->at & 63), *h = hit + (e->at >> 6);
            if (*h & bit && rank(e->st) <= rank(c->b[e->at])) continue;
            *h |= bit, c->b[e->at] = e->st;
        }
    }
    c->top = 0;
    for (int i = 0; i < 256; i++) {
        int y = HEIGHT - 1;
        while (y > 0 && c->b[y << 8 | i] == S_AIR) y--;
        c->height[i] = y, c->top = MAX(c->top, y + 1);
        for (int k = 1; k <= y; k++) {
            u32 at = k << 8 | i;
            int g = grows[state_blk[c->b[at]]];
            if (((g && g <= G_CARPET && g != G_LILY) || g == G_SNOW) && blk[state_blk[c->b[at - 256]]].flags & (F_AIR | F_WATER | F_LAVA) && !state_is(c->b[at], "half", "upper")) c->b[at] = S_AIR;
        }
    }
    return chunk_pack(c);
}

static u32 tints[LEN(W.biome)][4];

static void tints_init(void) {
    static const char *f[] = {"grass", "foliage", "dry_foliage"};
    u8 *m[3];
    int w, h;
    for (int i = 0; i < 3; i++) {
        char *p = fmt("assets/minecraft/textures/colormap/%s.png", f[i]);
        if (!(m[i] = png(p, &w, &h)) || w != 256 || h != 256) die("missing colormap %s", f[i]);
        free(p);
    }
    for (int i = 0; i < W.nbiome; i++) {
        Biome *b = W.biome + i;
        double t = CLAMP((double)b->temp, 0., 1.), r = CLAMP((double)b->rain, 0., 1.) * t;
        int at = ((int)((1 - r) * 255) << 8 | (int)((1 - t) * 255)) * 4;
        u32 *o = tints[i], set[3] = {b->grass, b->foliage, b->dry};
        for (int k = 0; k < 3; k++) o[k] = set[k] != ~0u ? set[k] : (u32)m[k][at] << 16 | m[k][at + 1] << 8 | m[k][at + 2];
        if (b->mod == 1) o[0] = 0x6a7039;
        if (b->mod == 2) o[0] = ((o[0] & 0xfefefe) + 0x28340a) >> 1;
        o[3] = b->water;
    }
    for (int i = 0; i < 3; i++) free(m[i]);
}

typedef struct {
    int cx, cz, nsolid, ntrans, top;
    Vtx *v;
} Mesh;

enum { AW = 50, AL = AW * AW };

typedef struct {
    int h;
    size_t cap, vcap[2];
    u16 *st;
    u8 *sky, *blk;
    u32 *queue;
    Vtx *v[2];
    int n[2];
    u32 tint[256][4];
} Area;

static const int STEP[6] = {-AL, AL, -AW, AW, -1, 1};

static void spread(Area *a, u8 *l, int n) {
    for (int i = 0; i < n; i++) {
        int c = a->queue[i], v = l[c] - 1, sc = model.cover[a->st[c]];
        if (v <= 0) continue;
        for (int d = 0; d < 6; d++) {
            int k = c + STEP[d], s = a->st[k];
            if (l[k] >= v || model.op[s] == 15 || (sc >> d & 1) || (model.cover[s] >> (d ^ 1) & 1)) continue;
            l[k] = v;
            a->queue[n++] = k;
        }
    }
}

static void light(Area *a) {
    static _Thread_local int lo[AL];
    int top = (a->h + 1) * AL, n = 0;
    u16 seen = 0;
    memset(a->sky, 0, a->cap), memset(a->blk, 0, a->cap);
    memset(a->sky + top, 15, AL * 2);
    for (int i = 0; i < AL; i++) lo[i] = a->h + 1;
    for (int z = 1; z < AW - 1; z++)
        for (int x = 1; x < AW - 1; x++) {
            int c = top + z * AW + x, y = a->h + 1;
            while (y > 1) {
                int s = a->st[c - AL];
                if (model.op[s] || model.cover[s] & 2 || model.cover[a->st[c]] & 1) break;
                a->sky[c -= AL] = 15, y--;
            }
            lo[z * AW + x] = y;
        }
    for (int z = 1; z < AW - 1; z++)
        for (int x = 1; x < AW - 1; x++) {
            int i = z * AW + x, m = MAX(MAX(lo[i - 1], lo[i + 1]), MAX(lo[i - AW], lo[i + AW]));
            for (int y = lo[i]; y <= MAX(m - 1, lo[i]) && y <= a->h + 1; y++) a->queue[n++] = y * AL + i;
        }
    spread(a, a->sky, n);
    for (int c = AL; c < top; c++) seen |= 1 << model.emit[a->st[c]];
    for (int e = 15; e; e--) {
        if (!(seen >> e & 1)) continue;
        n = 0;
        for (int c = AL; c < top; c++)
            if (model.emit[a->st[c]] == e && a->blk[c] < e) a->blk[c] = e, a->queue[n++] = c;
        spread(a, a->blk, n);
    }
}

static int packed(const Area *a, int c) { return a->sky[c] << 20 | MAX(a->blk[c], model.emit[a->st[c]]) << 4; }
static float bright(const Area *a, int c) { return model.full[a->st[c]] ? .2f : 1; }
static bool clear(const Area *a, int c) { return !model.solid[a->st[c]]; }

static int blend(int a, int b, int c, int d) {
    int *p[3] = {&a, &b, &c};
    if (d >> 16 > 32 || (d & 255) > 32)
        for (int i = 0; i < 3; i++) *p[i] = !*p[i] ? d : *p[i] >> 16 ? *p[i] : *p[i] | (d & 0xff0000);
    return (a + b + c + d) >> 2 & 0xff00ff;
}

static void put(Area *a, int t, const float p[4][3], const float uv[4][2], int layer, const int *l, const float *k, u32 col, int alpha) {
    if ((size_t)a->n[t] + 4 > a->vcap[t]) {
        a->vcap[t] = a->vcap[t] ? a->vcap[t] * 2 : 1 << 16;
        if (!(a->v[t] = realloc(a->v[t], a->vcap[t] * sizeof(Vtx)))) die("out of memory");
    }
    Vtx *v = a->v[t] + a->n[t];
    a->n[t] += 4;
    for (int i = 0; i < 4; i++) {
        u32 c = (u32)alpha << 24;
        for (int q = 0; q < 3; q++) c |= (u32)((col >> (16 - 8 * q) & 255) * k[i] + .5f) << (8 * q);
        v[i] = (Vtx){(p[i][0] + 8) * 2048 + .5f, (p[i][1] + 8) * 128 + .5f, (p[i][2] + 8) * 2048 + .5f, (l[i] >> 16) | (l[i] & 255) << 8,
                     (u32)(uv[i][0] * 32 + 256.5f) | (u32)(uv[i][1] * 32 + 256.5f) << 10 | (u32)layer << 20, c};
    }
}

static void quad(Area *a, const Quad *q, int c, const float *o, u32 col) {
    static const u8 side[6][4] = {{WEST, EAST, NORTH, SOUTH}, {EAST, WEST, NORTH, SOUTH}, {UP, DOWN, EAST, WEST}, {WEST, EAST, DOWN, UP}, {UP, DOWN, NORTH, SOUTH}, {DOWN, UP, NORTH, SOUTH}};
    int d = q->dir, ax = d < 2 ? 1 : d < 4 ? 2 : 0, st = a->st[c], l[4];
    float k[4], p[4][3], e = q->p[0][ax];
    bool flat = e == q->p[1][ax] && e == q->p[2][ax] && e == q->p[3][ax], cubic = flat && ((d & 1 ? e > .9999f : e < 1e-4f) || model.full[st]);
    if (q->ao && !model.emit[st]) {
        int b = cubic ? c + STEP[d] : c, s[4], pl[4], cl[2][2], own = cubic || clear(a, c + STEP[d]) ? packed(a, c + STEP[d]) : packed(a, c);
        float sh[4], cs[2][2], ob = bright(a, b);
        bool open[4];
        for (int i = 0; i < 4; i++) s[i] = b + STEP[side[d][i]], pl[i] = packed(a, s[i]), sh[i] = bright(a, s[i]), open[i] = clear(a, s[i] + STEP[d]);
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                int n = open[i] || open[2 + j] ? s[i] + STEP[side[d][2 + j]] : s[0];
                cs[i][j] = (sh[i] + sh[2 + j] + bright(a, n) + ob) * .25f;
                cl[i][j] = blend(pl[2 + j], pl[i], packed(a, n), own);
            }
        for (int i = 0; i < 4; i++) {
            float w[2];
            for (int j = 0; j < 2; j++) {
                const signed char *v = FACING[side[d][j * 2]];
                float t = v[0] ? q->p[i][0] : v[1] ? q->p[i][1] : q->p[i][2];
                w[j] = CLAMP(v[0] + v[1] + v[2] > 0 ? t : 1 - t, 0.f, 1.f);
            }
            float f[4] = {w[0] * w[1], w[0] * (1 - w[1]), (1 - w[0]) * w[1], (1 - w[0]) * (1 - w[1])}, bl = 0, sk = 0;
            k[i] = 0;
            for (int j = 0; j < 4; j++) k[i] += cs[j >> 1][j & 1] * f[j], sk += (cl[j >> 1][j & 1] >> 16) * f[j], bl += (cl[j >> 1][j & 1] & 255) * f[j];
            l[i] = (int)sk << 16 | (int)bl;
        }
    } else
        for (int i = 0; i < 4; i++) k[i] = 1, l[i] = packed(a, cubic ? c + STEP[d] : c);
    for (int i = 0; i < 4; i++) {
        k[i] *= SHADE[q->shade];
        if (q->light) l[i] = (l[i] & 0xff0000) | MAX(l[i] & 255, q->light << 4);
        for (int j = 0; j < 3; j++) p[i][j] = q->p[i][j] + o[j];
    }
    put(a, q->trans, p, q->uv, q->layer, l, k, q->tint ? col : 0xffffff, 255);
}

static float fluid_height(const Area *a, int c, int f) {
    int s = a->st[c];
    if (model.fluid[s] != f) return model.solid[s] || model.full[s] ? -1 : 0;
    if (model.fluid[a->st[c + AL]] == f) return 1;
    const Blk *b = blk + state_blk[s];
    int l = b->flags & (F_WATER | F_LAVA) && b->nprop ? state_val(b, s, 0) : 0;
    return (l == 0 || l >= 8 ? 8 : 8 - l) / 9.f;
}

static float fluid_corner(const Area *a, int c, int f, float own, float p, float q, int diag) {
    if (p >= 1 || q >= 1) return 1;
    float s = 0, w = 0, h[4] = {own, p, q, -1};
    if (p > 0 || q > 0) h[3] = fluid_height(a, c + diag, f);
    if (h[3] >= 1) return 1;
    for (int i = 0; i < 4; i++) {
        float k = h[i] >= .8f ? 10 : h[i] >= 0 ? 1 : 0;
        s += h[i] * k, w += k;
    }
    return s / w;
}

static void fluid(Area *a, int c, const float *o, u32 col) {
    int f = model.fluid[a->st[c]], t = f == 1, l = packed(a, c), u = packed(a, c + AL), *tx = fluid_tex[f - 1];
    u32 k = f == 1 ? col : 0xffffff;
    float own = fluid_height(a, c, f), h[4] = {1, 1, 1, 1}, n[4];
    l = MAX(l >> 16, u >> 16) << 16 | MAX(l & 255, u & 255);
    int ll[4] = {l, l, l, l};
    if (own < 1) {
        for (int i = 0; i < 4; i++) n[i] = fluid_height(a, c + STEP[2 + i], f);
        for (int i = 0; i < 4; i++) h[i] = fluid_corner(a, c, f, own, n[i >> 1], n[2 + (i & 1)], STEP[2 + (i >> 1)] + STEP[4 + (i & 1)]);
    }
    int self = model.cover[a->st[c]], up = a->st[c + AL], dn = a->st[c - AL];
    if (model.fluid[up] != f && !(model.cover[up] & 1 && MIN(MIN(h[0], h[1]), MIN(h[2], h[3])) >= 1)) {
        float p[4][3] = {{o[0], o[1] + h[0], o[2]}, {o[0], o[1] + h[2], o[2] + 1}, {o[0] + 1, o[1] + h[3], o[2] + 1}, {o[0] + 1, o[1] + h[1], o[2]}}, r[4][3];
        const float uv[4][2] = {{0, 0}, {0, 16}, {16, 16}, {16, 0}}, ur[4][2] = {{0, 0}, {16, 0}, {16, 16}, {0, 16}};
        put(a, t, p, uv, tx[0], ll, (float[]){1, 1, 1, 1}, k, 255);
        for (int i = 0; i < 4; i++) memcpy(r[i], p[(4 - i) & 3], sizeof *r);
        put(a, t, r, ur, tx[0], ll, (float[]){1, 1, 1, 1}, k, 255);
    }
    if (model.fluid[dn] != f && !(model.cover[dn] & 2) && !(self & 1)) {
        float p[4][3] = {{o[0], o[1], o[2]}, {o[0] + 1, o[1], o[2]}, {o[0] + 1, o[1], o[2] + 1}, {o[0], o[1], o[2] + 1}};
        int b = packed(a, c - AL), lb[4] = {b, b, b, b};
        put(a, t, p, (const float[4][2]){{0, 0}, {16, 0}, {16, 16}, {0, 16}}, tx[0], lb, (float[]){.5f, .5f, .5f, .5f}, k, 255);
    }
    static const u8 e[4][2] = {{0, 1}, {3, 2}, {2, 0}, {1, 3}};
    for (int d = 2; d < 6; d++) {
        int s = a->st[c + STEP[d]];
        if (model.fluid[s] == f || self >> d & 1 || model.cover[s] >> (d ^ 1) & 1) continue;
        const Blk *b = blk + state_blk[s];
        bool over = f == 1 && b->flags & (F_LEAF | F_SELF);
        float p[4][3], r[4][3], ha = h[e[d - 2][0]], hb = h[e[d - 2][1]], sh = d < 4 ? .8f : .6f;
        for (int i = 0; i < 4; i++) {
            int q = e[d - 2][i == 1 || i == 2];
            p[i][0] = o[0] + (d == WEST ? .001f : d == EAST ? .999f : (q & 1)), p[i][2] = o[2] + (d == NORTH ? .001f : d == SOUTH ? .999f : (q >> 1));
            p[i][1] = o[1] + (i == 0 ? ha : i == 1 ? hb : 0);
        }
        const float uv[4][2] = {{0, (1 - ha) * 8}, {8, (1 - hb) * 8}, {8, 8}, {0, 8}};
        float ur[4][2];
        put(a, t, p, uv, tx[over ? 2 : 1], ll, (float[]){sh, sh, sh, sh}, k, 255);
        if (over) continue;
        for (int i = 0; i < 4; i++) memcpy(r[i], p[(4 - i) & 3], sizeof *r), memcpy(ur[i], uv[(4 - i) & 3], sizeof *ur);
        put(a, t, r, ur, tx[1], ll, (float[]){sh, sh, sh, sh}, k, 255);
    }
}

static int legacy_int(i64 seed, int n) {
    u64 s = jseed(seed);
    return jint(&s, n);
}

static _Thread_local Area area;

static void thread_free(void) {
    for (int i = 0; i < T.ncache; i++) free(T.c[i].b);
    if (T.mem) munmap(T.mem, ARENA_FLOATS * 4ul);
    free(T.c), free(gen), free(dc), free(area.st), free(area.sky), free(area.blk), free(area.queue), free(area.v[0]), free(area.v[1]);
    T = (Ctx){}, gen = nullptr, dc = nullptr, area = (Area){};
}

static Mesh *mesh_build(Chunk *const nb[9]) {
    Area *a = &area;
    const Chunk *me = nb[4];
    int h = 0;
    for (int i = 0; i < 9; i++) h = MAX(h, nb[i]->top);
    size_t need = (size_t)(h + 4) * AL;
    a->h = h, a->n[0] = a->n[1] = 0;
    if (a->cap < need) {
        free(a->st), free(a->sky), free(a->blk), free(a->queue);
        a->cap = need, a->st = xalloc(need * 2), a->sky = xalloc(need), a->blk = xalloc(need), a->queue = xalloc(need * 4);
    }
    int stone = S_STONE;
    state_get(stone), state_get(S_AIR);
    for (size_t i = 0; i < a->cap; i++) a->st[i] = i < AL ? stone : S_AIR;
    for (int i = 0; i < 9; i++) {
        int ox = i % 3 * 16 + 1, oz = i / 3 * 16 + 1, last = -1;
        for (int y = 0; y < nb[i]->top; y++)
            for (int z = 0; z < 16; z++) {
                u16 *o = a->st + (y + 1) * AL + (oz + z) * AW + ox;
                chunk_row(nb[i], y << 8 | z << 4, o);
                for (int x = 0; x < 16; x++)
                    if (o[x] != last) state_get(last = o[x]);
            }
    }
    for (int y = 1; y < h + 3; y++)
        for (int i = 0; i < AW; i++) {
            u16 *p = a->st + y * AL;
            p[i] = p[(AW - 1) * AW + i] = p[i * AW] = p[i * AW + AW - 1] = stone;
        }
    for (int i = 0; i < AL; i++) a->st[(h + 3) * AL + i] = stone;
    light(a);
    for (int i = 0; i < 256; i++)
        for (int k = 0; k < 4; k++) {
            int s[3] = {};
            for (int j = 0; j < 25; j++) {
                int x = 16 + (i & 15) + j % 5 - 2, z = 16 + (i >> 4) + j / 5 - 2;
                u32 t = tints[nb[z / 16 * 3 + x / 16]->biome[(z & 15) << 4 | (x & 15)]][k];
                for (int q = 0; q < 3; q++) s[q] += t >> (16 - 8 * q) & 255;
            }
            a->tint[i][k] = s[0] / 25 << 16 | s[1] / 25 << 8 | s[2] / 25;
        }
    for (int y = 0; y < me->top; y++)
        for (int i = 0; i < 256; i++) {
            int c = (y + 1) * AL + ((i >> 4) + 17) * AW + (i & 15) + 17, s = a->st[c], hid = 0;
            const Blk *b = blk + state_blk[s];
            if (b->flags & F_AIR) continue;
            for (int d = 0; d < 6; d++) {
                int n = a->st[c + STEP[d]];
                hid |= (model.cover[n] >> (d ^ 1) & 1 || (b->flags & F_SELF && state_blk[n] == state_blk[s])) << d;
            }
            if (hid == 63 && model.solid[s]) continue;
            float o[3] = {i & 15, y, i >> 4};
            int tn = b->tint, wx = me->cx * 16 + (i & 15), wz = me->cz * 16 + (i >> 4);
            u32 col = tn == T_CONST ? b->color : tn == T_DRY ? a->tint[i][2] : tn == T_FOLIAGE ? a->tint[i][1] : a->tint[i][0];
            if (model.fluid[s]) fluid(a, c, o, a->tint[i][3]);
            const State *m = state_get(s);
            for (int p = 0; p < m->n; p++) {
                int v = 0;
                if (m->part[p].n > 1)
                    for (int r = legacy_int(pos_seed(wx, y + MINY, wz), m->part[p].total); (r -= m->part[p].v[v].weight) >= 0;) v++;
                for (int k = 0; k < m->part[p].v[v].n; k++) {
                    const Quad *q = m->part[p].v[v].q + k;
                    if (q->cull == 6 || !(hid >> q->cull & 1)) quad(a, q, c, o, col);
                }
            }
        }
    Mesh *m = xalloc(sizeof *m);
    *m = (Mesh){me->cx, me->cz, a->n[0], a->n[1], me->top, malloc((a->n[0] + a->n[1] + 1ul) * sizeof(Vtx))};
    if (!m->v) die("out of memory");
    memcpy(m->v, a->v[0], a->n[0] * sizeof(Vtx) * !!a->n[0]);
    if (a->n[1]) memcpy(m->v + a->n[0], a->v[1], a->n[1] * sizeof(Vtx));
    return m;
}
enum { GTEX = 1024, PANO = 6, ICON_LAYERS = 4, SMOOTH = 1024, GUI = 2048 };

typedef struct {
    char name[72];
    u16 x, y, w, h;
    u8 layer, kind, b[4];
    bool inner;
} Sprite;

typedef struct { u16 x, y; u8 layer, w, h, up, adv; } Glyph;

static struct {
    Sprite s[768];
    char *path[768];
    u8 *img[768];
    u16 hash[2048], at[65536];
    Glyph g[4096];
    int n, ng, layers;
    u8 *px;
} gui;

static int utf(const char **s) {
    const u8 *p = (const u8 *)*s;
    int n = *p < 0xc0 ? 0 : *p < 0xe0 ? 1 : *p < 0xf0 ? 2 : 3, c = n ? *p & (63 >> n) : *p;
    for (p++; n-- && (*p & 0xc0) == 0x80; p++) c = c << 6 | (*p & 63);
    *s = (const char *)p;
    return c;
}

static Sprite *sprite_find(const char *name) {
    for (u32 h = hash(name, strlen(name)) % LEN(gui.hash); gui.hash[h]; h = (h + 1) % LEN(gui.hash))
        if (!strcmp(gui.s[gui.hash[h] - 1].name, name)) return gui.s + gui.hash[h] - 1;
    return nullptr;
}

static void gui_add(const char *path, int l) {
    static const char pre[] = "assets/minecraft/textures/";
    const char *n = path + sizeof pre - 1;
    l -= sizeof pre + 3;
    char *p = fmt("%.*s", (int)(l + sizeof pre + 3), path);
    if (!strncmp(n, "gui/", 4)) n += 4, l -= 4;
    if (!strncmp(n, "sprites/", 8)) n += 8, l -= 8;
    if (gui.n == LEN(gui.s) || l >= (int)sizeof gui.s->name) die("too many interface textures");
    Sprite *s = gui.s + gui.n;
    memcpy(s->name, n, l);
    gui.path[gui.n++] = p;
    u32 h = hash(s->name, l) % LEN(gui.hash);
    while (gui.hash[h]) h = (h + 1) % LEN(gui.hash);
    gui.hash[h] = gui.n;
}

static void gui_read(int i, void *u) {
    static const char face[] = "135402";
    static const char *const side[] = {"left", "top", "right", "bottom"};
    (void)u;
    int w, h;
    if (i < PANO) {
        char *p = fmt("assets/minecraft/textures/gui/title/background/panorama_%c.png", face[i]);
        u8 *f = png(p, &w, &h);
        if (!f) die("missing texture %s", p);
        for (int y = 0; y < GTEX; y++)
            for (int x = 0; x < GTEX; x++) memcpy(gui.px + ((i * GTEX + y) * GTEX + x) * 4ul, f + (y * h / GTEX * w + x * w / GTEX) * 4, 4);
        free(p), free(f);
        return;
    }
    Sprite *s = gui.s + (i -= PANO);
    if (!(gui.img[i] = png(gui.path[i], &w, &h))) die("missing texture %s", gui.path[i]);
    s->w = w, s->h = h;
    Arena a = nullptr;
    J *m = jget(jget(jar_json(&a, "%s.mcmeta", gui.path[i]), "gui"), "scaling"), *b = jget(m, "border");
    const char *t = js(m, "type");
    s->kind = !t || !strcmp(t, "stretch") ? 0 : *t == 't' ? 1 : 2, s->inner = jnum(m, "stretch_inner", 0);
    for (int k = 0; k < 4 && b; k++) s->b[k] = b->t == 'n' ? b->n : jnum(b, side[k], 0);
    afree(&a);
}

static int taller(const void *a, const void *b) {
    const Sprite *p = gui.s + *(const u16 *)a, *q = gui.s + *(const u16 *)b;
    return p->h != q->h ? q->h - p->h : q->w != p->w ? q->w - p->w : p - q;
}

static void font_load(const char *id) {
    Arena a = nullptr;
    J *p = jget(jar_json(&a, "assets/minecraft/font/include/%s.json", id), "providers");
    for (p = p ? p->kid : nullptr; p; p = p->next) {
        J *rows = jget(p, "chars"), *adv = jget(p, "advances");
        for (J *k = adv ? adv->kid : nullptr; k; k = k->next) {
            const char *s = k->k;
            int c = utf(&s);
            if (c < 65536 && !gui.at[c]) gui.at[c] = ++gui.ng, gui.g[gui.ng] = (Glyph){.adv = k->n};
        }
        const char *f = js(p, "file");
        char *name = f ? fmt("%.*s", (int)strlen(bare(f)) - 4, bare(f)) : nullptr;
        const Sprite *s = name ? sprite_find(name) : nullptr;
        free(name);
        if (!rows || !s) continue;
        int nr = 0, nc = 0, y = 0, x;
        for (J *r = rows->kid; r; r = r->next) nr++;
        for (const char *c = rows->kid->s; *c; nc++) utf(&c);
        int w = s->w / nc, h = s->h / nr;
        for (J *r = rows->kid; r; r = r->next, y++) {
            x = 0;
            for (const char *t = r->s; *t; x++) {
                int c = utf(&t), wide = 0;
                if (!c || c > 65535 || gui.at[c]) continue;
                if (gui.ng + 1 == LEN(gui.g)) die("too many glyphs");
                Glyph g = {s->x + x * w, s->y + y * h, s->layer, w, h, jnum(p, "ascent", 7), 0};
                for (int k = 0; k < w * h; k++)
                    if (gui.px[((g.layer * GTEX + g.y + k / w) * GTEX + g.x + k % w) * 4ul + 3]) wide = MAX(wide, k % w + 1);
                g.adv = wide + 1;
                gui.at[c] = ++gui.ng, gui.g[gui.ng] = g;
            }
        }
    }
    afree(&a);
}

static void gui_load(void) {
    static const char *const want[] = {"gui/sprites/widget/", "gui/sprites/hud/", "gui/sprites/container/creative_inventory/", "gui/sprites/container/slot", "gui/sprites/tooltip/", "gui/sprites/icon/",
                                       "gui/sprites/world_list/", "gui/sprites/friends/friends.", "gui/sprites/pause_menu/", "gui/title/min", "gui/title/edition.", "gui/title/background/panorama_overlay.",
                                       "gui/container/creative_inventory/", "gui/menu_", "gui/inworld_", "gui/header_", "gui/footer_", "gui/tab_header", "font/ascii.", "font/accented.", "font/nonlatin", "misc/unknown_server."};
    if (gui.px) return;
    for (int i = 0; i < gui.n; i++) free(gui.path[i]);
    memset(&gui, 0, sizeof gui);
    for (int i = 0; i < jar.count; i++) {
        const char *n = (const char *)jar.e[i].name;
        int l = jar.e[i].nlen;
        if (l < 31 || memcmp(n, "assets/minecraft/textures/", 26) || memcmp(n + l - 4, ".png", 4)) continue;
        for (int k = 0; k < LEN(want); k++)
            if (l - 26 > (int)strlen(want[k]) && !memcmp(n + 26, want[k], strlen(want[k]))) {
                gui_add(n, l);
                break;
            }
    }
    gui.px = xalloc(PANO * GTEX * GTEX * 4ul);
    parallel(PANO + gui.n, gui_read, nullptr);
    u16 *order = xalloc(gui.n * sizeof *order);
    for (int i = 0; i < gui.n; i++) order[i] = i;
    qsort(order, gui.n, sizeof *order, taller);
    int x = 0, y = 0, row = 0, z = PANO;
    for (int i = 0; i < gui.n; i++) {
        Sprite *s = gui.s + order[i];
        if (s->w > GTEX || s->h > GTEX) die("interface texture %s is too large", s->name);
        if (x + s->w > GTEX) x = 0, y += row, row = 0;
        if (y + s->h > GTEX) x = y = row = 0, z++;
        s->x = x, s->y = y, s->layer = z, x += s->w, row = MAX(row, s->h);
    }
    gui.layers = z + 1 + ICON_LAYERS;
    u8 *all = xalloc(gui.layers * GTEX * GTEX * 4ul);
    memcpy(all, gui.px, PANO * GTEX * GTEX * 4ul);
    free(gui.px), free(order), gui.px = all;
    for (int i = 0; i < gui.n; i++) {
        const Sprite *s = gui.s + i;
        for (int k = 0; k < s->h; k++) memcpy(all + ((s->layer * GTEX + s->y + k) * GTEX + s->x) * 4ul, gui.img[i] + k * s->w * 4, s->w * 4);
        free(gui.img[i]), gui.img[i] = nullptr;
    }
    font_load("space"), font_load("default");
    if (!gui.at['A']) die("missing font");
}

static const char *const TAB_ITEMS[] = {
    "oak_log oak_wood stripped_oak_log stripped_oak_wood oak_planks oak_stairs oak_slab oak_fence oak_fence_gate oak_door oak_trapdoor oak_pressure_plate "
    "oak_button spruce_log spruce_wood stripped_spruce_log stripped_spruce_wood spruce_planks spruce_stairs spruce_slab spruce_fence spruce_fence_gate "
    "spruce_door spruce_trapdoor spruce_pressure_plate spruce_button birch_log birch_wood stripped_birch_log stripped_birch_wood birch_planks birch_stairs "
    "birch_slab birch_fence birch_fence_gate birch_door birch_trapdoor birch_pressure_plate birch_button jungle_log jungle_wood stripped_jungle_log "
    "stripped_jungle_wood jungle_planks jungle_stairs jungle_slab jungle_fence jungle_fence_gate jungle_door jungle_trapdoor jungle_pressure_plate "
    "jungle_button acacia_log acacia_wood stripped_acacia_log stripped_acacia_wood acacia_planks acacia_stairs acacia_slab acacia_fence acacia_fence_gate "
    "acacia_door acacia_trapdoor acacia_pressure_plate acacia_button dark_oak_log dark_oak_wood stripped_dark_oak_log stripped_dark_oak_wood "
    "dark_oak_planks dark_oak_stairs dark_oak_slab dark_oak_fence dark_oak_fence_gate dark_oak_door dark_oak_trapdoor dark_oak_pressure_plate "
    "dark_oak_button mangrove_log mangrove_wood stripped_mangrove_log stripped_mangrove_wood mangrove_planks mangrove_stairs mangrove_slab mangrove_fence "
    "mangrove_fence_gate mangrove_door mangrove_trapdoor mangrove_pressure_plate mangrove_button cherry_log cherry_wood stripped_cherry_log "
    "stripped_cherry_wood cherry_planks cherry_stairs cherry_slab cherry_fence cherry_fence_gate cherry_door cherry_trapdoor cherry_pressure_plate "
    "cherry_button pale_oak_log pale_oak_wood stripped_pale_oak_log stripped_pale_oak_wood pale_oak_planks pale_oak_stairs pale_oak_slab pale_oak_fence "
    "pale_oak_fence_gate pale_oak_door pale_oak_trapdoor pale_oak_pressure_plate pale_oak_button poplar_log poplar_wood stripped_poplar_log "
    "stripped_poplar_wood poplar_planks poplar_stairs poplar_slab poplar_fence poplar_fence_gate poplar_door poplar_trapdoor poplar_pressure_plate "
    "poplar_button bamboo_block stripped_bamboo_block bamboo_planks bamboo_mosaic bamboo_stairs bamboo_mosaic_stairs bamboo_slab bamboo_mosaic_slab "
    "bamboo_fence bamboo_fence_gate bamboo_door bamboo_trapdoor bamboo_pressure_plate bamboo_button crimson_stem crimson_hyphae stripped_crimson_stem "
    "stripped_crimson_hyphae crimson_planks crimson_stairs crimson_slab crimson_fence crimson_fence_gate crimson_door crimson_trapdoor "
    "crimson_pressure_plate crimson_button warped_stem warped_hyphae stripped_warped_stem stripped_warped_hyphae warped_planks warped_stairs warped_slab "
    "warped_fence warped_fence_gate warped_door warped_trapdoor warped_pressure_plate warped_button stone stone_stairs stone_slab stone_pressure_plate "
    "stone_button cobblestone cobblestone_stairs cobblestone_slab cobblestone_wall mossy_cobblestone mossy_cobblestone_stairs mossy_cobblestone_slab "
    "mossy_cobblestone_wall smooth_stone smooth_stone_slab stone_bricks cracked_stone_bricks stone_brick_stairs stone_brick_slab stone_brick_wall "
    "chiseled_stone_bricks mossy_stone_bricks mossy_stone_brick_stairs mossy_stone_brick_slab mossy_stone_brick_wall granite granite_stairs granite_slab "
    "granite_wall polished_granite polished_granite_stairs polished_granite_slab diorite diorite_stairs diorite_slab diorite_wall polished_diorite "
    "polished_diorite_stairs polished_diorite_slab andesite andesite_stairs andesite_slab andesite_wall polished_andesite polished_andesite_stairs "
    "polished_andesite_slab deepslate cobbled_deepslate cobbled_deepslate_stairs cobbled_deepslate_slab cobbled_deepslate_wall chiseled_deepslate "
    "polished_deepslate polished_deepslate_stairs polished_deepslate_slab polished_deepslate_wall deepslate_bricks cracked_deepslate_bricks "
    "deepslate_brick_stairs deepslate_brick_slab deepslate_brick_wall deepslate_tiles cracked_deepslate_tiles deepslate_tile_stairs deepslate_tile_slab "
    "deepslate_tile_wall reinforced_deepslate tuff tuff_stairs tuff_slab tuff_wall chiseled_tuff polished_tuff polished_tuff_stairs polished_tuff_slab "
    "polished_tuff_wall tuff_bricks tuff_brick_stairs tuff_brick_slab tuff_brick_wall chiseled_tuff_bricks bricks brick_stairs brick_slab brick_wall "
    "packed_mud mud_bricks mud_brick_stairs mud_brick_slab mud_brick_wall resin_bricks resin_brick_stairs resin_brick_slab resin_brick_wall "
    "chiseled_resin_bricks sandstone sandstone_stairs sandstone_slab sandstone_wall chiseled_sandstone smooth_sandstone smooth_sandstone_stairs "
    "smooth_sandstone_slab cut_sandstone cut_sandstone_slab red_sandstone red_sandstone_stairs red_sandstone_slab red_sandstone_wall chiseled_red_sandstone "
    "smooth_red_sandstone smooth_red_sandstone_stairs smooth_red_sandstone_slab cut_red_sandstone cut_red_sandstone_slab cinnabar cinnabar_stairs "
    "cinnabar_slab cinnabar_wall chiseled_cinnabar polished_cinnabar polished_cinnabar_stairs polished_cinnabar_slab polished_cinnabar_wall cinnabar_bricks "
    "cinnabar_brick_stairs cinnabar_brick_slab cinnabar_brick_wall sulfur sulfur_stairs sulfur_slab sulfur_wall chiseled_sulfur polished_sulfur "
    "polished_sulfur_stairs polished_sulfur_slab polished_sulfur_wall sulfur_bricks sulfur_brick_stairs sulfur_brick_slab sulfur_brick_wall packed_ice "
    "packed_ice_bricks packed_ice_brick_stairs packed_ice_brick_slab packed_ice_brick_wall chiseled_packed_ice snow snow_block snow_bricks "
    "snow_brick_stairs snow_brick_slab snow_brick_wall calcite calcite_pillar calcite_stairs calcite_slab calcite_wall polished_calcite "
    "polished_calcite_stairs polished_calcite_slab polished_calcite_wall polished_calcite_bricks polished_calcite_brick_stairs polished_calcite_brick_slab "
    "polished_calcite_brick_wall sea_lantern prismarine prismarine_stairs prismarine_slab prismarine_wall prismarine_bricks prismarine_brick_stairs "
    "prismarine_brick_slab dark_prismarine dark_prismarine_stairs dark_prismarine_slab netherrack nether_bricks cracked_nether_bricks nether_brick_stairs "
    "nether_brick_slab nether_brick_wall nether_brick_fence chiseled_nether_bricks red_nether_bricks red_nether_brick_stairs red_nether_brick_slab "
    "red_nether_brick_wall basalt smooth_basalt polished_basalt blackstone gilded_blackstone blackstone_stairs blackstone_slab blackstone_wall "
    "chiseled_polished_blackstone polished_blackstone polished_blackstone_stairs polished_blackstone_slab polished_blackstone_wall "
    "polished_blackstone_pressure_plate polished_blackstone_button polished_blackstone_bricks cracked_polished_blackstone_bricks "
    "polished_blackstone_brick_stairs polished_blackstone_brick_slab polished_blackstone_brick_wall end_stone end_stone_bricks end_stone_brick_stairs "
    "end_stone_brick_slab end_stone_brick_wall purpur_block purpur_pillar purpur_stairs purpur_slab coal_block emerald_block lapis_block amethyst_block "
    "redstone_block quartz_block quartz_stairs quartz_slab chiseled_quartz_block quartz_bricks quartz_pillar smooth_quartz smooth_quartz_stairs "
    "smooth_quartz_slab iron_block iron_bars iron_door iron_trapdoor heavy_weighted_pressure_plate iron_chain gold_block light_weighted_pressure_plate "
    "diamond_block netherite_block copper_block exposed_copper weathered_copper oxidized_copper chiseled_copper exposed_chiseled_copper "
    "weathered_chiseled_copper oxidized_chiseled_copper copper_grate exposed_copper_grate weathered_copper_grate oxidized_copper_grate cut_copper "
    "exposed_cut_copper weathered_cut_copper oxidized_cut_copper cut_copper_stairs exposed_cut_copper_stairs weathered_cut_copper_stairs "
    "oxidized_cut_copper_stairs cut_copper_slab exposed_cut_copper_slab weathered_cut_copper_slab oxidized_cut_copper_slab copper_bars exposed_copper_bars "
    "weathered_copper_bars oxidized_copper_bars copper_door exposed_copper_door weathered_copper_door oxidized_copper_door copper_trapdoor "
    "exposed_copper_trapdoor weathered_copper_trapdoor oxidized_copper_trapdoor copper_bulb exposed_copper_bulb weathered_copper_bulb oxidized_copper_bulb "
    "copper_chain exposed_copper_chain weathered_copper_chain oxidized_copper_chain waxed_copper_block waxed_exposed_copper waxed_weathered_copper "
    "waxed_oxidized_copper waxed_chiseled_copper waxed_exposed_chiseled_copper waxed_weathered_chiseled_copper waxed_oxidized_chiseled_copper "
    "waxed_copper_grate waxed_exposed_copper_grate waxed_weathered_copper_grate waxed_oxidized_copper_grate waxed_cut_copper waxed_exposed_cut_copper "
    "waxed_weathered_cut_copper waxed_oxidized_cut_copper waxed_cut_copper_stairs waxed_exposed_cut_copper_stairs waxed_weathered_cut_copper_stairs "
    "waxed_oxidized_cut_copper_stairs waxed_cut_copper_slab waxed_exposed_cut_copper_slab waxed_weathered_cut_copper_slab waxed_oxidized_cut_copper_slab "
    "waxed_copper_bars waxed_exposed_copper_bars waxed_weathered_copper_bars waxed_oxidized_copper_bars waxed_copper_door waxed_exposed_copper_door "
    "waxed_weathered_copper_door waxed_oxidized_copper_door waxed_copper_trapdoor waxed_exposed_copper_trapdoor waxed_weathered_copper_trapdoor "
    "waxed_oxidized_copper_trapdoor waxed_copper_bulb waxed_exposed_copper_bulb waxed_weathered_copper_bulb waxed_oxidized_copper_bulb waxed_copper_chain "
    "waxed_exposed_copper_chain waxed_weathered_copper_chain waxed_oxidized_copper_chain",
    "%_wool %_wool_stairs %_wool_slab %_carpet terracotta %_terracotta %_concrete %_concrete_stairs %_concrete_slab %_concrete_powder %_glazed_terracotta "
    "glass tinted_glass %_stained_glass glass_pane %_stained_glass_pane shulker_box %_shulker_box %_bed %_cushion candle %_candle %_banner",
    "grass_block podzol mycelium dirt_path dirt coarse_dirt rooted_dirt farmland mud clay gravel sand sandstone red_sand red_sandstone ice packed_ice "
    "blue_ice brittle_ice icicle ice_crystal snow_block snow moss_block moss_carpet pale_moss_block pale_moss_carpet pale_hanging_moss stone deepslate "
    "granite diorite andesite calcite tuff dripstone_block pointed_dripstone prismarine cinnabar sulfur sulfur_spike potent_sulfur magma_block obsidian "
    "crying_obsidian netherrack crimson_nylium warped_nylium soul_sand soul_soil bone_block blackstone basalt smooth_basalt end_stone coal_ore "
    "deepslate_coal_ore emerald_ore deepslate_emerald_ore lapis_ore deepslate_lapis_ore redstone_ore deepslate_redstone_ore iron_ore deepslate_iron_ore "
    "copper_ore deepslate_copper_ore gold_ore deepslate_gold_ore diamond_ore deepslate_diamond_ore nether_gold_ore nether_quartz_ore ancient_debris "
    "raw_iron_block raw_copper_block raw_gold_block glowstone amethyst_block budding_amethyst small_amethyst_bud medium_amethyst_bud large_amethyst_bud "
    "amethyst_cluster oak_log spruce_log birch_log jungle_log acacia_log dark_oak_log mangrove_log mangrove_roots muddy_mangrove_roots cherry_log "
    "pale_oak_log poplar_log mushroom_stem crimson_stem warped_stem oak_leaves spruce_leaves birch_leaves jungle_leaves acacia_leaves dark_oak_leaves "
    "mangrove_leaves cherry_leaves pale_oak_leaves red_poplar_leaves orange_poplar_leaves yellow_poplar_leaves azalea_leaves flowering_azalea_leaves "
    "brown_mushroom_block red_mushroom_block nether_wart_block warped_wart_block shroomlight oak_sapling spruce_sapling birch_sapling jungle_sapling "
    "acacia_sapling dark_oak_sapling mangrove_propagule cherry_sapling pale_oak_sapling poplar_sapling azalea flowering_azalea brown_mushroom red_mushroom "
    "shelf_mushroom crimson_fungus warped_fungus short_grass fern short_dry_grass bush red_shrub dead_bush dandelion poppy blue_orchid allium azure_bluet "
    "red_tulip orange_tulip white_tulip pink_tulip oxeye_daisy cornflower lily_of_the_valley torchflower cactus_flower closed_eyeblossom open_eyeblossom "
    "wither_rose pink_petals wildflowers leaf_litter spore_blossom firefly_bush bamboo sugar_cane cactus vine glow_lichen hanging_roots tall_grass "
    "large_fern tall_dry_grass sunflower lilac rose_bush peony pitcher_plant big_dripleaf small_dripleaf crimson_roots warped_roots nether_sprouts "
    "weeping_vines twisting_vines chorus_plant chorus_flower frogspawn turtle_egg sniffer_egg dried_ghast wheat_seeds cocoa_beans pumpkin_seeds melon_seeds "
    "beetroot_seeds torchflower_seeds pitcher_pod glow_berries sweet_berries nether_wart lily_pad seagrass sea_pickle kelp dried_kelp_block "
    "tube_coral_block brain_coral_block bubble_coral_block fire_coral_block horn_coral_block dead_tube_coral_block dead_brain_coral_block "
    "dead_bubble_coral_block dead_fire_coral_block dead_horn_coral_block tube_coral brain_coral bubble_coral fire_coral horn_coral dead_tube_coral "
    "dead_brain_coral dead_bubble_coral dead_fire_coral dead_horn_coral tube_coral_fan brain_coral_fan bubble_coral_fan fire_coral_fan horn_coral_fan "
    "dead_tube_coral_fan dead_brain_coral_fan dead_bubble_coral_fan dead_fire_coral_fan dead_horn_coral_fan sponge wet_sponge melon pumpkin carved_pumpkin "
    "jack_o_lantern hay_block bee_nest honeycomb_block slime_block honey_block resin_block ochre_froglight verdant_froglight pearlescent_froglight sculk "
    "sculk_vein sculk_catalyst sculk_shrieker sculk_sensor cobweb bedrock",
    "torch soul_torch copper_torch redstone_torch lantern soul_lantern copper_lantern exposed_copper_lantern weathered_copper_lantern "
    "oxidized_copper_lantern waxed_copper_lantern waxed_exposed_copper_lantern waxed_weathered_copper_lantern waxed_oxidized_copper_lantern iron_chain "
    "copper_chain exposed_copper_chain weathered_copper_chain oxidized_copper_chain waxed_copper_chain waxed_exposed_copper_chain "
    "waxed_weathered_copper_chain waxed_oxidized_copper_chain end_rod sea_lantern redstone_lamp copper_bulb exposed_copper_bulb weathered_copper_bulb "
    "oxidized_copper_bulb waxed_copper_bulb waxed_exposed_copper_bulb waxed_weathered_copper_bulb waxed_oxidized_copper_bulb glowstone shroomlight "
    "ochre_froglight verdant_froglight pearlescent_froglight crying_obsidian glow_lichen magma_block crafting_table stonecutter cartography_table "
    "fletching_table smithing_table grindstone loom furnace smoker blast_furnace campfire soul_campfire anvil chipped_anvil damaged_anvil composter "
    "note_block jukebox enchanting_table end_crystal brewing_stand cauldron bell beacon conduit lodestone ladder scaffolding bee_nest beehive "
    "suspicious_sand suspicious_gravel lightning_rod exposed_lightning_rod weathered_lightning_rod oxidized_lightning_rod waxed_lightning_rod "
    "waxed_exposed_lightning_rod waxed_weathered_lightning_rod waxed_oxidized_lightning_rod flower_pot decorated_pot armor_stand item_frame glow_item_frame "
    "painting bookshelf chiseled_bookshelf oak_shelf spruce_shelf birch_shelf jungle_shelf acacia_shelf dark_oak_shelf mangrove_shelf cherry_shelf "
    "pale_oak_shelf poplar_shelf bamboo_shelf crimson_shelf warped_shelf lectern tinted_glass oak_sign oak_hanging_sign spruce_sign spruce_hanging_sign "
    "birch_sign birch_hanging_sign jungle_sign jungle_hanging_sign acacia_sign acacia_hanging_sign dark_oak_sign dark_oak_hanging_sign mangrove_sign "
    "mangrove_hanging_sign cherry_sign cherry_hanging_sign pale_oak_sign pale_oak_hanging_sign poplar_sign poplar_hanging_sign bamboo_sign "
    "bamboo_hanging_sign crimson_sign crimson_hanging_sign warped_sign warped_hanging_sign chest copper_chest exposed_copper_chest weathered_copper_chest "
    "oxidized_copper_chest waxed_copper_chest waxed_exposed_copper_chest waxed_weathered_copper_chest waxed_oxidized_copper_chest barrel ender_chest "
    "shulker_box %_shulker_box respawn_anchor %_bed straw_bed candle %_candle %_banner skeleton_skull wither_skeleton_skull player_head zombie_head "
    "creeper_head piglin_head dragon_head dragon_egg end_portal_frame vault ender_eye copper_golem_statue exposed_copper_golem_statue "
    "weathered_copper_golem_statue oxidized_copper_golem_statue waxed_copper_golem_statue waxed_exposed_copper_golem_statue "
    "waxed_weathered_copper_golem_statue waxed_oxidized_copper_golem_statue infested_stone infested_cobblestone infested_stone_bricks "
    "infested_mossy_stone_bricks infested_cracked_stone_bricks infested_chiseled_stone_bricks infested_deepslate",
    "redstone redstone_torch redstone_block repeater comparator target waxed_copper_bulb waxed_exposed_copper_bulb waxed_weathered_copper_bulb "
    "waxed_oxidized_copper_bulb lever oak_button stone_button oak_pressure_plate stone_pressure_plate light_weighted_pressure_plate "
    "heavy_weighted_pressure_plate sculk_sensor calibrated_sculk_sensor sculk_shrieker amethyst_block white_wool tripwire_hook string lectern "
    "daylight_detector waxed_lightning_rod piston sticky_piston slime_block honey_block dispenser dropper crafter hopper chest waxed_copper_chest barrel "
    "chiseled_bookshelf oak_shelf furnace trapped_chest jukebox decorated_pot observer note_block composter cauldron rail powered_rail detector_rail "
    "activator_rail minecart hopper_minecart chest_minecart furnace_minecart tnt_minecart oak_chest_boat bamboo_chest_raft oak_door iron_door "
    "oak_fence_gate oak_trapdoor iron_trapdoor tnt redstone_lamp bell big_dripleaf armor_stand redstone_ore",
    "wooden_shovel wooden_pickaxe wooden_axe wooden_hoe stone_shovel stone_pickaxe stone_axe stone_hoe copper_shovel copper_pickaxe copper_axe copper_hoe "
    "iron_shovel iron_pickaxe iron_axe iron_hoe golden_shovel golden_pickaxe golden_axe golden_hoe diamond_shovel diamond_pickaxe diamond_axe diamond_hoe "
    "netherite_shovel netherite_pickaxe netherite_axe netherite_hoe bucket water_bucket cod_bucket salmon_bucket tropical_fish_bucket pufferfish_bucket "
    "axolotl_bucket tadpole_bucket sulfur_cube_bucket lava_bucket powder_snow_bucket milk_bucket fishing_rod flint_and_steel fire_charge bone_meal shears "
    "brush name_tag lead bundle white_bundle orange_bundle magenta_bundle light_blue_bundle yellow_bundle lime_bundle pink_bundle gray_bundle "
    "light_gray_bundle cyan_bundle purple_bundle blue_bundle brown_bundle green_bundle red_bundle black_bundle compass recovery_compass clock spyglass map "
    "writable_book wind_charge ender_pearl ender_eye elytra firework_rocket saddle white_harness orange_harness magenta_harness light_blue_harness "
    "yellow_harness lime_harness pink_harness gray_harness light_gray_harness cyan_harness purple_harness blue_harness brown_harness green_harness "
    "red_harness black_harness carrot_on_a_stick warped_fungus_on_a_stick oak_boat oak_chest_boat spruce_boat spruce_chest_boat birch_boat birch_chest_boat "
    "jungle_boat jungle_chest_boat acacia_boat acacia_chest_boat dark_oak_boat dark_oak_chest_boat mangrove_boat mangrove_chest_boat cherry_boat "
    "cherry_chest_boat pale_oak_boat pale_oak_chest_boat poplar_boat poplar_chest_boat bamboo_raft bamboo_chest_raft rail powered_rail detector_rail "
    "activator_rail minecart hopper_minecart chest_minecart furnace_minecart tnt_minecart goat_horn music_disc_13 music_disc_cat music_disc_blocks "
    "music_disc_chirp music_disc_far music_disc_mall music_disc_mellohi music_disc_stal music_disc_strad music_disc_ward music_disc_11 "
    "music_disc_creator_music_box music_disc_wait music_disc_creator music_disc_precipice music_disc_otherside music_disc_relic music_disc_5 "
    "music_disc_pigstep music_disc_tears music_disc_lava_chicken music_disc_bounce music_disc_flurry",
    "wooden_sword stone_sword copper_sword iron_sword golden_sword diamond_sword netherite_sword wooden_spear stone_spear copper_spear iron_spear "
    "golden_spear diamond_spear netherite_spear wooden_axe stone_axe copper_axe iron_axe golden_axe diamond_axe netherite_axe trident mace shield "
    "leather_helmet leather_chestplate leather_leggings leather_boots copper_helmet copper_chestplate copper_leggings copper_boots chainmail_helmet "
    "chainmail_chestplate chainmail_leggings chainmail_boots iron_helmet iron_chestplate iron_leggings iron_boots golden_helmet golden_chestplate "
    "golden_leggings golden_boots diamond_helmet diamond_chestplate diamond_leggings diamond_boots netherite_helmet netherite_chestplate netherite_leggings "
    "netherite_boots turtle_helmet leather_horse_armor copper_horse_armor iron_horse_armor golden_horse_armor diamond_horse_armor netherite_horse_armor "
    "wolf_armor copper_nautilus_armor iron_nautilus_armor golden_nautilus_armor diamond_nautilus_armor netherite_nautilus_armor totem_of_undying tnt "
    "end_crystal snowball ice_ball egg brown_egg blue_egg wind_charge bow crossbow firework_rocket arrow spectral_arrow tipped_arrow",
    "apple golden_apple enchanted_golden_apple melon_slice sweet_berries glow_berries chorus_fruit carrot golden_carrot potato baked_potato "
    "poisonous_potato beetroot golden_dandelion dried_kelp beef cooked_beef porkchop cooked_porkchop mutton cooked_mutton chicken cooked_chicken rabbit "
    "cooked_rabbit cod cooked_cod salmon cooked_salmon tropical_fish pufferfish bread cookie cake pumpkin_pie rotten_flesh spider_eye mushroom_stew "
    "beetroot_soup rabbit_stew suspicious_stew milk_bucket honey_bottle ominous_bottle potion splash_potion lingering_potion",
    "coal charcoal emerald lapis_lazuli amethyst_shard quartz raw_copper raw_iron raw_gold diamond ancient_debris copper_nugget iron_nugget gold_nugget "
    "copper_ingot iron_ingot gold_ingot netherite_scrap netherite_ingot stick flint wheat bone bone_meal string feather snowball ice_ball egg brown_egg "
    "blue_egg leather rabbit_hide honeycomb resin_clump ink_sac glow_ink_sac turtle_scute armadillo_scute slime_ball clay_ball prismarine_shard "
    "prismarine_crystals nautilus_shell heart_of_the_sea fire_charge blaze_rod breeze_rod heavy_core nether_star ender_pearl ender_eye shulker_shell "
    "popped_chorus_fruit echo_shard disc_fragment_5 white_dye orange_dye magenta_dye light_blue_dye yellow_dye lime_dye pink_dye gray_dye light_gray_dye "
    "cyan_dye purple_dye blue_dye brown_dye green_dye red_dye black_dye bowl brick nether_brick resin_brick paper book firework_star glass_bottle "
    "nether_wart redstone glowstone_dust gunpowder dragon_breath fermented_spider_eye blaze_powder sugar rabbit_foot glistering_melon_slice spider_eye "
    "pufferfish magma_cream golden_carrot ghast_tear turtle_helmet phantom_membrane field_masoned_banner_pattern bordure_indented_banner_pattern "
    "flower_banner_pattern creeper_banner_pattern skull_banner_pattern mojang_banner_pattern globe_banner_pattern piglin_banner_pattern flow_banner_pattern "
    "guster_banner_pattern angler_pottery_sherd archer_pottery_sherd arms_up_pottery_sherd blade_pottery_sherd brewer_pottery_sherd burn_pottery_sherd "
    "danger_pottery_sherd explorer_pottery_sherd flow_pottery_sherd friend_pottery_sherd guster_pottery_sherd heart_pottery_sherd heartbreak_pottery_sherd "
    "howl_pottery_sherd miner_pottery_sherd mourner_pottery_sherd plenty_pottery_sherd prize_pottery_sherd scrape_pottery_sherd sheaf_pottery_sherd "
    "shelter_pottery_sherd skull_pottery_sherd snort_pottery_sherd netherite_upgrade_smithing_template sentry_armor_trim_smithing_template "
    "vex_armor_trim_smithing_template wild_armor_trim_smithing_template coast_armor_trim_smithing_template dune_armor_trim_smithing_template "
    "wayfinder_armor_trim_smithing_template raiser_armor_trim_smithing_template shaper_armor_trim_smithing_template host_armor_trim_smithing_template "
    "ward_armor_trim_smithing_template silence_armor_trim_smithing_template tide_armor_trim_smithing_template snout_armor_trim_smithing_template "
    "rib_armor_trim_smithing_template eye_armor_trim_smithing_template spire_armor_trim_smithing_template flow_armor_trim_smithing_template "
    "bolt_armor_trim_smithing_template experience_bottle trial_key ominous_trial_key enchanted_book",
    "spawner trial_spawner creaking_heart chicken_spawn_egg cow_spawn_egg pig_spawn_egg sheep_spawn_egg camel_spawn_egg donkey_spawn_egg horse_spawn_egg "
    "mule_spawn_egg cat_spawn_egg parrot_spawn_egg wolf_spawn_egg armadillo_spawn_egg bat_spawn_egg bee_spawn_egg fox_spawn_egg goat_spawn_egg "
    "llama_spawn_egg ocelot_spawn_egg panda_spawn_egg polar_bear_spawn_egg rabbit_spawn_egg axolotl_spawn_egg cod_spawn_egg dolphin_spawn_egg "
    "frog_spawn_egg glow_squid_spawn_egg nautilus_spawn_egg pufferfish_spawn_egg salmon_spawn_egg squid_spawn_egg tadpole_spawn_egg tropical_fish_spawn_egg "
    "turtle_spawn_egg allay_spawn_egg mooshroom_spawn_egg sniffer_spawn_egg sulfur_cube_spawn_egg copper_golem_spawn_egg iron_golem_spawn_egg "
    "snow_golem_spawn_egg trader_llama_spawn_egg villager_spawn_egg wandering_trader_spawn_egg bogged_spawn_egg camel_husk_spawn_egg drowned_spawn_egg "
    "frostbite_spawn_egg husk_spawn_egg parched_spawn_egg skeleton_spawn_egg skeleton_horse_spawn_egg stray_spawn_egg zombie_spawn_egg "
    "zombie_horse_spawn_egg zombie_nautilus_spawn_egg zombie_villager_spawn_egg cave_spider_spawn_egg spider_spawn_egg breeze_spawn_egg creaking_spawn_egg "
    "creeper_spawn_egg elder_guardian_spawn_egg guardian_spawn_egg phantom_spawn_egg silverfish_spawn_egg slime_spawn_egg warden_spawn_egg witch_spawn_egg "
    "evoker_spawn_egg pillager_spawn_egg ravager_spawn_egg vex_spawn_egg vindicator_spawn_egg blaze_spawn_egg ghast_spawn_egg happy_ghast_spawn_egg "
    "hoglin_spawn_egg magma_cube_spawn_egg piglin_spawn_egg piglin_brute_spawn_egg strider_spawn_egg wither_skeleton_spawn_egg zoglin_spawn_egg "
    "zombified_piglin_spawn_egg enderman_spawn_egg endermite_spawn_egg shulker_spawn_egg"};
static const char STACK1[] =
    " music_disc_ _sword _pickaxe _axe _shovel _hoe _spear _helmet _chestplate _leggings _boots _horse_armor _nautilus_armor _banner_pattern _shulker_box "
    "_bundle _boat _raft _minecart _harness _bed axolotl_bucket beetroot_soup bow brush bundle cake carrot_on_a_stick cod_bucket crossbow elytra "
    "enchanted_book fishing_rod flint_and_steel goat_horn lava_bucket lingering_potion mace milk_bucket minecart mushroom_stew potion powder_snow_bucket "
    "pufferfish_bucket rabbit_stew saddle salmon_bucket shears shield shulker_box splash_potion spyglass sulfur_cube_bucket suspicious_stew tadpole_bucket "
    "totem_of_undying trident tropical_fish_bucket warped_fungus_on_a_stick water_bucket wolf_armor writable_book ", STACK16[] =
    " _sign _banner _cushion armor_stand blue_egg brown_egg bucket egg ender_pearl honey_bottle ice_ball snowball straw_bed ";
static const char *const RARITY[] = {
    " conduit chainmail_helmet chainmail_chestplate chainmail_leggings chainmail_boots recovery_compass experience_bottle skeleton_skull player_head "
    "zombie_head creeper_head piglin_head dragon_breath totem_of_undying music_disc_13 music_disc_cat music_disc_blocks music_disc_bounce music_disc_chirp "
    "music_disc_creator_music_box music_disc_far music_disc_flurry music_disc_mall music_disc_mellohi music_disc_stal music_disc_strad music_disc_ward "
    "music_disc_11 music_disc_wait music_disc_relic music_disc_5 music_disc_precipice music_disc_tears disc_fragment_5 nautilus_shell heart_of_the_sea "
    "creeper_banner_pattern piglin_banner_pattern goat_horn echo_shard netherite_upgrade_smithing_template sentry_armor_trim_smithing_template "
    "dune_armor_trim_smithing_template coast_armor_trim_smithing_template wild_armor_trim_smithing_template tide_armor_trim_smithing_template "
    "snout_armor_trim_smithing_template rib_armor_trim_smithing_template wayfinder_armor_trim_smithing_template shaper_armor_trim_smithing_template "
    "raiser_armor_trim_smithing_template host_armor_trim_smithing_template flow_armor_trim_smithing_template bolt_armor_trim_smithing_template "
    "angler_pottery_sherd archer_pottery_sherd arms_up_pottery_sherd blade_pottery_sherd brewer_pottery_sherd burn_pottery_sherd danger_pottery_sherd "
    "explorer_pottery_sherd flow_pottery_sherd friend_pottery_sherd guster_pottery_sherd heart_pottery_sherd heartbreak_pottery_sherd howl_pottery_sherd "
    "miner_pottery_sherd mourner_pottery_sherd plenty_pottery_sherd prize_pottery_sherd scrape_pottery_sherd sheaf_pottery_sherd shelter_pottery_sherd "
    "skull_pottery_sherd snort_pottery_sherd ominous_bottle ",
    " beacon enchanted_golden_apple wither_skeleton_skull nether_star enchanted_book music_disc_creator music_disc_lava_chicken music_disc_otherside "
    "music_disc_pigstep trident skull_banner_pattern mojang_banner_pattern flow_banner_pattern guster_banner_pattern ward_armor_trim_smithing_template "
    "eye_armor_trim_smithing_template vex_armor_trim_smithing_template spire_armor_trim_smithing_template ",
    " heavy_core dragon_egg elytra mace dragon_head silence_armor_trim_smithing_template "};

typedef struct { int layer, x, y, n; const u8 *px; } Cell;

typedef struct { const char *name; int block; u8 stack, rare; bool block_item; } Item;

static Item item[2048];
static int nitem, ntab[10];
static u16 tab_items[10][768], item_hash[4096], *item_of;

static int item_find(const char *name) {
    for (u32 h = hash(name, strlen(name)) % LEN(item_hash); item_hash[h]; h = (h + 1) % LEN(item_hash))
        if (!strcmp(item[item_hash[h] - 1].name, name)) return item_hash[h] - 1;
    return -1;
}

static bool listed(const char *list, const char *name, bool tails) {
    size_t n = strlen(name);
    for (const char *w = list; *(w += strspn(w, " "));) {
        size_t l = strcspn(w, " ");
        if ((l == n && !memcmp(w, name, n)) || (tails && *w == '_' && l < n && !memcmp(name + n - l, w, l)) || (tails && w[l - 1] == '_' && l < n && !memcmp(name, w, l))) return true;
        w += l;
    }
    return false;
}

static int item_add(const char *name) {
    static const char *const alias[][2] = {{"redstone", "redstone_wire"}, {"string", "tripwire"}, {"wheat_seeds", "wheat"}, {"carrot", "carrots"}, {"potato", "potatoes"}, {"beetroot_seeds", "beetroots"}, {"melon_seeds", "melon_stem"},
                                           {"pumpkin_seeds", "pumpkin_stem"}, {"cocoa_beans", "cocoa"}, {"sweet_berries", "sweet_berry_bush"}, {"glow_berries", "cave_vines"}, {"torchflower_seeds", "torchflower_crop"},
                                           {"pitcher_pod", "pitcher_crop"}, {"water_bucket", "water"}, {"lava_bucket", "lava"}, {"powder_snow_bucket", "powder_snow"}};
    int i = item_find(name);
    if (i >= 0) return i;
    if (nitem == LEN(item)) die("too many items");
    const char *b = name;
    for (int k = 0; k < LEN(alias); k++) if (!strcmp(alias[k][0], name)) b = alias[k][1];
    Item *t = item + nitem;
    *t = (Item){fmt("%s", name), -1, listed(STACK1, name, true) ? 1 : listed(STACK16, name, true) ? 16 : 64, 0, b == name};
    for (int k = 0; k < nblk && t->block < 0; k++) if (!strcmp(blk[k].name, b)) t->block = k;
    for (int k = 0; k < LEN(RARITY); k++) if (listed(RARITY[k], name, false)) t->rare = k + 1;
    u32 h = hash(name, strlen(name)) % LEN(item_hash);
    while (item_hash[h]) h = (h + 1) % LEN(item_hash);
    item_hash[h] = ++nitem;
    if (t->block >= 0 && !item_of[t->block]) item_of[t->block] = nitem;
    return nitem - 1;
}

static void items_init(void) {
    static const char *const dye[] = {"white", "light_gray", "gray", "black", "brown", "red", "orange", "yellow", "lime", "green", "cyan", "light_blue", "blue", "purple", "magenta", "pink"};
    item_of = xalloc(nblk * sizeof *item_of);
    for (int t = 0; t < LEN(TAB_ITEMS); t++)
        for (const char *w = TAB_ITEMS[t]; *w; w += strspn(w, " ")) {
            int l = strcspn(w, " ");
            for (int k = 0; k < (*w == '%' ? 16 : 1); k++) {
                char *n = *w == '%' ? fmt("%s%.*s", dye[k], l - 1, w + 1) : fmt("%.*s", l, w);
                if (ntab[t] == LEN(*tab_items)) die("creative tab is too large");
                tab_items[t][ntab[t]++] = item_add(n);
                free(n);
            }
            w += l;
        }
    for (int i = 0; i < nblk; i++) {
        char *p = fmt("assets/minecraft/items/%s.json", blk[i].name), *s = item_of[i] || blk[i].flags & F_AIR ? nullptr : jar_get(p, nullptr);
        if (s) item_add(blk[i].name);
        free(p), free(s);
    }
}

static const char *item_name(int i) {
    const char *k = strf("%s.minecraft.%s", item[i].block >= 0 && item[i].block_item ? "block" : "item", item[i].name), *s = tr(k);
    return s != k ? s : tr(strf("item.minecraft.%s", item[i].name));
}

static int block_item(int b) {
    char n[64];
    if (item_of[b]) return item_of[b] - 1;
    snprintf(n, sizeof n, "%s", blk[b].name);
    char *w = strstr(n, "wall_");
    if (w) memmove(w, w + 5, strlen(w + 5) + 1);
    return item_find(n);
}

typedef struct { float m[3][4]; } Mat;
typedef struct { const u8 *px; int w, h; } Pix;
typedef struct { u8 *px; float *z; int n; bool flat; Arena mem; } Icon;

static const Mat UNIT = {{{1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}}};

static Mat mul(Mat a, Mat b) {
    Mat o;
    for (int i = 0; i < 3; i++)
        for (int k = 0; k < 4; k++) o.m[i][k] = a.m[i][0] * b.m[0][k] + a.m[i][1] * b.m[1][k] + a.m[i][2] * b.m[2][k] + (k == 3 ? a.m[i][3] : 0);
    return o;
}

static Mat moved(float x, float y, float z) { return (Mat){{{1, 0, 0, x}, {0, 1, 0, y}, {0, 0, 1, z}}}; }
static Mat scaled(float x, float y, float z) { return (Mat){{{x, 0, 0, 0}, {0, y, 0, 0}, {0, 0, z, 0}}}; }

static Mat turned(int ax, float rad) {
    Mat o = UNIT;
    int a = (ax + 1) % 3, b = (ax + 2) % 3;
    o.m[a][a] = o.m[b][b] = cosf(rad), o.m[b][a] = sinf(rad), o.m[a][b] = -o.m[b][a];
    return o;
}

static void put3(const Mat *m, const float *p, float *o) {
    for (int i = 0; i < 3; i++) o[i] = m->m[i][0] * p[0] + m->m[i][1] * p[1] + m->m[i][2] * p[2] + m->m[i][3];
}

static void vec(const J *j, const char *k, float *o) {
    int i = 0;
    j = jget(j, k);
    for (j = j ? j->kid : nullptr; j && i < 4; j = j->next) o[i++] = j->n;
}

static void raster(Icon *c, const Mat *m, const float p[4][3], const float uv[4][2], Pix t, u32 tint) {
    static const float lamp[2][3] = {{.2f, 1, -.7f}, {-.2f, 1, .7f}};
    float v[4][3], n[3], lit = .4f;
    for (int i = 0; i < 4; i++) put3(m, p[i], v[i]);
    float a[3], b[3];
    for (int i = 0; i < 3; i++) a[i] = v[1][i] - v[0][i], b[i] = v[3][i] - v[0][i];
    for (int i = 0; i < 3; i++) n[i] = a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3];
    float len = sqrtf(n[0] * n[0] + n[1] * n[1] + n[2] * n[2]), det = a[0] * b[1] - a[1] * b[0], s = c->n / 16.f;
    if (det < 1e-5f) return;
    Mat turn = c->flat ? mul(turned(1, -.3926991f), turned(0, 2.3561945f)) : mul(scaled(1, -1, 1), mul(mul(turned(1, 1.0821041f), turned(0, 3.2375858f)), mul(turned(1, -.3926991f), turned(0, 2.3561945f))));
    for (int k = 0; k < 2; k++) {
        float l[3], d = 0;
        put3(&turn, lamp[k], l);
        for (int i = 0; i < 3; i++) d += l[i] * n[i] * (i == 1 ? -1 : 1);
        lit += MAX(d / len / sqrtf(1.53f), 0) * .6f;
    }
    lit = MIN(lit, 1);
    float lo[2] = {INFINITY, INFINITY}, hi[2] = {-INFINITY, -INFINITY};
    for (int i = 0; i < 4; i++)
        for (int k = 0; k < 2; k++) {
            float q = k ? (8 - v[i][1]) * s : (8 + v[i][0]) * s;
            lo[k] = MIN(lo[k], q), hi[k] = MAX(hi[k], q);
        }
    for (int y = MAX((int)lo[1], 0); y < MIN((int)hi[1] + 1, c->n); y++)
        for (int x = MAX((int)lo[0], 0); x < MIN((int)hi[0] + 1, c->n); x++) {
            float px = (x + .5f) / s - 8 - v[0][0], py = 8 - (y + .5f) / s - v[0][1], f = (px * b[1] - py * b[0]) / det, g = (a[0] * py - a[1] * px) / det, z = v[0][2] + f * a[2] + g * b[2];
            if (f < 0 || f >= 1 || g < 0 || g >= 1 || z < c->z[y * c->n + x]) continue;
            int tx = CLAMP((int)((uv[0][0] + f * (uv[1][0] - uv[0][0]) + g * (uv[3][0] - uv[0][0])) * t.w), 0, t.w - 1), ty = CLAMP((int)((uv[0][1] + f * (uv[1][1] - uv[0][1]) + g * (uv[3][1] - uv[0][1])) * t.h), 0, t.h - 1);
            const u8 *q = t.px + (ty * t.w + tx) * 4;
            u8 *o = c->px + (y * c->n + x) * 4;
            if (q[3] < 26) continue;
            float al = q[3] / 255.f, un = o[3] / 255.f * (1 - al), sum = al + un;
            for (int i = 0; i < 3; i++) o[i] = (q[i] * lit * (tint >> (16 - 8 * i) & 255) / 255 * al + o[i] * un) / sum + .5f;
            o[3] = sum * 255 + .5f, c->z[y * c->n + x] = z;
        }
}

static const J *model_key(Arena *a, const char *id, const char *k, const char *sub) {
    for (int g = 0; id && g < 16; g++) {
        const J *m = jar_json(a, "assets/minecraft/models/%s.json", id), *v = jget(m, k);
        if (v && sub) v = jget(v, sub);
        if (v) return v;
        id = js(m, "parent");
    }
    return nullptr;
}

typedef struct { short tex, u, v; float at[3], size[3], off[3], rot[3], grow; bool faces; } Cube;

static void cube(Icon *c, const Mat *m, const Cube *q, Pix t, u32 tint) {
    static const u8 face[6][4] = {{5, 4, 0, 1}, {2, 3, 7, 6}, {0, 4, 7, 3}, {1, 0, 3, 2}, {5, 1, 2, 6}, {4, 5, 6, 7}};
    float w = q->size[0], h = q->size[1], d = q->size[2], u = q->u, v = q->v, p[8][3];
    float at[6][4] = {{u + d, v, u + d + w, v + d}, {u + d + w, v + d, u + d + w + w, v}, {u, v + d, u + d, v + d + h}, {u + d, v + d, u + d + w, v + d + h}, {u + d + w, v + d, u + d + w + d, v + d + h}, {u + d + w + d, v + d, u + d + w + d + w, v + d + h}};
    for (int i = 0; i < 8; i++) {
        bool on[3] = {((i & 3) == 1) || ((i & 3) == 2), i >> 1 & 1, i >> 2};
        for (int k = 0; k < 3; k++) p[i][k] = q->at[k] + (on[k] ? q->size[k] + q->grow : -q->grow);
    }
    Mat x = mul(mul(*m, scaled(1 / 16.f, 1 / 16.f, 1 / 16.f)), mul(moved(q->off[0], q->off[1], q->off[2]), mul(turned(2, q->rot[2]), mul(turned(1, q->rot[1]), turned(0, q->rot[0])))));
    for (int f = 0; f < 6; f++) {
        float o[4][3], s[4][2];
        if (q->faces && f != 3) continue;
        for (int i = 0; i < 4; i++) {
            memcpy(o[i], p[face[f][i]], sizeof *o);
            s[i][0] = at[f][i == 0 || i == 3 ? 2 : 0] / t.w, s[i][1] = at[f][i < 2 ? 1 : 3] / t.h;
        }
        raster(c, &x, o, s, t, tint);
    }
}

static const Cube CHEST[] = {{0, 0, 19, {1, 0, 1}, {14, 10, 14}}, {0, 0, 0, {1, 0, 0}, {14, 5, 14}, {0, 9, 1}}, {0, 0, 0, {7, -2, 14}, {2, 4, 1}, {0, 9, 1}}};
static const Cube SHULKER[] = {{0, 0, 28, {-8, -8, -8}, {16, 8, 16}, {0, 24, 0}}, {0, 0, 0, {-8, -16, -8}, {16, 12, 16}, {0, 24, 0}}};
static const Cube SKULL[] = {{0, 0, 0, {-4, -8, -4}, {8, 8, 8}}, {0, 32, 0, {-4, -8, -4}, {8, 8, 8}, .grow = .25f}};
static const Cube PIGLIN[] = {{0, 0, 0, {-5, -8, -4}, {10, 8, 8}}, {0, 31, 1, {-2, -4, -5}, {4, 4, 1}}, {0, 2, 4, {2, -2, -5}, {1, 2, 1}}, {0, 2, 0, {-3, -2, -5}, {1, 2, 1}},
                              {0, 51, 6, {0, 0, -2}, {1, 5, 4}, {4.5f, -6, 0}, {0, 0, -.5235988f}}, {0, 39, 6, {-1, 0, -2}, {1, 5, 4}, {-4.5f, -6, 0}, {0, 0, .5235988f}}};
static const Cube SHIELD[] = {{0, 0, 0, {-6, -11, -2}, {12, 22, 1}}, {0, 26, 0, {-1, -3, -1}, {2, 6, 6}}};
static const Cube CONDUIT[] = {{0, 0, 0, {-3, -3, -3}, {6, 6, 6}}};
static const Cube BANNER[] = {{0, 44, 0, {-1, -42, -1}, {2, 42, 2}}, {0, 0, 42, {-10, -44, -1}, {20, 2, 2}}, {0, 0, 0, {-10, 0, -2}, {20, 40, 1}, {0, -44, 0}}, {1, 0, 0, {-10, 0, -2}, {20, 40, 1}, {0, -44, 0}}};
static const Cube POT[] = {{0, 0, 0, {4, 17, 4}, {8, 3, 8}, {0, 37, 16}, {(float)M_PI, 0, 0}, -.1f}, {0, 0, 5, {5, 20, 5}, {6, 1, 6}, {0, 37, 16}, {(float)M_PI, 0, 0}, .2f}, {0, -14, 13, {0, 0, 0}, {14, 0, 14}, {1, 16, 1}}, {0, -14, 13, {0, 0, 0}, {14, 0, 14}, {1, 0, 1}},
                           {1, 1, 0, {0, 0, 0}, {14, 16, 0}, {15, 16, 1}, {0, 0, (float)M_PI}, .faces = true}, {1, 1, 0, {0, 0, 0}, {14, 16, 0}, {1, 16, 1}, {0, -(float)M_PI_2, (float)M_PI}, .faces = true},
                           {1, 1, 0, {0, 0, 0}, {14, 16, 0}, {15, 16, 15}, {0, (float)M_PI_2, (float)M_PI}, .faces = true}, {1, 1, 0, {0, 0, 0}, {14, 16, 0}, {1, 16, 15}, {(float)M_PI, 0, 0}, .faces = true}};

static void special(Icon *c, const Mat *m, const J *j) {
    static const struct { const char *type, *kind, *tex[2]; const Cube *q; int n; } S[] = {
        {"chest", nullptr, {"chest/"}, CHEST, 3}, {"shulker_box", nullptr, {"shulker/"}, SHULKER, 2}, {"head", "skeleton", {"skeleton/skeleton"}, SKULL, 1}, {"head", "wither_skeleton", {"skeleton/wither_skeleton"}, SKULL, 1},
        {"head", "zombie", {"zombie/zombie"}, SKULL, 2}, {"head", "creeper", {"creeper/creeper"}, SKULL, 1}, {"head", "piglin", {"piglin/piglin"}, PIGLIN, 6}, {"player_head", nullptr, {"player/wide/steve"}, SKULL, 2},
        {"shield", nullptr, {"shield/shield_base_nopattern"}, SHIELD, 2}, {"conduit", nullptr, {"conduit/base"}, CONDUIT, 1}, {"banner", nullptr, {"banner/banner_base", "banner/base"}, BANNER, 4},
        {"decorated_pot", nullptr, {"decorated_pot/decorated_pot_base", "decorated_pot/decorated_pot_side"}, POT, 8}};
    static const struct { const char *name; u32 rgb; } DYE[] = {{"white", 0xf9fffe}, {"orange", 0xf9801d}, {"magenta", 0xc74ebd}, {"light_blue", 0x3ab3da}, {"yellow", 0xfed83d}, {"lime", 0x80c71f}, {"pink", 0xf38baa}, {"gray", 0x474f52},
                                                                {"light_gray", 0x9d9d97}, {"cyan", 0x169c9c}, {"purple", 0x8932b8}, {"blue", 0x3c44aa}, {"brown", 0x835432}, {"green", 0x5e7c16}, {"red", 0xb02e26}, {"black", 0x1d1d21}};
    const char *type = bare(js(j, "type")), *kind = js(j, "kind"), *name = bare(js(j, "texture")), *color = js(j, "color");
    u32 tint = 0xffffff;
    for (int i = 0; color && i < LEN(DYE); i++) if (!strcmp(DYE[i].name, color)) tint = DYE[i].rgb;
    for (int i = 0; type && i < LEN(S); i++) {
        if (strcmp(S[i].type, type) || (S[i].kind && (!kind || strcmp(S[i].kind, kind)))) continue;
        Pix t[2] = {};
        for (int k = 0; k < 2; k++) {
            if (!S[i].tex[k]) continue;
            char *p = fmt("assets/minecraft/textures/entity/%s%s.png", S[i].tex[k], name ? name : "");
            t[k].px = png(p, &t[k].w, &t[k].h);
            free(p);
        }
        for (int k = 0; k < S[i].n; k++) if (t[S[i].q[k].tex].px) cube(c, m, S[i].q + k, t[S[i].q[k].tex], S[i].q[k].tex && color ? tint : 0xffffff);
        free((void *)t[0].px), free((void *)t[1].px);
        return;
    }
}

static u32 item_tint(const J *t) {
    const char *k = t ? bare(js(t, "type")) : nullptr;
    if (!k) return 0xffffff;
    if (strcmp(k, "grass")) return (u32)(i64)jnum(t, !strcmp(k, "constant") ? "value" : "default", -1) & 0xffffff;
    int w, h;
    float a = jnum(t, "temperature", .5), b = jnum(t, "downfall", 1) * a;
    u8 *px = png("assets/minecraft/textures/colormap/grass.png", &w, &h), *q = px + ((int)((1 - b) * 255) * w + (int)((1 - a) * 255)) * 4;
    u32 c = px ? q[0] << 16 | q[1] << 8 | q[2] : 0xffffff;
    free(px);
    return c;
}

static void item_model(Icon *c, const char *id, const J *tints, const J *sp, Mat x) {
    const J *d = model_key(&c->mem, id, "display", "gui"), *light = model_key(&c->mem, id, "gui_light", nullptr);
    float r[4] = {}, t[4] = {}, s[4] = {1, 1, 1}, k = (float)M_PI / 180;
    vec(d, "rotation", r), vec(d, "translation", t), vec(d, "scale", s);
    c->flat = light && light->s && !strcmp(light->s, "front");
    Mat m = mul(mul(moved(t[0], t[1], t[2]), mul(turned(0, r[0] * k), mul(turned(1, r[1] * k), turned(2, r[2] * k)))), mul(scaled(s[0] * 16, s[1] * 16, s[2] * 16), mul(moved(-.5f, -.5f, -.5f), x)));
    if (sp) {
        special(c, &m, sp);
        return;
    }
    char name[16];
    for (int i = 0; i < 8; i++) {
        snprintf(name, sizeof name, "layer%d", i);
        const J *l = model_key(&c->mem, id, "textures", name);
        const char *f = l && l->t == '{' ? js(l, "sprite") : l ? l->s : nullptr;
        if (!f) break;
        char *p = fmt("assets/minecraft/textures/%s.png", bare(f));
        Pix q;
        q.px = png(p, &q.w, &q.h);
        free(p);
        const J *tn = tints ? tints->kid : nullptr;
        for (int g = 0; tn && g < i; g++) tn = tn->next;
        q.h = MIN(q.w, q.h);
        if (q.px) raster(c, &m, (float[4][3]){{0, 1, .53f}, {0, 0, .53f}, {1, 0, .53f}, {1, 1, .53f}}, (float[4][2]){{0, 0}, {0, 1}, {1, 1}, {1, 0}}, q, item_tint(tn));
        free((void *)q.px);
        if (i == 7) return;
    }
    if (name[5] != '0') return;
    int n;
    J mid = {.k = "model", .s = (char *)id, .t = 's'}, v = {.kid = &mid, .t = '{'};
    const Quad *q = model_bake(&c->mem, &c->mem, &v, &n, nullptr);
    u32 col = item_tint(tints ? tints->kid : nullptr);
    for (int i = 0; i < n; i++, q++) {
        float uv[4][2];
        for (int g = 0; g < 4; g++) uv[g][0] = q->uv[g][0] / 16, uv[g][1] = q->uv[g][1] / 16;
        raster(c, &m, q->p, uv, (Pix){texels[q->layer], TEX, TEX}, q->tint ? col : 0xffffff);
    }
}

static bool is_gui(const J *w) {
    if (w && w->t == 's') return !strcmp(bare(w->s), "gui") || !strcmp(bare(w->s), "overworld");
    for (w = w && w->t == '[' ? w->kid : nullptr; w; w = w->next) if (is_gui(w)) return true;
    return false;
}

static void item_node(Icon *c, const J *m, Mat x) {
    const char *t = m ? bare(js(m, "type")) : nullptr;
    const J *f = jget(m, "transformation");
    if (!t) return;
    if (f) {
        float v[4] = {}, s[4] = {1, 1, 1}, q[2][4] = {{0, 0, 0, 1}, {0, 0, 0, 1}};
        Mat r[2];
        vec(f, "translation", v), vec(f, "scale", s), vec(f, "left_rotation", q[0]), vec(f, "right_rotation", q[1]);
        for (int i = 0; i < 2; i++) {
            float a = q[i][0], b = q[i][1], d = q[i][2], w = q[i][3];
            r[i] = (Mat){{{1 - 2 * (b * b + d * d), 2 * (a * b - d * w), 2 * (a * d + b * w), 0}, {2 * (a * b + d * w), 1 - 2 * (a * a + d * d), 2 * (b * d - a * w), 0}, {2 * (a * d - b * w), 2 * (b * d + a * w), 1 - 2 * (a * a + b * b), 0}}};
        }
        x = mul(x, mul(moved(v[0], v[1], v[2]), mul(r[0], mul(scaled(s[0], s[1], s[2]), r[1]))));
    }
    if (!strcmp(t, "model")) item_model(c, js(m, "model"), jget(m, "tints"), nullptr, x);
    else if (!strcmp(t, "special")) item_model(c, js(m, "base"), nullptr, jget(m, "model"), x);
    else if (!strcmp(t, "composite")) for (const J *k = jget(m, "models")->kid; k; k = k->next) item_node(c, k, x);
    else if (!strcmp(t, "condition")) item_node(c, jget(m, "on_false"), x);
    else {
        const J *k = jget(m, !strcmp(t, "select") ? "cases" : "entries"), *back = jget(m, "fallback"), *pick = nullptr;
        for (const J *i = k ? k->kid : nullptr; i && !pick; i = i->next) if (is_gui(jget(i, "when"))) pick = jget(i, "model");
        if (!pick) pick = *t == 'r' && k && k->kid ? jget(k->kid, "model") : back ? back : k && k->kid ? jget(k->kid, "model") : nullptr;
        item_node(c, pick, x);
    }
}

static struct {
    u16 cell[LEN(item)];
    struct { int item; u32 used; } c[GTEX * ICON_LAYERS / 4];
    Cell up[64];
    u8 *px;
    float *z;
    u32 frame;
    int n, per, nup;
} icons;

static void icons_reset(int n) {
    memset(icons.cell, 0, sizeof icons.cell), memset(icons.c, 0, sizeof icons.c);
    free(icons.px), free(icons.z);
    icons.n = n, icons.per = GTEX / n, icons.nup = 0;
    icons.px = xalloc(LEN(icons.up) * n * n * 4ul), icons.z = xalloc(n * n * sizeof *icons.z);
}

static int icon_cell(int i) {
    if (icons.cell[i]) return icons.c[icons.cell[i] - 1].used = icons.frame, icons.cell[i] - 1;
    int all = MIN(icons.per * icons.per * ICON_LAYERS, LEN(icons.c)), at = 0;
    if (icons.nup == LEN(icons.up)) return -1;
    for (int k = 0; k < all; k++) if (icons.c[k].used < icons.c[at].used) at = k;
    if (icons.c[at].used == icons.frame) return -1;
    if (icons.c[at].used) icons.cell[icons.c[at].item] = 0;
    icons.c[at].item = i, icons.c[at].used = icons.frame, icons.cell[i] = at + 1;
    Icon c = {.px = icons.px + icons.nup * icons.n * icons.n * 4ul, .z = icons.z, .n = icons.n};
    memset(c.px, 0, c.n * c.n * 4ul);
    for (int k = 0; k < c.n * c.n; k++) c.z[k] = -INFINITY;
    item_node(&c, jget(jar_json(&c.mem, "assets/minecraft/items/%s.json", item[i].name), "model"), UNIT);
    afree(&c.mem);
    icons.up[icons.nup++] = (Cell){gui.layers - ICON_LAYERS + at / (icons.per * icons.per), at % icons.per * c.n, at / icons.per % icons.per * c.n, c.n, c.px};
    return at;
}

static const char SHADER[] = R"(
#ifdef VULKAN
layout(push_constant) uniform Push { vec4 off; };
#define VID gl_VertexIndex
#else
layout(location = 0) uniform vec4 off;
#define VID gl_VertexID
#endif
layout(std140, binding = 0) uniform U {
    mat4 vp;
    vec4 right, up, fwd, sky, fog, range, light, tint, sun, dawn, cloud, scr;
};
layout(binding = 1) uniform sampler2DArray tex;
layout(binding = 2) uniform sampler2DArray gui;
layout(binding = 3) uniform sampler2D src;

#ifdef VERT
layout(location = 0) in uvec4 a;
layout(location = 1) in uint t;
layout(location = 2) in vec4 c;
layout(location = 0) out vec3 uv;
layout(location = 1) out vec4 col;
layout(location = 2) out vec3 pos;

float curve(float l) { return l / (4 - 3 * l); }

void main() {
    uv = vec3((vec2(t & 1023u, t >> 10 & 1023u) / 32 - 8) / 16, t >> 20);
    col = c;
    pos = vec3(0);
#if defined SKY
    vec2 p = vec2(VID & 1, VID >> 1) * 4 - 1;
    pos = fwd.xyz + p.x * right.xyz + p.y * up.xyz;
    gl_Position = vec4(p, 0, 1);
#elif defined PANO || defined BLUR
    vec2 p = vec2(VID & 1, VID >> 1) * 4 - 1;
    pos = vec3(p * off.yz, -1);
    gl_Position = vec4(p, 0, 1);
#elif defined UI
    if (t >> 31 > 0) uv.xy = a.zw / 32.;
    gl_Position = vec4(((a.xy / 4. - 1024) / scr.xy * 2 - 1) * vec2(1, -1), 0, 1);
#else
    pos = vec3(a.x / 2048. - 8, a.y / 128. - 8, a.z / 2048. - 8) + off.xyz;
    gl_Position = vp * vec4(pos, 1);
    vec2 l = vec2(a.w & 255u, a.w >> 8) / 240;
    vec3 k = vec3(10 / 255.) + light.rgb * curve(l.x) * light.a;
    k = clamp(k + mix(tint.rgb, vec3(1), .9 * (2 * l.y - 1) * (2 * l.y - 1)) * curve(l.y) * tint.a, 0, 1);
    float m = max(k.r, max(k.g, k.b)), i = 1 - m;
    col.rgb *= mix(k, k * ((1 - i * i * i * i) / m), scr.z);
#endif
}
#else
layout(location = 0) in vec3 uv;
layout(location = 1) in vec4 col;
layout(location = 2) in vec3 pos;
layout(location = 0) out vec4 o;

float ramp(float d, float a, float b) { return clamp((d - a) / (b - a), 0, 1); }

vec3 body(vec3 d, vec2 rot, float size, float layer) {
    float h = d.y * rot.y - d.x * rot.x;
    vec2 p = vec2(d.x * rot.y + d.y * rot.x, d.z) / h * 100 / size;
    if (h <= 0 || max(abs(p.x), abs(p.y)) >= 1) return vec3(0);
    vec4 s = textureLod(tex, vec3(p.yx * vec2(.5, -.5) + .5, layer), 0);
    return s.rgb * s.a;
}

void main() {
#if defined SKY
    vec3 d = normalize(pos);
    vec3 s = mix(sky.rgb, fog.rgb, d.y > 0 ? ramp(16 / d.y, 0, sky.a) : 1);
    float w = max(dot(d, vec3(dawn.a, 0, 0)), 0), r = length(d.yz) / max(w, 1e-4) / 1.2;
    s = mix(s, dawn.rgb, clamp(1 - r, 0, 1) * range.w);
    s += body(d, sun.xy, 30, sun.z) + body(d, -sun.xy, 20, sun.w);
    float k = cloud.y / d.y;
    if (k > 0) {
        ivec2 q = ivec2(floor((cloud.zw + d.xz * k) / 12)) & 255;
        float e = texelFetch(tex, ivec3(q & 31, int(cloud.x) + (q.y >> 5) * 8 + (q.x >> 5)), 0).a;
        s = mix(s, vec3(scr.w), step(.04, e) * .8 * (1 - ramp(k, 0, 2048)));
    }
    o = vec4(s, 1);
#elif defined PANO
    float c = cos(-3.3161256), s = sin(-3.3161256);
    vec3 p = vec3(pos.x, pos.y * c - pos.z * s, pos.y * s + pos.z * c);
    c = cos(off.x), s = sin(off.x);
    p = vec3(p.x * c - p.z * s, p.y, p.x * s + p.z * c);
    vec3 m = abs(p), q = m.x >= m.y && m.x >= m.z ? vec3(-sign(p.x) * p.z, -p.y, p.x) : m.y >= m.z ? vec3(p.x, sign(p.y) * p.z, p.y) : vec3(sign(p.z) * p.x, -p.y, p.z);
    float f = (m.x >= m.y && m.x >= m.z ? 0 : m.y >= m.z ? 2 : 4) + (q.z < 0 ? 1 : 0);
    o = vec4(textureLod(gui, vec3(q.xy / abs(q.z) * .5 + .5, f), 0).rgb, 1);
#elif defined BLUR
    vec2 p = gl_FragCoord.xy / scr.xy;
    o = textureLod(src, p + off.xy * off.w, 0) / 2;
    for (float a = .5 - off.w; a <= off.w; a += 2) o += textureLod(src, p + off.xy * a, 0);
    o /= off.w + .5;
#elif defined UI
    int l = int(uv.z + .5);
    o = l < 2048 ? textureLod(tex, uv, 0) : textureLod(gui, vec3(((l & 1024) > 0 ? uv.xy : floor(uv.xy) + .5) / 1024, l & 1023), 0);
    o *= col;
#else
    o = texture(tex, uv) * col;
    if (o.a < off.w) discard;
    float f = max(ramp(length(pos), range.x, range.y), ramp(max(length(pos.xz), abs(pos.y)), fog.a - clamp(fog.a / 10, 4, 64), fog.a));
    o.rgb = mix(o.rgb, fog.rgb, f);
#endif
}
#endif
)";

typedef struct { float vp[16], right[4], up[4], fwd[4], sky[4], fog[4], range[4], light[4], tint[4], sun[4], dawn[4], cloud[4], scr[4]; } Uni;
typedef struct { int block; u32 first, n; float off[3]; } Draw;
typedef struct { int block; u32 first, n; const Vtx *v; } Upload;
typedef struct { int layer; const u8 *px; } Patch;

typedef struct {
    int w, h, nsolid, ntrans, nui, nup, npatch, ncell, cross, back, blur;
    bool world, vsync, pano;
    float spin;
    Uni u;
    const Draw *solid, *trans;
    const Vtx *ui;
    const Upload *up;
    const Patch *patch;
    const Cell *cell;
    u8 *shot;
} Frame;

typedef struct {
    const char *name;
    bool (*init)(GLFWwindow *);
    void (*draw)(const Frame *);
    void (*quit)(void);
} Gpu;

enum { BLOCK_QUADS = 1 << 20, DRAW_QUADS = 1 << 16, BLOCKS_MAX = 32, UPLOAD_MAX = 8 << 20, UI_MAX = 1 << 16 };
enum { P_SKY, P_SOLID, P_TRANS, P_UI, P_CROSS, P_PANO, P_BLUR, PIPES };
static const char *const PIPE[] = {"#define SKY\n", "", "", "#define UI\n", "#define UI\n", "#define PANO\n", "#define BLUR\n"};

static char gpu_info[3][256];

static void pano_view(const Frame *f, float o[4]) {
    float t = tanf(42.5f * (float)M_PI / 180);
    o[0] = f->spin * (float)M_PI / 180, o[1] = t * f->w / f->h, o[2] = t, o[3] = 0;
}

static u32 *quad_indices(void) {
    u32 *x = xalloc(DRAW_QUADS * 24ul);
    for (u32 i = 0; i < DRAW_QUADS; i++)
        for (int k = 0; k < 6; k++) x[i * 6 + k] = i * 4 + "\0\1\2\0\2\3"[k];
    return x;
}

static u8 *mip_chain(const u8 *px, size_t off[MIPS]) {
    static _Thread_local u8 buf[TEX * TEX * 6];
    memcpy(buf, px, TEX * TEX * 4);
    off[0] = 0;
    for (int m = 1; m < MIPS; m++) {
        int n = TEX >> m;
        off[m] = off[m - 1] + n * n * 16ul;
        mip(buf + off[m - 1], buf + off[m], n);
    }
    return buf;
}

static struct {
    GLFWwindow *win;
    GLuint prog[PIPES], vao, ibo, dyn, tex, gui, fbo[2], color[2], depth, block[BLOCKS_MAX];
    GLsync busy[3];
    u8 *map;
    int w, h, vsync, cur;
} gl;

enum { DYN_UI = 1024, DYN_SIZE = DYN_UI + UI_MAX * 16 };

static GLuint gl_program(int p) {
    GLuint g = glCreateProgram();
    for (int i = 0; i < 2; i++) {
        const char *src[] = {"#version 460\n", i ? "#define FRAG\n" : "#define VERT\n", PIPE[p], SHADER};
        GLuint s = glCreateShader(i ? GL_FRAGMENT_SHADER : GL_VERTEX_SHADER);
        glShaderSource(s, 4, src, nullptr);
        glCompileShader(s);
        glAttachShader(g, s);
        glDeleteShader(s);
    }
    glLinkProgram(g);
    GLint ok;
    glGetProgramiv(g, GL_LINK_STATUS, &ok);
    if (!ok) {
        char log[2048];
        glGetProgramInfoLog(g, sizeof log, nullptr, log);
        die("OpenGL shader %d: %s", p, log);
    }
    return g;
}

static void gl_layer(int i, const u8 *px) {
    size_t off[MIPS];
    u8 *m = mip_chain(px, off);
    for (int k = 0; k < MIPS; k++) glTextureSubImage3D(gl.tex, k, 0, 0, i, TEX >> k, TEX >> k, 1, GL_RGBA, GL_UNSIGNED_BYTE, m + off[k]);
}

static void gl_smooth(GLuint t) {
    glTextureParameteri(t, GL_TEXTURE_MIN_FILTER, GL_LINEAR), glTextureParameteri(t, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
    glTextureParameteri(t, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE), glTextureParameteri(t, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
}

static void gl_ui(int a, int b) {
    if (b > a) glDrawElementsBaseVertex(GL_TRIANGLES, (b - a) / 4 * 6, GL_UNSIGNED_INT, nullptr, a);
}

static bool gl_init(GLFWwindow *win) {
    gl.win = win, gl.w = gl.h = 0, gl.vsync = -1;
    glfwMakeContextCurrent(win);
    GLint major, minor;
    glGetIntegerv(GL_MAJOR_VERSION, &major), glGetIntegerv(GL_MINOR_VERSION, &minor);
    if (major * 10 + minor < 46) return false;
    for (int i = 0; i < 3; i++) snprintf(gpu_info[i], sizeof *gpu_info, "%s", (const char *)glGetString((GLenum[]){GL_VENDOR, GL_RENDERER, GL_VERSION}[i]));
    glClipControl(GL_LOWER_LEFT, GL_ZERO_TO_ONE);
    for (int i = 0; i < PIPES; i++) gl.prog[i] = gl_program(i);
    u32 *x = quad_indices();
    const GLbitfield keep = GL_MAP_WRITE_BIT | GL_MAP_PERSISTENT_BIT | GL_MAP_COHERENT_BIT;
    glCreateBuffers(1, &gl.ibo), glCreateBuffers(1, &gl.dyn);
    glNamedBufferStorage(gl.ibo, DRAW_QUADS * 24ul, x, 0);
    glNamedBufferStorage(gl.dyn, DYN_SIZE * 3, nullptr, keep);
    gl.map = glMapNamedBufferRange(gl.dyn, 0, DYN_SIZE * 3, keep);
    free(x);
    glCreateVertexArrays(1, &gl.vao);
    glVertexArrayElementBuffer(gl.vao, gl.ibo);
    glVertexArrayAttribIFormat(gl.vao, 0, 4, GL_UNSIGNED_SHORT, 0);
    glVertexArrayAttribIFormat(gl.vao, 1, 1, GL_UNSIGNED_INT, 8);
    glVertexArrayAttribFormat(gl.vao, 2, 4, GL_UNSIGNED_BYTE, GL_TRUE, 12);
    for (int i = 0; i < 3; i++) glEnableVertexArrayAttrib(gl.vao, i), glVertexArrayAttribBinding(gl.vao, i, 0);
    glCreateTextures(GL_TEXTURE_2D_ARRAY, 1, &gl.tex);
    glTextureStorage3D(gl.tex, MIPS, GL_RGBA8, TEX, TEX, ntex);
    glTextureParameteri(gl.tex, GL_TEXTURE_MIN_FILTER, GL_NEAREST_MIPMAP_LINEAR);
    glTextureParameteri(gl.tex, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
    for (int i = 0; i < ntex; i++) gl_layer(i, texels[i]);
    gui_load();
    glCreateTextures(GL_TEXTURE_2D_ARRAY, 1, &gl.gui);
    glTextureStorage3D(gl.gui, 1, GL_RGBA8, GTEX, GTEX, gui.layers);
    glTextureSubImage3D(gl.gui, 0, 0, 0, 0, GTEX, GTEX, gui.layers, GL_RGBA, GL_UNSIGNED_BYTE, gui.px);
    free(gui.px), gui.px = nullptr;
    gl_smooth(gl.gui);
    glCreateFramebuffers(2, gl.fbo);
    return true;
}

static void gl_chunks(const Draw *d, int n, float cut) {
    for (int i = 0, last = -1; i < n; i++, d++) {
        if (d->block != last) glVertexArrayVertexBuffer(gl.vao, 0, gl.block[last = d->block], 0, sizeof(Vtx));
        glUniform4f(0, d->off[0], d->off[1], d->off[2], cut);
        for (u32 q = 0; q < d->n; q += DRAW_QUADS)
            glDrawElementsBaseVertex(GL_TRIANGLES, MIN(d->n - q, DRAW_QUADS) * 6, GL_UNSIGNED_INT, nullptr, (d->first + q) * 4);
    }
}

static void gl_draw(const Frame *f) {
    if (gl.w != f->w || gl.h != f->h) {
        glDeleteTextures(2, gl.color), glDeleteTextures(1, &gl.depth);
        glCreateTextures(GL_TEXTURE_2D, 2, gl.color), glCreateTextures(GL_TEXTURE_2D, 1, &gl.depth);
        gl.w = f->w, gl.h = f->h;
        for (int i = 0; i < 2; i++) {
            glTextureStorage2D(gl.color[i], 1, GL_RGBA8, f->w, f->h);
            gl_smooth(gl.color[i]);
            glNamedFramebufferTexture(gl.fbo[i], GL_COLOR_ATTACHMENT0, gl.color[i], 0);
        }
        glTextureStorage2D(gl.depth, 1, GL_DEPTH_COMPONENT32F, f->w, f->h);
        glNamedFramebufferTexture(gl.fbo[0], GL_DEPTH_ATTACHMENT, gl.depth, 0);
    }
    if (gl.vsync != f->vsync) glfwSwapInterval(gl.vsync = f->vsync);
    for (int i = 0; i < f->nup; i++) {
        const Upload *u = f->up + i;
        if (!gl.block[u->block]) {
            glCreateBuffers(1, gl.block + u->block);
            glNamedBufferStorage(gl.block[u->block], BLOCK_QUADS * 4 * sizeof(Vtx), nullptr, 0);
        }
        GLuint b;
        glCreateBuffers(1, &b);
        glNamedBufferStorage(b, u->n * 4 * sizeof(Vtx), u->v, 0);
        glCopyNamedBufferSubData(b, gl.block[u->block], 0, u->first * 4 * sizeof(Vtx), u->n * 4 * sizeof(Vtx));
        glDeleteBuffers(1, &b);
    }
    for (int i = 0; i < f->npatch; i++) gl_layer(f->patch[i].layer, f->patch[i].px);
    for (const Cell *c = f->cell; c < f->cell + f->ncell; c++) glTextureSubImage3D(gl.gui, 0, c->x, c->y, c->layer, c->n, c->n, 1, GL_RGBA, GL_UNSIGNED_BYTE, c->px);
    int at = gl.cur * DYN_SIZE;
    if (gl.busy[gl.cur]) glClientWaitSync(gl.busy[gl.cur], GL_SYNC_FLUSH_COMMANDS_BIT, UINT64_MAX), glDeleteSync(gl.busy[gl.cur]);
    memcpy(gl.map + at, &f->u, sizeof f->u);
    memcpy(gl.map + at + DYN_UI, f->ui, f->nui * sizeof(Vtx));
    glBindFramebuffer(GL_FRAMEBUFFER, gl.fbo[0]);
    glViewport(0, 0, f->w, f->h);
    glDepthMask(GL_TRUE);
    glClearNamedFramebufferfv(gl.fbo[0], GL_COLOR, 0, (float[]){0, 0, 0, 1});
    glClearNamedFramebufferfv(gl.fbo[0], GL_DEPTH, 0, (float[]){0});
    glBindVertexArray(gl.vao);
    glBindBufferRange(GL_UNIFORM_BUFFER, 0, gl.dyn, at, sizeof f->u);
    glBindTextureUnit(1, gl.tex), glBindTextureUnit(2, gl.gui);
    glDepthFunc(GL_GEQUAL);
    glBlendFuncSeparate(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA, GL_ONE, GL_ONE_MINUS_SRC_ALPHA);
    glDisable(GL_BLEND), glDisable(GL_DEPTH_TEST), glDisable(GL_CULL_FACE);
    glVertexArrayVertexBuffer(gl.vao, 0, gl.dyn, at + DYN_UI, sizeof(Vtx));
    if (f->world) {
        glUseProgram(gl.prog[P_SKY]);
        glDrawArrays(GL_TRIANGLES, 0, 3);
        glEnable(GL_DEPTH_TEST), glEnable(GL_CULL_FACE);
        glUseProgram(gl.prog[P_SOLID]);
        gl_chunks(f->solid, f->nsolid, .5f);
        glEnable(GL_BLEND), glDepthMask(GL_FALSE);
        glUseProgram(gl.prog[P_TRANS]);
        gl_chunks(f->trans, f->ntrans, .01f);
        glDisable(GL_DEPTH_TEST), glDisable(GL_CULL_FACE);
    }
    glVertexArrayVertexBuffer(gl.vao, 0, gl.dyn, at + DYN_UI, sizeof(Vtx));
    float o[4];
    if (f->pano) {
        pano_view(f, o);
        glDisable(GL_BLEND);
        glUseProgram(gl.prog[P_PANO]);
        glUniform4fv(0, 1, o);
        glDrawArrays(GL_TRIANGLES, 0, 3);
    }
    glEnable(GL_BLEND);
    glUseProgram(gl.prog[P_UI]);
    int c = f->cross < 0 ? 0 : f->cross + 4;
    gl_ui(0, c - 4);
    if (c) {
        glBlendFuncSeparate(GL_ONE_MINUS_DST_COLOR, GL_ONE_MINUS_SRC_COLOR, GL_ONE, GL_ZERO);
        gl_ui(c - 4, c);
        glBlendFuncSeparate(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA, GL_ONE, GL_ONE_MINUS_SRC_ALPHA);
    }
    gl_ui(c, f->back);
    if (f->blur) {
        glDisable(GL_BLEND);
        glUseProgram(gl.prog[P_BLUR]);
        for (int i = 0; i < 6; i++) {
            glBindFramebuffer(GL_FRAMEBUFFER, gl.fbo[~i & 1]);
            glBindTextureUnit(3, gl.color[i & 1]);
            glUniform4f(0, i & 1 ? 0 : 1.f / f->w, i & 1 ? 1.f / f->h : 0, 0, f->blur);
            glDrawArrays(GL_TRIANGLES, 0, 3);
        }
        glEnable(GL_BLEND);
        glUseProgram(gl.prog[P_UI]);
    }
    gl_ui(f->back, f->nui);
    if (f->shot) {
        u8 *row = xalloc(f->w * f->h * 4ul);
        glPixelStorei(GL_PACK_ALIGNMENT, 1);
        glReadPixels(0, 0, f->w, f->h, GL_RGBA, GL_UNSIGNED_BYTE, row);
        for (int y = 0; y < f->h; y++) memcpy(f->shot + y * f->w * 4ul, row + (f->h - 1 - y) * f->w * 4ul, f->w * 4ul);
        free(row);
    }
    glBlitNamedFramebuffer(gl.fbo[0], 0, 0, 0, f->w, f->h, 0, 0, f->w, f->h, GL_COLOR_BUFFER_BIT, GL_NEAREST);
    gl.busy[gl.cur] = glFenceSync(GL_SYNC_GPU_COMMANDS_COMPLETE, 0);
    gl.cur = (gl.cur + 1) % 3;
    glfwSwapBuffers(gl.win);
}

static void gl_quit(void) {
    glfwMakeContextCurrent(nullptr);
    memset(&gl, 0, sizeof gl);
}

static const Gpu GL = {"OpenGL", gl_init, gl_draw, gl_quit};

#ifdef WHISKER_VULKAN
enum { FRAMES = 2, SWAP_MAX = 8, UBO_AT = 0, UI_AT = 1024, STAGE_AT = UI_AT + UI_MAX * 16 };

typedef struct {
    VkImage img;
    VkImageView view;
    VkDeviceMemory mem;
} Img;

typedef struct {
    VkBuffer b;
    VkDeviceMemory mem;
    u8 *map;
} Buf;

static struct {
    GLFWwindow *win;
    VkInstance inst;
    VkSurfaceKHR surf;
    VkPhysicalDevice phys;
    VkDevice dev;
    VkQueue queue;
    u32 family;
    VkSwapchainKHR swap;
    VkImage images[SWAP_MAX];
    VkSemaphore done[SWAP_MAX];
    VkSurfaceFormatKHR format;
    VkDescriptorSetLayout set_layout;
    VkPipelineLayout layout;
    VkPipeline pipe[PIPES];
    VkDescriptorPool dpool;
    VkSampler sampler, smooth;
    VkCommandPool pool;
    struct {
        VkCommandBuffer cmd;
        VkFence fence;
        VkSemaphore ready;
        VkDescriptorSet set[2];
        Buf buf;
        size_t size;
    } fr[FRAMES];
    Buf ibo, block[BLOCKS_MAX];
    Img tex, gui, color[2], depth;
    int cur, w, h, vsync;
} vk;

static void vk_ok(VkResult r, const char *what) {
    if (r < 0) die("Vulkan: %s failed (%d)", what, r);
}

static u32 vk_memory(u32 bits, VkMemoryPropertyFlags want) {
    VkPhysicalDeviceMemoryProperties p;
    vkGetPhysicalDeviceMemoryProperties(vk.phys, &p);
    for (u32 i = 0; i < p.memoryTypeCount; i++)
        if (bits >> i & 1 && (p.memoryTypes[i].propertyFlags & want) == want) return i;
    die("Vulkan: no suitable memory");
}

static Buf vk_buffer(size_t n, VkBufferUsageFlags use, bool host) {
    Buf b = {};
    vk_ok(vkCreateBuffer(vk.dev, &(VkBufferCreateInfo){VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = n, .usage = use}, nullptr, &b.b), "buffer");
    VkMemoryRequirements r;
    vkGetBufferMemoryRequirements(vk.dev, b.b, &r);
    VkMemoryPropertyFlags f = host ? VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT : VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
    vk_ok(vkAllocateMemory(vk.dev, &(VkMemoryAllocateInfo){VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = r.size, .memoryTypeIndex = vk_memory(r.memoryTypeBits, f)}, nullptr, &b.mem), "allocation");
    vk_ok(vkBindBufferMemory(vk.dev, b.b, b.mem, 0), "bind");
    if (host) vk_ok(vkMapMemory(vk.dev, b.mem, 0, n, 0, (void **)&b.map), "map");
    return b;
}

static Img vk_image(int w, int h, int layers, int mips, VkFormat f, VkImageUsageFlags use) {
    Img m = {};
    VkImageAspectFlags as = f == VK_FORMAT_D32_SFLOAT ? VK_IMAGE_ASPECT_DEPTH_BIT : VK_IMAGE_ASPECT_COLOR_BIT;
    vk_ok(vkCreateImage(vk.dev, &(VkImageCreateInfo){VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .imageType = VK_IMAGE_TYPE_2D, .format = f, .extent = {w, h, 1}, .mipLevels = mips, .arrayLayers = layers, .samples = 1, .usage = use}, nullptr, &m.img), "image");
    VkMemoryRequirements r;
    vkGetImageMemoryRequirements(vk.dev, m.img, &r);
    vk_ok(vkAllocateMemory(vk.dev, &(VkMemoryAllocateInfo){VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = r.size, .memoryTypeIndex = vk_memory(r.memoryTypeBits, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT)}, nullptr, &m.mem), "allocation");
    vk_ok(vkBindImageMemory(vk.dev, m.img, m.mem, 0), "bind");
    vk_ok(vkCreateImageView(vk.dev, &(VkImageViewCreateInfo){VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .image = m.img, .viewType = layers > 1 ? VK_IMAGE_VIEW_TYPE_2D_ARRAY : VK_IMAGE_VIEW_TYPE_2D, .format = f, .subresourceRange = {as, 0, mips, 0, layers}}, nullptr, &m.view), "view");
    return m;
}

static void vk_free_image(Img *m) {
    vkDestroyImageView(vk.dev, m->view, nullptr), vkDestroyImage(vk.dev, m->img, nullptr), vkFreeMemory(vk.dev, m->mem, nullptr);
    *m = (Img){};
}

static void vk_free_buffer(Buf *b) {
    vkDestroyBuffer(vk.dev, b->b, nullptr), vkFreeMemory(vk.dev, b->mem, nullptr);
    *b = (Buf){};
}

static void vk_barrier(VkCommandBuffer c, VkImage img, VkImageAspectFlags as, VkImageLayout from, VkImageLayout to) {
    VkImageMemoryBarrier2 b = {VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .srcStageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, .srcAccessMask = VK_ACCESS_2_MEMORY_WRITE_BIT, .dstStageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
                               .dstAccessMask = VK_ACCESS_2_MEMORY_READ_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT, .oldLayout = from, .newLayout = to, .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .image = img,
                               .subresourceRange = {as, 0, VK_REMAINING_MIP_LEVELS, 0, VK_REMAINING_ARRAY_LAYERS}};
    vkCmdPipelineBarrier2(c, &(VkDependencyInfo){VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &b});
}

static void vk_sync(VkCommandBuffer c) {
    VkMemoryBarrier2 b = {VK_STRUCTURE_TYPE_MEMORY_BARRIER_2, .srcStageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, .srcAccessMask = VK_ACCESS_2_MEMORY_WRITE_BIT, .dstStageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, .dstAccessMask = VK_ACCESS_2_MEMORY_READ_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT};
    vkCmdPipelineBarrier2(c, &(VkDependencyInfo){VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .memoryBarrierCount = 1, .pMemoryBarriers = &b});
}

static VkPipeline vk_pipeline(shaderc_compiler_t sc, int p) {
    VkShaderModule m[2];
    for (int i = 0; i < 2; i++) {
        char *src = fmt("#version 460\n%s%s%s", i ? "#define FRAG\n" : "#define VERT\n", PIPE[p], SHADER);
        shaderc_compile_options_t o = shaderc_compile_options_initialize();
        shaderc_compile_options_set_target_env(o, shaderc_target_env_vulkan, shaderc_env_version_vulkan_1_3);
        shaderc_compile_options_set_optimization_level(o, shaderc_optimization_level_performance);
        shaderc_compilation_result_t r = shaderc_compile_into_spv(sc, src, strlen(src), i ? shaderc_fragment_shader : shaderc_vertex_shader, "whisker", "main", o);
        if (shaderc_result_get_compilation_status(r)) die("Vulkan shader %d: %s", p, shaderc_result_get_error_message(r));
        vk_ok(vkCreateShaderModule(vk.dev, &(VkShaderModuleCreateInfo){VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = shaderc_result_get_length(r), .pCode = (const u32 *)shaderc_result_get_bytes(r)}, nullptr, m + i), "shader");
        shaderc_result_release(r), shaderc_compile_options_release(o), free(src);
    }
    bool mesh = p == P_SOLID || p == P_TRANS, cross = p == P_CROSS;
    VkFormat color = VK_FORMAT_R8G8B8A8_UNORM;
    VkVertexInputAttributeDescription at[] = {{0, 0, VK_FORMAT_R16G16B16A16_UINT, 0}, {1, 0, VK_FORMAT_R32_UINT, 8}, {2, 0, VK_FORMAT_R8G8B8A8_UNORM, 12}};
    VkGraphicsPipelineCreateInfo ci = {
        VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO,
        .pNext = &(VkPipelineRenderingCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_RENDERING_CREATE_INFO, .colorAttachmentCount = 1, .pColorAttachmentFormats = &color, .depthAttachmentFormat = VK_FORMAT_D32_SFLOAT},
        .stageCount = 2,
        .pStages = (VkPipelineShaderStageCreateInfo[]){{VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_VERTEX_BIT, .module = m[0], .pName = "main"}, {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_FRAGMENT_BIT, .module = m[1], .pName = "main"}},
        .pVertexInputState = &(VkPipelineVertexInputStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO, .vertexBindingDescriptionCount = 1, .pVertexBindingDescriptions = &(VkVertexInputBindingDescription){0, sizeof(Vtx), VK_VERTEX_INPUT_RATE_VERTEX}, .vertexAttributeDescriptionCount = 3, .pVertexAttributeDescriptions = at},
        .pInputAssemblyState = &(VkPipelineInputAssemblyStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO, .topology = VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST},
        .pViewportState = &(VkPipelineViewportStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO, .viewportCount = 1, .scissorCount = 1},
        .pRasterizationState = &(VkPipelineRasterizationStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO, .cullMode = mesh ? VK_CULL_MODE_BACK_BIT : 0, .frontFace = VK_FRONT_FACE_COUNTER_CLOCKWISE, .lineWidth = 1},
        .pMultisampleState = &(VkPipelineMultisampleStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO, .rasterizationSamples = 1},
        .pDepthStencilState = &(VkPipelineDepthStencilStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_DEPTH_STENCIL_STATE_CREATE_INFO, .depthTestEnable = mesh, .depthWriteEnable = p == P_SOLID, .depthCompareOp = VK_COMPARE_OP_GREATER_OR_EQUAL},
        .pColorBlendState = &(VkPipelineColorBlendStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO, .attachmentCount = 1, .pAttachments = &(VkPipelineColorBlendAttachmentState){p == P_TRANS || p == P_UI || cross, cross ? VK_BLEND_FACTOR_ONE_MINUS_DST_COLOR : VK_BLEND_FACTOR_SRC_ALPHA, cross ? VK_BLEND_FACTOR_ONE_MINUS_SRC_COLOR : VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, VK_BLEND_OP_ADD, VK_BLEND_FACTOR_ONE, cross ? VK_BLEND_FACTOR_ZERO : VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, VK_BLEND_OP_ADD, 15}},
        .pDynamicState = &(VkPipelineDynamicStateCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO, .dynamicStateCount = 2, .pDynamicStates = (VkDynamicState[]){VK_DYNAMIC_STATE_VIEWPORT, VK_DYNAMIC_STATE_SCISSOR}},
        .layout = vk.layout};
    VkPipeline out;
    vk_ok(vkCreateGraphicsPipelines(vk.dev, nullptr, 1, &ci, nullptr, &out), "pipeline");
    vkDestroyShaderModule(vk.dev, m[0], nullptr), vkDestroyShaderModule(vk.dev, m[1], nullptr);
    return out;
}

static void vk_bind(VkDescriptorSet set, int at, VkSampler s, VkImageView view) {
    vkUpdateDescriptorSets(vk.dev, 1, &(VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = set, .dstBinding = at, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, .pImageInfo = &(VkDescriptorImageInfo){s, view, VK_IMAGE_LAYOUT_GENERAL}}, 0, nullptr);
}

static void vk_drop_swapchain(void) {
    for (int i = 0; i < SWAP_MAX; i++) vkDestroySemaphore(vk.dev, vk.done[i], nullptr), vk.done[i] = nullptr;
    if (vk.swap) vkDestroySwapchainKHR(vk.dev, vk.swap, nullptr);
    vk.swap = nullptr;
    if (vk.depth.img) vk_free_image(vk.color), vk_free_image(vk.color + 1), vk_free_image(&vk.depth);
}

static bool vk_swapchain(int w, int h, bool vsync) {
    vkDeviceWaitIdle(vk.dev);
    vk_drop_swapchain();
    if (vk.win) {
        VkSurfaceCapabilitiesKHR cap;
        vk_ok(vkGetPhysicalDeviceSurfaceCapabilitiesKHR(vk.phys, vk.surf, &cap), "surface query");
        VkPresentModeKHR modes[16], mode = VK_PRESENT_MODE_FIFO_KHR;
        u32 n = LEN(modes);
        vkGetPhysicalDeviceSurfacePresentModesKHR(vk.phys, vk.surf, &n, modes);
        for (u32 i = 0; i < n && !vsync; i++)
            if (modes[i] == VK_PRESENT_MODE_IMMEDIATE_KHR || (modes[i] == VK_PRESENT_MODE_MAILBOX_KHR && mode == VK_PRESENT_MODE_FIFO_KHR)) mode = modes[i];
        VkExtent2D e = cap.currentExtent.width != UINT32_MAX ? cap.currentExtent : (VkExtent2D){CLAMP((u32)w, cap.minImageExtent.width, cap.maxImageExtent.width), CLAMP((u32)h, cap.minImageExtent.height, cap.maxImageExtent.height)};
        if (!e.width || !e.height) return false;
        w = e.width, h = e.height;
        u32 want = MAX(cap.minImageCount + 1, 3);
        if (cap.maxImageCount) want = MIN(want, cap.maxImageCount);
        vk_ok(vkCreateSwapchainKHR(vk.dev, &(VkSwapchainCreateInfoKHR){VK_STRUCTURE_TYPE_SWAPCHAIN_CREATE_INFO_KHR, .surface = vk.surf, .minImageCount = want, .imageFormat = vk.format.format, .imageColorSpace = vk.format.colorSpace, .imageExtent = e, .imageArrayLayers = 1, .imageUsage = VK_IMAGE_USAGE_TRANSFER_DST_BIT, .preTransform = cap.currentTransform, .compositeAlpha = VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR, .presentMode = mode, .clipped = true}, nullptr, &vk.swap), "swapchain");
        n = 0;
        vkGetSwapchainImagesKHR(vk.dev, vk.swap, &n, nullptr);
        if (n > SWAP_MAX) die("Vulkan: too many swapchain images");
        vkGetSwapchainImagesKHR(vk.dev, vk.swap, &n, vk.images);
        for (u32 i = 0; i < n; i++) vk_ok(vkCreateSemaphore(vk.dev, &(VkSemaphoreCreateInfo){VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO}, nullptr, vk.done + i), "semaphore");
    }
    for (int i = 0; i < 2; i++) {
        vk.color[i] = vk_image(w, h, 1, 1, VK_FORMAT_R8G8B8A8_UNORM, VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_SAMPLED_BIT);
        for (int k = 0; k < FRAMES; k++) vk_bind(vk.fr[k].set[i], 3, vk.smooth, vk.color[i].view);
    }
    vk.depth = vk_image(w, h, 1, 1, VK_FORMAT_D32_SFLOAT, VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT);
    vk.w = w, vk.h = h, vk.vsync = vsync;
    return true;
}

static void vk_begin(VkCommandBuffer c) {
    vk_ok(vkResetCommandBuffer(c, 0), "reset");
    vk_ok(vkBeginCommandBuffer(c, &(VkCommandBufferBeginInfo){VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT}), "begin");
}

static void vk_layer(VkCommandBuffer c, Buf *b, size_t *at, int layer, const u8 *px) {
    size_t off[MIPS];
    const u8 *m = mip_chain(px, off);
    VkBufferImageCopy r[MIPS];
    memcpy(b->map + *at, m, sizeof(u8[TEX * TEX * 6]));
    for (int k = 0; k < MIPS; k++) r[k] = (VkBufferImageCopy){.bufferOffset = *at + off[k], .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, k, layer, 1}, .imageExtent = {TEX >> k, TEX >> k, 1}};
    vkCmdCopyBufferToImage(c, b->b, vk.tex.img, VK_IMAGE_LAYOUT_GENERAL, MIPS, r);
    *at += TEX * TEX * 6;
}

static void vk_stage(int i, size_t need) {
    typeof(vk.fr[0]) *f = vk.fr + i;
    if (f->size >= need) return;
    if (f->size) vk_free_buffer(&f->buf);
    f->buf = vk_buffer(f->size = need, VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT | VK_BUFFER_USAGE_VERTEX_BUFFER_BIT | VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT, true);
    VkDescriptorBufferInfo b = {f->buf.b, UBO_AT, sizeof(Uni)};
    for (int k = 0; k < 2; k++) vkUpdateDescriptorSets(vk.dev, 1, &(VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = f->set[k], .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, .pBufferInfo = &b}, 0, nullptr);
}

static bool vk_init(GLFWwindow *win) {
    memset(&vk, 0, sizeof vk);
    vk.win = win;
    u32 n = 0;
    const char **ext = win ? glfwGetRequiredInstanceExtensions(&n) : nullptr, *layer = "VK_LAYER_KHRONOS_validation";
    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, .pApplicationName = "Whisker", .apiVersion = VK_API_VERSION_1_3};
    if (vkCreateInstance(&(VkInstanceCreateInfo){VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app, .enabledLayerCount = getenv("WHISKER_VALIDATE") != nullptr, .ppEnabledLayerNames = &layer, .enabledExtensionCount = n, .ppEnabledExtensionNames = ext}, nullptr, &vk.inst)) return false;
    if (win && glfwCreateWindowSurface(vk.inst, win, nullptr, &vk.surf)) return false;
    VkPhysicalDevice list[16];
    n = LEN(list);
    vkEnumeratePhysicalDevices(vk.inst, &n, list);
    for (u32 i = 0, best = 0; i < n; i++) {
        VkPhysicalDeviceProperties p;
        VkQueueFamilyProperties q[16];
        VkPhysicalDeviceVulkan13Features f13 = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES};
        vkGetPhysicalDeviceProperties(list[i], &p);
        if (p.apiVersion < VK_API_VERSION_1_3) continue;
        vkGetPhysicalDeviceFeatures2(list[i], &(VkPhysicalDeviceFeatures2){VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f13});
        u32 nq = LEN(q), score = p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU ? 3 : p.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU ? 2 : 1;
        vkGetPhysicalDeviceQueueFamilyProperties(list[i], &nq, q);
        for (u32 k = 0; k < nq && f13.dynamicRendering && f13.synchronization2 && p.limits.maxImageArrayLayers >= (u32)ntex; k++) {
            VkBool32 show = !win;
            if (win) vkGetPhysicalDeviceSurfaceSupportKHR(list[i], k, vk.surf, &show);
            if (show && q[k].queueFlags & VK_QUEUE_GRAPHICS_BIT && score > best) best = score, vk.phys = list[i], vk.family = k;
        }
    }
    if (!vk.phys) return false;
    VkPhysicalDeviceDriverProperties drv = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceProperties2 prop = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &drv};
    vkGetPhysicalDeviceProperties2(vk.phys, &prop);
    snprintf(gpu_info[0], sizeof *gpu_info, "%s", drv.driverName), snprintf(gpu_info[1], sizeof *gpu_info, "%s", prop.properties.deviceName), snprintf(gpu_info[2], sizeof *gpu_info, "%s", drv.driverInfo);
    if (win) {
        VkSurfaceFormatKHR f[64];
        n = LEN(f);
        vkGetPhysicalDeviceSurfaceFormatsKHR(vk.phys, vk.surf, &n, f);
        if (!n) return false;
        vk.format = f[0];
        for (u32 i = 0; i < n; i++)
            if ((f[i].format == VK_FORMAT_B8G8R8A8_UNORM || f[i].format == VK_FORMAT_R8G8B8A8_UNORM) && f[i].colorSpace == VK_COLOR_SPACE_SRGB_NONLINEAR_KHR) vk.format = f[i];
    }
    VkPhysicalDeviceVulkan13Features on = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .dynamicRendering = true, .synchronization2 = true};
    if (vkCreateDevice(vk.phys, &(VkDeviceCreateInfo){VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &on, .queueCreateInfoCount = 1, .pQueueCreateInfos = &(VkDeviceQueueCreateInfo){VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = vk.family, .queueCount = 1, .pQueuePriorities = &(float){1}}, .enabledExtensionCount = win != nullptr, .ppEnabledExtensionNames = &(const char *){VK_KHR_SWAPCHAIN_EXTENSION_NAME}}, nullptr, &vk.dev)) return false;
    vkGetDeviceQueue(vk.dev, vk.family, 0, &vk.queue);
    vk_ok(vkCreateCommandPool(vk.dev, &(VkCommandPoolCreateInfo){VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = vk.family}, nullptr, &vk.pool), "command pool");
    vk_ok(vkCreateSampler(vk.dev, &(VkSamplerCreateInfo){VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO, .mipmapMode = VK_SAMPLER_MIPMAP_MODE_LINEAR, .maxLod = VK_LOD_CLAMP_NONE}, nullptr, &vk.sampler), "sampler");
    vk_ok(vkCreateSampler(vk.dev, &(VkSamplerCreateInfo){VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO, .magFilter = VK_FILTER_LINEAR, .minFilter = VK_FILTER_LINEAR, .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE}, nullptr, &vk.smooth), "sampler");
    vk_ok(vkCreateDescriptorSetLayout(vk.dev, &(VkDescriptorSetLayoutCreateInfo){VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = 4, .pBindings = (VkDescriptorSetLayoutBinding[]){{0, VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, 1, VK_SHADER_STAGE_ALL_GRAPHICS}, {1, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1, VK_SHADER_STAGE_ALL_GRAPHICS}, {2, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1, VK_SHADER_STAGE_ALL_GRAPHICS}, {3, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1, VK_SHADER_STAGE_ALL_GRAPHICS}}}, nullptr, &vk.set_layout), "set layout");
    vk_ok(vkCreatePipelineLayout(vk.dev, &(VkPipelineLayoutCreateInfo){VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &vk.set_layout, .pushConstantRangeCount = 1, .pPushConstantRanges = &(VkPushConstantRange){VK_SHADER_STAGE_ALL_GRAPHICS, 0, 16}}, nullptr, &vk.layout), "pipeline layout");
    vk_ok(vkCreateDescriptorPool(vk.dev, &(VkDescriptorPoolCreateInfo){VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = FRAMES * 2, .poolSizeCount = 2, .pPoolSizes = (VkDescriptorPoolSize[]){{VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, FRAMES * 2}, {VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, FRAMES * 6}}}, nullptr, &vk.dpool), "descriptor pool");
    shaderc_compiler_t sc = shaderc_compiler_initialize();
    for (int i = 0; i < PIPES; i++) vk.pipe[i] = vk_pipeline(sc, i);
    shaderc_compiler_release(sc);
    vk.tex = vk_image(TEX, TEX, ntex, MIPS, VK_FORMAT_R8G8B8A8_UNORM, VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT);
    gui_load();
    vk.gui = vk_image(GTEX, GTEX, gui.layers, 1, VK_FORMAT_R8G8B8A8_UNORM, VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT);
    for (int i = 0; i < FRAMES; i++) {
        typeof(vk.fr[0]) *f = vk.fr + i;
        vk_ok(vkAllocateCommandBuffers(vk.dev, &(VkCommandBufferAllocateInfo){VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = vk.pool, .commandBufferCount = 1}, &f->cmd), "command buffer");
        vk_ok(vkCreateFence(vk.dev, &(VkFenceCreateInfo){VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, .flags = VK_FENCE_CREATE_SIGNALED_BIT}, nullptr, &f->fence), "fence");
        vk_ok(vkCreateSemaphore(vk.dev, &(VkSemaphoreCreateInfo){VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO}, nullptr, &f->ready), "semaphore");
        vk_ok(vkAllocateDescriptorSets(vk.dev, &(VkDescriptorSetAllocateInfo){VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = vk.dpool, .descriptorSetCount = 2, .pSetLayouts = (VkDescriptorSetLayout[]){vk.set_layout, vk.set_layout}}, f->set), "descriptor set");
        vk_stage(i, STAGE_AT);
        for (int k = 0; k < 2; k++) {
            vk_bind(f->set[k], 1, vk.sampler, vk.tex.view), vk_bind(f->set[k], 2, vk.smooth, vk.gui.view);
        }
    }
    VkCommandBuffer c = vk.fr[0].cmd;
    size_t at = 0, idx = DRAW_QUADS * 24ul;
    vk_begin(c);
    vk_barrier(c, vk.tex.img, VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_GENERAL);
    size_t size = gui.layers * GTEX * GTEX * 4ul;
    Buf g = vk_buffer(size + ntex * TEX * TEX * 6ul + idx, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, true);
    memcpy(g.map, gui.px, at = size);
    for (int i = 0; i < ntex; i++) vk_layer(c, &g, &at, i, texels[i]);
    free(gui.px), gui.px = nullptr;
    vk_barrier(c, vk.gui.img, VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_GENERAL);
    vkCmdCopyBufferToImage(c, g.b, vk.gui.img, VK_IMAGE_LAYOUT_GENERAL, 1, &(VkBufferImageCopy){.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, gui.layers}, .imageExtent = {GTEX, GTEX, 1}});
    u32 *x = quad_indices();
    vk.ibo = vk_buffer(idx, VK_BUFFER_USAGE_INDEX_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, false);
    memcpy(g.map + at, x, idx);
    free(x);
    vkCmdCopyBuffer(c, g.b, vk.ibo.b, 1, &(VkBufferCopy){at, 0, idx});
    vk_sync(c);
    vk_ok(vkEndCommandBuffer(c), "end");
    vk_ok(vkQueueSubmit(vk.queue, 1, &(VkSubmitInfo){VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &c}, nullptr), "submit");
    vk_ok(vkQueueWaitIdle(vk.queue), "wait");
    vk_free_buffer(&g);
    return true;
}

static void vk_chunks(VkCommandBuffer c, const Draw *d, int n, float cut) {
    for (int i = 0, last = -1; i < n; i++, d++) {
        if (d->block != last) vkCmdBindVertexBuffers(c, 0, 1, &vk.block[last = d->block].b, &(VkDeviceSize){0});
        vkCmdPushConstants(c, vk.layout, VK_SHADER_STAGE_ALL_GRAPHICS, 0, 16, (float[]){d->off[0], d->off[1], d->off[2], cut});
        for (u32 q = 0; q < d->n; q += DRAW_QUADS) vkCmdDrawIndexed(c, MIN(d->n - q, DRAW_QUADS) * 6, 1, 0, (d->first + q) * 4, 0);
    }
}

static void vk_target(VkCommandBuffer c, const Frame *f, int color, bool clear) {
    VkAttachmentLoadOp load = clear ? VK_ATTACHMENT_LOAD_OP_CLEAR : VK_ATTACHMENT_LOAD_OP_LOAD;
    vk_sync(c);
    vkCmdBeginRendering(c, &(VkRenderingInfo){VK_STRUCTURE_TYPE_RENDERING_INFO, .renderArea = {{0, 0}, {f->w, f->h}}, .layerCount = 1, .colorAttachmentCount = 1,
        .pColorAttachments = &(VkRenderingAttachmentInfo){VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO, .imageView = vk.color[color].view, .imageLayout = VK_IMAGE_LAYOUT_GENERAL, .loadOp = load, .storeOp = VK_ATTACHMENT_STORE_OP_STORE, .clearValue.color.float32 = {0, 0, 0, 1}},
        .pDepthAttachment = &(VkRenderingAttachmentInfo){VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO, .imageView = vk.depth.view, .imageLayout = VK_IMAGE_LAYOUT_GENERAL, .loadOp = load, .storeOp = VK_ATTACHMENT_STORE_OP_STORE}});
}

static void vk_full(VkCommandBuffer c, int pipe, const float o[4]) {
    vkCmdBindPipeline(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.pipe[pipe]);
    vkCmdPushConstants(c, vk.layout, VK_SHADER_STAGE_ALL_GRAPHICS, 0, 16, o);
    vkCmdDraw(c, 3, 1, 0, 0);
}

static void vk_ui(VkCommandBuffer c, int pipe, int a, int b) {
    if (b <= a) return;
    vkCmdBindPipeline(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.pipe[pipe]);
    vkCmdDrawIndexed(c, (b - a) / 4 * 6, 1, 0, a, 0);
}

static void vk_draw(const Frame *f) {
    typeof(vk.fr[0]) *r = vk.fr + vk.cur;
    VkCommandBuffer c = r->cmd;
    vk_ok(vkWaitForFences(vk.dev, 1, &r->fence, true, UINT64_MAX), "wait");
    if ((vk.w != f->w || vk.h != f->h || vk.vsync != f->vsync || !vk.depth.img) && !vk_swapchain(f->w, f->h, f->vsync)) return;
    u32 img = 0;
    if (vk.win) {
        VkResult q = vkAcquireNextImageKHR(vk.dev, vk.swap, UINT64_MAX, r->ready, nullptr, &img);
        if (q == VK_ERROR_OUT_OF_DATE_KHR) {
            if (!vk_swapchain(f->w, f->h, f->vsync)) return;
            q = vkAcquireNextImageKHR(vk.dev, vk.swap, UINT64_MAX, r->ready, nullptr, &img);
        }
        vk_ok(q, "acquire");
    }
    size_t need = STAGE_AT + f->npatch * TEX * TEX * 6ul;
    for (int i = 0; i < f->nup; i++) need += f->up[i].n * 4ul * sizeof(Vtx);
    for (int i = 0; i < f->ncell; i++) need += f->cell[i].n * f->cell[i].n * 4ul;
    vk_stage(vk.cur, need);
    vk_ok(vkResetFences(vk.dev, 1, &r->fence), "reset");
    vk_begin(c);
    memcpy(r->buf.map + UBO_AT, &f->u, sizeof f->u);
    memcpy(r->buf.map + UI_AT, f->ui, f->nui * sizeof(Vtx));
    size_t at = STAGE_AT;
    vk_sync(c);
    for (int i = 0; i < f->nup; i++) {
        const Upload *u = f->up + i;
        Buf *b = vk.block + u->block;
        size_t n = u->n * 4ul * sizeof(Vtx);
        if (!b->b) *b = vk_buffer(BLOCK_QUADS * 4ul * sizeof(Vtx), VK_BUFFER_USAGE_VERTEX_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, false);
        memcpy(r->buf.map + at, u->v, n);
        vkCmdCopyBuffer(c, r->buf.b, b->b, 1, &(VkBufferCopy){at, u->first * 4ul * sizeof(Vtx), n});
        at += n;
    }
    for (int i = 0; i < f->npatch; i++) vk_layer(c, &r->buf, &at, f->patch[i].layer, f->patch[i].px);
    for (const Cell *q = f->cell; q < f->cell + f->ncell; q++) {
        memcpy(r->buf.map + at, q->px, q->n * q->n * 4);
        vkCmdCopyBufferToImage(c, r->buf.b, vk.gui.img, VK_IMAGE_LAYOUT_GENERAL, 1, &(VkBufferImageCopy){.bufferOffset = at, .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, q->layer, 1}, .imageOffset = {q->x, q->y, 0}, .imageExtent = {q->n, q->n, 1}});
        at += q->n * q->n * 4;
    }
    for (int i = 0; i < 2; i++) vk_barrier(c, vk.color[i].img, VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_GENERAL);
    vk_barrier(c, vk.depth.img, VK_IMAGE_ASPECT_DEPTH_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_GENERAL);
    VkExtent2D e = {vk.w, vk.h};
    vk_target(c, f, 0, true);
    vkCmdSetViewport(c, 0, 1, &(VkViewport){0, vk.h, vk.w, -vk.h, 0, 1});
    vkCmdSetScissor(c, 0, 1, &(VkRect2D){{0, 0}, e});
    vkCmdBindDescriptorSets(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.layout, 0, 1, r->set, 0, nullptr);
    vkCmdBindIndexBuffer(c, vk.ibo.b, 0, VK_INDEX_TYPE_UINT32);
    vkCmdBindVertexBuffers(c, 0, 1, &r->buf.b, &(VkDeviceSize){UI_AT});
    if (f->world) {
        vkCmdBindPipeline(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.pipe[P_SKY]);
        vkCmdDraw(c, 3, 1, 0, 0);
        vkCmdBindPipeline(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.pipe[P_SOLID]);
        vk_chunks(c, f->solid, f->nsolid, .5f);
        vkCmdBindPipeline(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.pipe[P_TRANS]);
        vk_chunks(c, f->trans, f->ntrans, .01f);
    }
    vkCmdBindVertexBuffers(c, 0, 1, &r->buf.b, &(VkDeviceSize){UI_AT});
    float o[4];
    if (f->pano) pano_view(f, o), vk_full(c, P_PANO, o);
    int cross = f->cross < 0 ? 0 : f->cross + 4;
    vk_ui(c, P_UI, 0, cross - 4), vk_ui(c, P_CROSS, cross - 4, cross), vk_ui(c, P_UI, cross, f->back);
    for (int i = 0; i < 6 && f->blur; i++) {
        vkCmdEndRendering(c);
        vk_target(c, f, ~i & 1, false);
        vkCmdBindDescriptorSets(c, VK_PIPELINE_BIND_POINT_GRAPHICS, vk.layout, 0, 1, r->set + (i & 1), 0, nullptr);
        vk_full(c, P_BLUR, (float[]){i & 1 ? 0 : 1.f / f->w, i & 1 ? 1.f / f->h : 0, 0, f->blur});
    }
    vk_ui(c, P_UI, f->back, f->nui);
    vkCmdEndRendering(c);
    vk_sync(c);
    Buf shot = {};
    if (f->shot) {
        shot = vk_buffer(vk.w * vk.h * 4ul, VK_BUFFER_USAGE_TRANSFER_DST_BIT, true);
        vkCmdCopyImageToBuffer(c, vk.color[0].img, VK_IMAGE_LAYOUT_GENERAL, shot.b, 1, &(VkBufferImageCopy){.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {vk.w, vk.h, 1}});
    }
    if (vk.win) {
        vk_barrier(c, vk.images[img], VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL);
        VkImageBlit b = {{VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, {{}, {vk.w, vk.h, 1}}, {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, {{}, {vk.w, vk.h, 1}}};
        vkCmdBlitImage(c, vk.color[0].img, VK_IMAGE_LAYOUT_GENERAL, vk.images[img], VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &b, VK_FILTER_NEAREST);
        vk_barrier(c, vk.images[img], VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, VK_IMAGE_LAYOUT_PRESENT_SRC_KHR);
    }
    vk_ok(vkEndCommandBuffer(c), "end");
    int s = vk.win != nullptr;
    vk_ok(vkQueueSubmit(vk.queue, 1, &(VkSubmitInfo){VK_STRUCTURE_TYPE_SUBMIT_INFO, .waitSemaphoreCount = s, .pWaitSemaphores = &r->ready, .pWaitDstStageMask = &(VkPipelineStageFlags){VK_PIPELINE_STAGE_ALL_COMMANDS_BIT}, .commandBufferCount = 1, .pCommandBuffers = &c, .signalSemaphoreCount = s, .pSignalSemaphores = vk.done + img}, r->fence), "submit");
    if (f->shot) {
        vk_ok(vkQueueWaitIdle(vk.queue), "wait");
        memcpy(f->shot, shot.map, f->w * f->h * 4ul);
        vk_free_buffer(&shot);
    }
    if (vk.win) {
        VkResult q = vkQueuePresentKHR(vk.queue, &(VkPresentInfoKHR){VK_STRUCTURE_TYPE_PRESENT_INFO_KHR, .waitSemaphoreCount = 1, .pWaitSemaphores = vk.done + img, .swapchainCount = 1, .pSwapchains = &vk.swap, .pImageIndices = &img});
        if (q == VK_ERROR_OUT_OF_DATE_KHR) vk.w = 0;
        else vk_ok(q, "present");
    }
    vk.cur = (vk.cur + 1) % FRAMES;
}

static void vk_quit(void) {
    if (vk.dev) {
        vkDeviceWaitIdle(vk.dev);
        vk_drop_swapchain();
        for (int i = 0; i < PIPES; i++) vkDestroyPipeline(vk.dev, vk.pipe[i], nullptr);
        for (int i = 0; i < FRAMES; i++) vkDestroyFence(vk.dev, vk.fr[i].fence, nullptr), vkDestroySemaphore(vk.dev, vk.fr[i].ready, nullptr), vk_free_buffer(&vk.fr[i].buf);
        for (int i = 0; i < BLOCKS_MAX; i++) vk_free_buffer(vk.block + i);
        vk_free_buffer(&vk.ibo), vk_free_image(&vk.tex), vk_free_image(&vk.gui);
        vkDestroySampler(vk.dev, vk.sampler, nullptr), vkDestroySampler(vk.dev, vk.smooth, nullptr), vkDestroyDescriptorPool(vk.dev, vk.dpool, nullptr), vkDestroyPipelineLayout(vk.dev, vk.layout, nullptr);
        vkDestroyDescriptorSetLayout(vk.dev, vk.set_layout, nullptr), vkDestroyCommandPool(vk.dev, vk.pool, nullptr), vkDestroyDevice(vk.dev, nullptr);
    }
    if (vk.surf) vkDestroySurfaceKHR(vk.inst, vk.surf, nullptr);
    if (vk.inst) vkDestroyInstance(vk.inst, nullptr);
    memset(&vk, 0, sizeof vk);
}

static const Gpu VULKAN = {"Vulkan", vk_init, vk_draw, vk_quit};
#endif

enum { GRID = 64, RD_MAX = 24 };

typedef struct {
    Job j;
    void *next;
    int cx, cz, ver;
    Chunk *nb[9], *raw, *out;
    Decor *de[9], *deco;
    Mesh *mesh;
} Task;

typedef struct {
    int cx, cz, ver, sent, block, ntrans, nsolid, top;
    u32 first;
    bool live, gen, dress, busy, edited;
    Chunk *raw, *c;
    Decor *deco;
} Slot;

static struct {
    Slot s[GRID * GRID];
    _Atomic(Task *) done;
    atomic_int flying;
    int ring[(2 * RD_MAX + 3) * (2 * RD_MAX + 3)][2], nring, rd, seen;
    Mesh *up[256];
    int nup;
    char dir[600];
    bool open, lean;
} world;

static struct {
    struct { u32 at, n; } f[4096];
    int n;
    bool used;
} heap[BLOCKS_MAX];

static bool heap_take(u32 n, int *block, u32 *at) {
    for (int b = 0; b < BLOCKS_MAX; b++) {
        if (!heap[b].used) heap[b].used = true, heap[b].n = 1, heap[b].f[0].at = 0, heap[b].f[0].n = BLOCK_QUADS;
        for (int i = 0; i < heap[b].n; i++) {
            if (heap[b].f[i].n < n) continue;
            *block = b, *at = heap[b].f[i].at;
            heap[b].f[i].at += n;
            if (!(heap[b].f[i].n -= n)) memmove(heap[b].f + i, heap[b].f + i + 1, (--heap[b].n - i) * sizeof *heap[b].f);
            return true;
        }
    }
    return false;
}

static void heap_give(int b, u32 at, u32 n) {
    typeof(&heap[b].f[0]) f = heap[b].f;
    int i = 0;
    while (i < heap[b].n && f[i].at < at) i++;
    bool lo = i && f[i - 1].at + f[i - 1].n == at, hi = i < heap[b].n && at + n == f[i].at;
    if (lo && hi) f[i - 1].n += n + f[i].n, memmove(f + i, f + i + 1, (--heap[b].n - i) * sizeof *f);
    else if (lo) f[i - 1].n += n;
    else if (hi) f[i].at = at, f[i].n += n;
    else {
        if (heap[b].n == LEN(heap[b].f)) die("mesh memory is too fragmented");
        memmove(f + i + 1, f + i, (heap[b].n++ - i) * sizeof *f);
        f[i].at = at, f[i].n = n;
    }
}

static Slot *slot(int cx, int cz) { return world.s + ((cz & (GRID - 1)) * GRID | (cx & (GRID - 1))); }

static Chunk *chunk_at(int cx, int cz) {
    Slot *s = slot(cx, cz);
    return s->live && s->cx == cx && s->cz == cz ? s->c : nullptr;
}

static int get_block(int x, int y, int z) {
    Chunk *c = chunk_at(x >> 4, z >> 4);
    return c ? at(c, x & 15, y, z & 15) : -1;
}

static char *chunk_path(int cx, int cz) { return fmt("%s/%d.%d.chunk", world.dir, cx, cz); }

static bool write_file(const char *path, const void *d, size_t n) {
    char *t = fmt("%s.part", path);
    FILE *f = fopen(t, "wb");
    bool ok = f && fwrite(d, 1, n, f) == n && !fflush(f) && !fsync(fileno(f));
    if (f) ok &= !fclose(f);
    ok = ok && !rename(t, path);
    if (!ok) fprintf(stderr, "whisker: cannot save %s: %s\n", path, strerror(errno));
    free(t);
    return ok;
}

static void chunk_save(Slot *s) {
    if (!s->edited || !s->c) return;
    char *p = chunk_path(s->cx, s->cz);
    Flat *f = chunk_flat(s->c, s->c->top);
    s->edited = !write_file(p, f, sizeof *f + f->top * 512ul);
    free(f), free(p);
}

static Chunk *chunk_load(int cx, int cz) {
    char *p = chunk_path(cx, cz);
    size_t n;
    Flat *c = (Flat *)slurp(p, &n);
    free(p);
    if (!c) return nullptr;
    bool ok = n >= sizeof *c && c->cx == cx && c->cz == cz && c->top >= 0 && c->top <= HEIGHT && n == sizeof *c + c->top * 512ul;
    for (int i = 0; ok && i < c->top * 256; i++) ok = c->b[i] < nstates;
    for (int i = 0; ok && i < 256; i++) ok = c->biome[i] < W.nbiome;
    if (!ok) {
        fprintf(stderr, "whisker: chunk %d,%d is damaged and was generated again\n", cx, cz);
        return free(c), nullptr;
    }
    return chunk_pack(c);
}

static void finish(Task *t) {
    Task *h = atomic_load(&world.done);
    do t->next = h;
    while (!atomic_compare_exchange_weak(&world.done, &h, t));
}

static void raw_run(Job *j) {
    Task *t = (Task *)j;
    t->raw = generate(t->cx, t->cz);
    finish(t);
}

static void decor_run(Job *j) {
    Task *t = (Task *)j;
    t->deco = decorate(t->nb);
    for (int i = 0; i < 9; i++) chunk_drop(t->nb[i]);
    finish(t);
}

static void final_run(Job *j) {
    Task *t = (Task *)j;
    if (!(t->out = chunk_load(t->cx, t->cz))) t->out = assemble(t->nb[4], t->de);
    chunk_drop(t->nb[4]);
    for (int i = 0; i < 9; i++) decor_drop(t->de[i]);
    finish(t);
}

static void mesh_run(Job *j) {
    Task *t = (Task *)j;
    t->mesh = mesh_build(t->nb);
    for (int i = 0; i < 9; i++) chunk_drop(t->nb[i]);
    finish(t);
}

static void slot_unmesh(Slot *s) {
    if (s->nsolid + s->ntrans) heap_give(s->block, s->first, s->nsolid + s->ntrans);
    s->nsolid = s->ntrans = 0;
}

static void slot_free(Slot *s) {
    if (!s->live) return;
    chunk_save(s);
    slot_unmesh(s);
    chunk_drop(s->c), chunk_drop(s->raw), decor_drop(s->deco);
    *s = (Slot){};
}

static void world_drain(void) {
    for (Task *t = atomic_exchange(&world.done, nullptr), *n; t; t = n) {
        n = t->next;
        atomic_fetch_sub(&world.flying, 1);
        Slot *s = slot(t->cx, t->cz);
        bool mine = s->live && s->cx == t->cx && s->cz == t->cz;
        if (t->raw) {
            if (mine && !s->raw) s->raw = t->raw, s->gen = false;
            else chunk_drop(t->raw);
        } else if (t->deco) {
            if (mine && !s->deco) s->deco = t->deco, s->dress = false;
            else decor_drop(t->deco);
        } else if (t->out) {
            if (mine && !s->c) s->c = t->out, s->busy = false, s->ver++, chunk_drop(s->raw), s->raw = nullptr;
            else chunk_drop(t->out);
        } else if (mine && world.nup < LEN(world.up)) s->busy = false, world.up[world.nup++] = t->mesh, t->mesh = nullptr;
        else if (mine) s->busy = false, s->sent = 0;
        if (t->mesh) free(t->mesh->v), free(t->mesh);
        free(t);
    }
}

static Task *task(int cx, int cz, void (*run)(Job *)) {
    Task *t = xalloc(sizeof *t);
    t->j.run = run, t->cx = cx, t->cz = cz;
    atomic_fetch_add(&world.flying, 1);
    return t;
}

static Slot *claim(int cx, int cz) {
    Slot *s = slot(cx, cz);
    if (!s->live) *s = (Slot){.cx = cx, .cz = cz, .live = true};
    return s;
}

static Chunk *want_raw(int cx, int cz) {
    Slot *s = claim(cx, cz);
    if (!s->raw && !s->gen) s->gen = true, submit(&task(cx, cz, raw_run)->j);
    return s->raw;
}

static Decor *want_decor(int cx, int cz) {
    Slot *s = claim(cx, cz);
    if (s->deco || s->dress) return s->deco;
    Chunk *nb[9];
    bool all = true;
    for (int k = 0; k < 9; k++) all &= (nb[k] = want_raw(cx + k % 3 - 1, cz + k / 3 - 1)) != nullptr;
    if (!all) return nullptr;
    Task *t = task(cx, cz, decor_run);
    for (int k = 0; k < 9; k++) atomic_fetch_add(&nb[k]->refs, 1), t->nb[k] = nb[k];
    s->dress = true;
    submit(&t->j);
    return nullptr;
}

static void want_chunk(Slot *s) {
    Decor *de[9];
    bool all = true;
    for (int k = 0; k < 9; k++) all &= (de[k] = want_decor(s->cx + k % 3 - 1, s->cz + k / 3 - 1)) != nullptr;
    if (!want_raw(s->cx, s->cz) || !all) return;
    Task *t = task(s->cx, s->cz, final_run);
    for (int k = 0; k < 9; k++) atomic_fetch_add(&de[k]->refs, 1), t->de[k] = de[k];
    atomic_fetch_add(&s->raw->refs, 1), t->nb[4] = s->raw;
    s->busy = true;
    submit(&t->j);
}

static void world_lean(void) {
    world.lean = true;
    for (int i = 0; i < GRID * GRID; i++) {
        Slot *s = world.s + i;
        if (!s->live) continue;
        bool all = true;
        for (int k = 0; k < 9; k++) all &= chunk_at(s->cx + k % 3 - 1, s->cz + k / 3 - 1) != nullptr;
        if (s->c) chunk_drop(s->raw), s->raw = nullptr;
        if (all) decor_drop(s->deco), s->deco = nullptr;
    }
}

static void world_stream(int px, int pz) {
    int cx = px >> 4, cz = pz >> 4, r = world.rd, limit = pool.n * 3;
    for (int i = 0; i < GRID * GRID; i++) {
        Slot *s = world.s + i;
        if (s->live && MAX(abs(s->cx - cx), abs(s->cz - cz)) > r + 4) slot_free(s);
    }
    for (int i = 0; i < world.nring && atomic_load(&world.flying) < limit; i++) {
        int x = cx + world.ring[i][0], z = cz + world.ring[i][1];
        Slot *s = claim(x, z);
        if (s->busy) continue;
        if (!s->c) want_chunk(s);
        else if (s->sent != s->ver && MAX(abs(x - cx), abs(z - cz)) <= r) {
            Chunk *nb[9];
            bool all = true;
            for (int k = 0; k < 9; k++) all &= (nb[k] = chunk_at(x + k % 3 - 1, z + k / 3 - 1)) != nullptr;
            if (!all) continue;
            Task *t = task(x, z, mesh_run);
            for (int k = 0; k < 9; k++) atomic_fetch_add(&nb[k]->refs, 1), t->nb[k] = nb[k];
            s->busy = true, s->sent = s->ver;
            submit(&t->j);
        }
    }
    if (atomic_load(&world.flying)) world.lean = false;
    else if (!world.lean) world_lean();
}

static int world_uploads(Upload *out) {
    size_t bytes = 0;
    int n = 0, k = 0;
    for (; k < world.nup; k++) {
        Mesh *m = world.up[k];
        Slot *s = slot(m->cx, m->cz);
        u32 q = (m->nsolid + m->ntrans) / 4;
        if (bytes + q * 64ul > UPLOAD_MAX && bytes) break;
        if (s->live && s->cx == m->cx && s->cz == m->cz) {
            slot_unmesh(s);
            s->top = m->top;
            if (q && heap_take(q, &s->block, &s->first)) {
                s->nsolid = m->nsolid / 4, s->ntrans = m->ntrans / 4;
                out[n++] = (Upload){s->block, s->first, q, m->v};
                bytes += q * 64ul;
            } else if (q) die("out of mesh memory, lower the render distance");
        }
    }
    return world.seen = k, n;
}

static void world_uploaded(void) {
    for (int i = 0; i < world.seen; i++) free(world.up[i]->v), free(world.up[i]);
    memmove(world.up, world.up + world.seen, (world.nup -= world.seen) * sizeof *world.up);
    world.seen = 0;
}

static void set_block(int x, int y, int z, int st) {
    Slot *s = slot(x >> 4, z >> 4);
    if ((unsigned)(y - MINY) >= HEIGHT || !chunk_at(x >> 4, z >> 4)) return;
    int top = MAX(s->c->top, y - MINY + 1), i = (z & 15) << 4 | (x & 15);
    Flat *c = chunk_flat(s->c, top);
    c->top = top;
    c->b[(y - MINY) << 8 | i] = st;
    int h = MAX(c->height[i], y - MINY);
    while (h >= 0 && c->b[h << 8 | i] == S_AIR) h--;
    c->height[i] = h;
    chunk_drop(s->c);
    s->c = chunk_pack(c), s->edited = true;
    for (int k = 0; k < 9; k++) {
        Slot *n = slot((x >> 4) + k % 3 - 1, (z >> 4) + k / 3 - 1);
        if (n->live) n->ver++;
    }
}

static int ring_cmp(const void *a, const void *b) {
    const int *p = a, *q = b, d = p[0] * p[0] + p[1] * p[1] - q[0] * q[0] - q[1] * q[1];
    return d ? d : p[0] != q[0] ? p[0] - q[0] : p[1] - q[1];
}

static void world_distance(int rd) {
    world.rd = CLAMP(rd, 2, RD_MAX), world.nring = 0;
    for (int z = -world.rd - 1; z <= world.rd + 1; z++)
        for (int x = -world.rd - 1; x <= world.rd + 1; x++) world.ring[world.nring][0] = x, world.ring[world.nring++][1] = z;
    qsort(world.ring, world.nring, sizeof *world.ring, ring_cmp);
}

static void world_close(void) {
    while (atomic_load(&world.flying)) world_drain(), usleep(500);
    for (int i = 0; i < GRID * GRID; i++) slot_free(world.s + i);
    world.seen = world.nup;
    world_uploaded();
    world.open = false;
}

static void world_open(const char *dir, i64 seed) {
    if (world.open) world_close();
    world_init(seed);
    features_init();
    tints_init();
    snprintf(world.dir, sizeof world.dir, "%s/saves/%s", home, dir);
    char *p = fmt("%s/x", world.dir);
    mkdirs(p);
    free(p);
    world.open = true;
}

static void world_remesh(void) {
    memset(heap, 0, sizeof heap);
    world.seen = world.nup;
    world_uploaded();
    for (int i = 0; i < GRID * GRID; i++) world.s[i].nsolid = world.s[i].ntrans = 0, world.s[i].ver++;
}

typedef struct { short id; u8 n; } Stack;

static struct {
    double pos[3], old[3], vel[3];
    float yaw, pitch, fov, eye;
    bool ground, fly, sprint, sneak, wall, wet;
    int sel;
    Stack inv[41];
    i64 time;
} me;

typedef struct { double a[3], b[3]; } Box;

static Box body_box(void) {
    double h = me.sneak && !me.fly ? 1.5 : 1.8;
    return (Box){{me.pos[0] - .3, me.pos[1], me.pos[2] - .3}, {me.pos[0] + .3, me.pos[1] + h, me.pos[2] + .3}};
}

static double sweep(const Box *b, int ax, double d) {
    int lo[3], hi[3], u = (ax + 1) % 3, w = (ax + 2) % 3;
    for (int i = 0; i < 3; i++) lo[i] = floor(b->a[i] - (i == ax && d < 0 ? -d : 0)) - (i == 1), hi[i] = floor(b->b[i] + (i == ax && d > 0 ? d : 0));
    for (int x = lo[0]; x <= hi[0]; x++)
        for (int y = lo[1]; y <= hi[1]; y++)
            for (int z = lo[2]; z <= hi[2]; z++) {
                int s = get_block(x, y, z), o[3] = {x, y, z};
                static const float cube[1][6] = {{0, 0, 0, 1, 1, 1}};
                if (s >= 0 && blk[state_blk[s]].flags & (F_AIR | F_NOCOL | F_WATER | F_LAVA)) continue;
                const State *m = s < 0 ? nullptr : state_get(s);
                const float(*q)[6] = m ? m->box : cube;
                for (int i = 0; i < (m ? m->nbox : 1); i++) {
                    if (b->b[u] <= o[u] + q[i][u] + 1e-7 || b->a[u] >= o[u] + q[i][u + 3] - 1e-7 || b->b[w] <= o[w] + q[i][w] + 1e-7 || b->a[w] >= o[w] + q[i][w + 3] - 1e-7) continue;
                    double f = o[ax] + q[i][ax] - b->b[ax], n = o[ax] + q[i][ax + 3] - b->a[ax];
                    if (d > 0 && f >= -1e-7) d = MIN(d, MAX(f, 0));
                    if (d < 0 && n <= 1e-7) d = MAX(d, MIN(n, 0));
                }
            }
    return fabs(d) < 1e-7 ? 0 : d;
}

static void shift(Box *b, int ax, double d) { b->a[ax] += d, b->b[ax] += d; }

static void slide(Box *b, double d[3]) {
    int order[3] = {1, fabs(d[0]) < fabs(d[2]) ? 2 : 0, fabs(d[0]) < fabs(d[2]) ? 0 : 2};
    for (int i = 0; i < 3; i++) shift(b, order[i], d[order[i]] = sweep(b, order[i], d[order[i]]));
}

static void move(void) {
    double d[3] = {me.vel[0], me.vel[1], me.vel[2]}, want[3];
    Box b = body_box(), at = b;
    if (me.sneak && me.ground && !me.fly)
        for (int ax = 0; ax < 3; ax += 2)
            while (d[ax]) {
                Box q = b;
                shift(&q, ax, d[ax]);
                if (ax == 2) shift(&q, 0, d[0]);
                if (sweep(&q, 1, -.6) != -.6) break;
                d[ax] = fabs(d[ax]) < .05 ? 0 : d[ax] - copysign(.05, d[ax]);
            }
    memcpy(want, d, sizeof d);
    slide(&b, d);
    bool hit = d[0] != want[0] || d[2] != want[2], land = d[1] != want[1] && want[1] < 0;
    if (hit && (me.ground || land)) {
        double e[3] = {want[0], .6, want[2]};
        Box q = at;
        slide(&q, e);
        double down = sweep(&q, 1, -e[1]);
        shift(&q, 1, down), e[1] += down;
        if (e[0] * e[0] + e[2] * e[2] > d[0] * d[0] + d[2] * d[2]) memcpy(d, e, sizeof d);
    }
    for (int i = 0; i < 3; i++) {
        me.pos[i] += d[i];
        if (d[i] != want[i] && (i != 1 || d[1] < .5)) me.vel[i] = 0;
    }
    me.ground = land, me.wall = hit;
}

typedef struct { float x, z; bool jump, sneak, sprint; } Input;

static void player_tick(Input in) {
    memcpy(me.old, me.pos, sizeof me.pos);
    me.time++;
    if (!chunk_at((int)floor(me.pos[0]) >> 4, (int)floor(me.pos[2]) >> 4)) return;
    for (int i = 0; i < 3; i++)
        if (fabs(me.vel[i]) < .003) me.vel[i] = 0;
    int feet = get_block(floor(me.pos[0]), floor(me.pos[1] + .1), floor(me.pos[2])), below = get_block(floor(me.pos[0]), floor(me.pos[1] - .500001), floor(me.pos[2]));
    if (feet >= 0) state_get(feet);
    bool wet = feet >= 0 && model.fluid[feet] && !me.fly;
    me.wet = wet, me.sneak = in.sneak && !me.fly;
    me.sprint = (in.sprint || me.sprint) && in.z > 0 && !me.sneak && !(me.wall && !me.fly);
    float x = in.x * .98f, z = in.z * .98f, slip = .6f;
    if (below >= 0 && strstr(blk[state_blk[below]].name, "ice")) slip = strstr(blk[state_blk[below]].name, "blue") ? .989f : .98f;
    if (me.sneak) x *= .3f, z *= .3f;
    float walk = me.sprint ? .13f : .1f, f = me.ground ? slip : 1, speed = wet ? .02f : me.fly ? me.sprint ? .1f : .05f : me.ground ? walk * (.216f / (slip * slip * slip)) : me.sprint ? .025999999f : .02f;
    float s = sinf(me.yaw * (float)M_PI / 180), c = cosf(me.yaw * (float)M_PI / 180), len = x * x + z * z;
    if (me.fly) me.vel[1] += (in.jump - in.sneak) * .15;
    else if (wet) me.vel[1] += (in.jump - in.sneak) * .04;
    else if (in.jump && me.ground) {
        me.vel[1] = MAX((double).42f, me.vel[1]);
        if (me.sprint) me.vel[0] -= s * .2, me.vel[2] += c * .2;
    }
    if (len > 1) x /= sqrtf(len), z /= sqrtf(len);
    me.vel[0] += (x * c - z * s) * speed, me.vel[2] += (z * c + x * s) * speed;
    double y0 = me.pos[1];
    move();
    if (me.fly) {
        for (int i = 0; i < 3; i++) me.vel[i] *= i == 1 ? .6 : .91f * f;
        if (me.ground) me.fly = false;
    } else if (wet) {
        float drag = me.sprint ? .9f : .8f;
        me.vel[0] *= drag, me.vel[2] *= drag, me.vel[1] = me.vel[1] * .8f - (me.sprint ? 0 : .005);
        Box b = body_box();
        shift(&b, 1, .6 - me.pos[1] + y0);
        if (me.wall && sweep(&b, 0, copysign(.01, me.vel[0])) && sweep(&b, 2, copysign(.01, me.vel[2]))) me.vel[1] = .3f;
    } else me.vel[0] *= .91f * f, me.vel[2] *= .91f * f, me.vel[1] = (me.vel[1] - .08) * .98f;
}

typedef struct { int p[3], dir, st; double t; } Hit;

static bool ray_block(const double *o, const double *d, int x, int y, int z, int st, Hit *h) {
    static const float cube[1][6] = {{0, 0, 0, 1, 1, 1}};
    const State *m = state_get(st);
    const float(*q)[6] = m->nbox ? m->box : cube;
    int p[3] = {x, y, z};
    bool any = false;
    for (int i = 0; i < MAX(m->nbox, 1); i++) {
        double lo = -INFINITY, hi = INFINITY;
        int face = 0;
        for (int k = 0; k < 3; k++) {
            double a = (p[k] + q[i][k] - o[k]) / d[k], b = (p[k] + MIN(q[i][k + 3], 1) - o[k]) / d[k];
            if (MIN(a, b) > lo) lo = MIN(a, b), face = (k == 0 ? WEST : k == 1 ? DOWN : NORTH) + (d[k] < 0);
            hi = MIN(hi, MAX(a, b));
        }
        if (lo > hi || lo < 0 || lo >= h->t) continue;
        *h = (Hit){{x, y, z}, face, st, lo};
        any = true;
    }
    return any;
}

static bool raycast(const double *o, const double *d, double reach, Hit *h) {
    int p[3], st[3];
    double t[3], dt[3];
    for (int i = 0; i < 3; i++) p[i] = floor(o[i]), st[i] = d[i] < 0 ? -1 : 1, dt[i] = fabs(1 / d[i]), t[i] = d[i] ? ((d[i] < 0 ? o[i] - p[i] : p[i] + 1 - o[i]) * dt[i]) : INFINITY;
    h->t = reach;
    for (double at = 0; at <= reach;) {
        int s = get_block(p[0], p[1], p[2]);
        if (s >= 0 && !(blk[state_blk[s]].flags & (F_AIR | F_WATER | F_LAVA)) && ray_block(o, d, p[0], p[1], p[2], s, h)) return true;
        int k = t[0] < t[1] ? t[0] < t[2] ? 0 : 2 : t[1] < t[2] ? 1 : 2;
        at = t[k], t[k] += dt[k], p[k] += st[k];
    }
    return false;
}

static int with_prop(int st, const char *k, const char *v) {
    const Blk *b = blk + state_blk[st];
    int p = prop_index(b, k, strlen(k)), i = p < 0 ? -1 : val_index(b, p, v, strlen(v)), m = 1;
    if (i < 0) return st;
    for (int q = b->nprop - 1; q > p; q--) m *= b->nval[q];
    return st + (i - state_val(b, st, p)) * m;
}

static int place_state(int id, const Hit *h, double hy) {
    static const char *dir[] = {"south", "west", "north", "east"}, *face[] = {"down", "up", "north", "south", "west", "east"}, *axis[] = {"y", "y", "z", "z", "x", "x"};
    const Blk *b = blk + id;
    int look = (int)floorf(me.yaw / 90 + .5f) & 3, st = b->first + b->def;
    bool stairs = strstr(b->name, "stairs"), top = h->dir == DOWN || (h->dir != UP && hy > .5);
    st = with_prop(st, "axis", axis[h->dir]);
    bool away = stairs || strstr(b->name, "door") || strstr(b->name, "_bed") || strstr(b->name, "fence_gate");
    st = with_prop(st, "facing", dir[away && !strstr(b->name, "trapdoor") ? look : look ^ 2]);
    if (strstr(b->name, "wall_") || strstr(b->name, "ladder")) st = with_prop(st, "facing", face[h->dir]);
    if (stairs || strstr(b->name, "trapdoor")) st = with_prop(st, "half", top ? "top" : "bottom");
    return with_prop(st, "type", top ? "top" : "bottom");
}

enum { O_API, O_RD, O_FOV, O_VSYNC, O_SCALE, O_SENS, O_GAMMA, O_FPS, O_FULL, O_BLUR, O_INVX, O_INVY, O_FREQ, O_VOL, OPTS = O_VOL + 11 };
static u32 opt[OPTS] = {0, 12, 70, 1, 0, 100, 50, 120, 0, 5, 0, 0, 0, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100};
static const struct { const char *key; u32 lo, hi, step; const char *label; } OPT[OPTS] = {
    {"preferredGraphicsBackend", 0, 2, 0, "options.graphicsApi"}, {"renderDistance", 2, RD_MAX, 1, "options.renderDistance"}, {"fov", 30, 110, 1, "options.fov"}, {"enableVsync", 0, 1, 0, "options.vsync"}, {"guiScale", 0, 32, 0, "options.guiScale"},
    {"mouseSensitivity", 0, 200, 1, "options.sensitivity"}, {"gamma", 0, 100, 1, "options.gamma"}, {"maxFps", 10, 260, 10, "options.framerateLimit"}, {"fullscreen", 0, 1, 0, "options.fullscreen"},
    {"menuBackgroundBlurriness", 0, 10, 1, "options.accessibility.menu_background_blurriness"}, {"invertXMouse", 0, 1, 0, "options.invertMouseX"}, {"invertYMouse", 0, 1, 0, "options.invertMouseY"}, {"musicFrequency", 0, 2, 0, "options.music_frequency"},
    {"soundCategory_master", 0, 100, 1, "soundCategory.master"}, {"soundCategory_music", 0, 100, 1, "soundCategory.music"}, {"soundCategory_record", 0, 100, 1, "soundCategory.record"}, {"soundCategory_weather", 0, 100, 1, "soundCategory.weather"},
    {"soundCategory_block", 0, 100, 1, "soundCategory.block"}, {"soundCategory_hostile", 0, 100, 1, "soundCategory.hostile"}, {"soundCategory_neutral", 0, 100, 1, "soundCategory.neutral"}, {"soundCategory_player", 0, 100, 1, "soundCategory.player"},
    {"soundCategory_ambient", 0, 100, 1, "soundCategory.ambient"}, {"soundCategory_voice", 0, 100, 1, "soundCategory.voice"}, {"soundCategory_ui", 0, 100, 1, "soundCategory.ui"}};
static const char *const API[] = {"default", "opengl", "vulkan"};

static void options_load(void) {
    char *p = fmt("%s/options.txt", home), *s = slurp(p, nullptr);
    for (char *l = s; l && *l; l += strcspn(l, "\n"), l += *l == '\n')
        for (int i = 0; i < LEN(OPT); i++) {
            size_t n = strlen(OPT[i].key);
            if (strncmp(l, OPT[i].key, n) || l[n] != ':') continue;
            if (i) opt[i] = CLAMP((u32)strtoul(l + n + 1, nullptr, 10), OPT[i].lo, OPT[i].hi);
            else for (int k = 0; k < 3; k++) if (!strncmp(l + n + 2, API[k], strlen(API[k]))) opt[0] = k;
        }
    free(s), free(p);
}

static void options_save(void) {
    char b[2048], *p = fmt("%s/options.txt", home);
    int n = snprintf(b, sizeof b, "%s:\"%s\"\n", OPT[0].key, API[opt[0]]);
    for (int i = 1; i < LEN(OPT); i++) n += snprintf(b + n, sizeof b - n, "%s:%u\n", OPT[i].key, opt[i]);
    mkdirs(p);
    write_file(p, b, n);
    free(p);
}

static GLFWwindow *win;
static const Gpu *gpu;
static bool down[GLFW_KEY_LAST + 1], hit[GLFW_KEY_LAST + 1], mdown[8], mhit[8];
static double mx, my, look_x, look_y, wheel;
static char typed[32];
static bool grabbed;

static void on_key(GLFWwindow *w, int k, int sc, int a, int m) {
    (void)w, (void)sc, (void)m;
    if (k < 0) return;
    if (a == GLFW_PRESS || k == GLFW_KEY_BACKSPACE || k == GLFW_KEY_DELETE || k == GLFW_KEY_LEFT || k == GLFW_KEY_RIGHT) hit[k] |= a != GLFW_RELEASE;
    down[k] = a != GLFW_RELEASE;
}

static void on_char(GLFWwindow *w, unsigned c) {
    (void)w;
    size_t n = strlen(typed);
    if (n + 5 < sizeof typed) typed[n + g_unichar_to_utf8(c, typed + n)] = 0;
}

static void on_button(GLFWwindow *w, int b, int a, int m) {
    (void)w, (void)m;
    if (b > 7) return;
    if (a == GLFW_PRESS) mhit[b] = true;
    mdown[b] = a == GLFW_PRESS;
}

static void on_move(GLFWwindow *w, double x, double y) {
    int ww, wh, fw, fh;
    glfwGetWindowSize(w, &ww, &wh), glfwGetFramebufferSize(w, &fw, &fh);
    if (grabbed) look_x += x - mx, look_y += y - my, mx = x, my = y;
    else mx = x * fw / MAX(ww, 1), my = y * fh / MAX(wh, 1);
}

static void on_wheel(GLFWwindow *w, double x, double y) {
    (void)w, (void)x;
    wheel += y;
}

static void on_focus(GLFWwindow *w, int f) {
    (void)w;
    if (!f) memset(down, 0, sizeof down), memset(mdown, 0, sizeof mdown);
}

static void grab(bool on) {
    if (on == grabbed) return;
    grabbed = on;
    glfwSetInputMode(win, GLFW_CURSOR, on ? GLFW_CURSOR_DISABLED : GLFW_CURSOR_NORMAL);
    if (glfwRawMouseMotionSupported()) glfwSetInputMode(win, GLFW_RAW_MOUSE_MOTION, on);
    glfwGetCursorPos(win, &mx, &my);
    look_x = look_y = 0;
}

static void options_apply(int o) {
    static int at[4];
    if (o == O_RD && world.open) world_distance(opt[O_RD]);
    if (o != O_FULL || !win || !!glfwGetWindowMonitor(win) == (int)opt[O_FULL]) return;
    GLFWmonitor *m = glfwGetPrimaryMonitor();
    const GLFWvidmode *v = m ? glfwGetVideoMode(m) : nullptr;
    if (opt[O_FULL] && v) glfwGetWindowPos(win, at, at + 1), glfwGetWindowSize(win, at + 2, at + 3), glfwSetWindowMonitor(win, m, 0, 0, v->width, v->height, v->refreshRate);
    else if (at[2]) glfwSetWindowMonitor(win, nullptr, at[0], at[1], at[2], at[3], GLFW_DONT_CARE);
}

static void gpu_stop(void) {
    if (gpu) gpu->quit();
    if (win) glfwDestroyWindow(win);
    gpu = nullptr, win = nullptr, grabbed = false;
}

static bool gpu_start(int pref, bool show, bool strict) {
    int w = 1280, h = 720;
    if (win) glfwGetWindowSize(win, &w, &h);
    gpu_stop();
#ifdef WHISKER_VULKAN
    const Gpu *try[2] = {&VULKAN, &GL};
    if (pref == 1) try[0] = &GL, try[1] = &VULKAN;
#else
    const Gpu *try[] = {&GL};
    if (strict && pref == 2) return false;
#endif
    for (int i = 0; i < (strict ? 1 : LEN(try)); i++) {
        bool api = try[i] == &GL;
        glfwDefaultWindowHints();
        glfwWindowHint(GLFW_VISIBLE, show);
        glfwWindowHint(GLFW_CLIENT_API, api ? GLFW_OPENGL_API : GLFW_NO_API);
        if (api) glfwWindowHint(GLFW_CONTEXT_VERSION_MAJOR, 4), glfwWindowHint(GLFW_CONTEXT_VERSION_MINOR, 6), glfwWindowHint(GLFW_OPENGL_PROFILE, GLFW_OPENGL_CORE_PROFILE);
        glfwWindowHintString(GLFW_WAYLAND_APP_ID, "whisker"), glfwWindowHintString(GLFW_X11_CLASS_NAME, "whisker");
        if (api || show) {
            if (!api && !glfwVulkanSupported()) continue;
            if (!(win = glfwCreateWindow(w, h, "Whisker " VERSION, nullptr, nullptr))) continue;
        }
        gpu = try[i];
        if (gpu->init(win)) {
            if (!win) return true;
            glfwSetKeyCallback(win, on_key), glfwSetCharCallback(win, on_char), glfwSetMouseButtonCallback(win, on_button), glfwSetCursorPosCallback(win, on_move);
            glfwSetScrollCallback(win, on_wheel), glfwSetWindowFocusCallback(win, on_focus);
            return true;
        }
        fprintf(stderr, "whisker: %s is not available\n", gpu->name);
        gpu_stop();
    }
    return false;
}

enum { WHITE = 0xffffffff, GREY = 0xffa0a0a0, SHADOW = 1, BOLD = 2, UNDER = 4 };

typedef struct { float c[4]; } Clip;
typedef struct { char s[64]; int cur, off; } Field;
typedef struct { double at; bool drag; } Scroll;

static struct {
    Vtx v[UI_MAX];
    int n, w, h, s, gw, gh;
    float m[6], alpha, spin, mx, my;
    Clip clip;
    double t;
    const void *drag, *focus;
    char tip[256];
    bool boxed;
} ui;

static void sound_ui(void);

static void ui_quad(const float p[4][2], const float uv[4][2], u32 layer, u32 argb) {
    if (ui.n + 4 > UI_MAX) return;
    u32 c = (argb >> 16 & 255) | (argb & 0xff00) | (argb & 255) << 16 | (u32)((argb >> 24) * ui.alpha + .5f) << 24;
    for (int i = 0; i < 4; i++)
        ui.v[ui.n++] = (Vtx){CLAMP((p[i][0] + 1024) * 4, 0, 65535), CLAMP((p[i][1] + 1024) * 4, 0, 65535), uv[i][0] * 32 + .5f, uv[i][1] * 32 + .5f, layer & GUI ? layer << 20 : 1u << 20 | 0x40100, c};
}

static void blit(float x, float y, float w, float h, u32 layer, float u, float v, float uw, float vh, u32 argb) {
    const float *m = ui.m, *c = ui.clip.c;
    if (m[1] || m[2]) {
        float p[4][2], q[4][2] = {{u, v}, {u, v + vh}, {u + uw, v + vh}, {u + uw, v}}, a[4][2] = {{x, y}, {x, y + h}, {x + w, y + h}, {x + w, y}};
        for (int i = 0; i < 4; i++) p[i][0] = m[0] * a[i][0] + m[2] * a[i][1] + m[4], p[i][1] = m[1] * a[i][0] + m[3] * a[i][1] + m[5];
        ui_quad(p, q, layer, argb);
        return;
    }
    float x0 = m[0] * x + m[4], y0 = m[3] * y + m[5], sx = m[0] * w, sy = m[3] * h, a = MAX(x0, c[0]), b = MAX(y0, c[1]), d = MIN(x0 + sx, c[2]), e = MIN(y0 + sy, c[3]);
    if (a >= d || b >= e) return;
    float u0 = u + (a - x0) / sx * uw, u1 = u + (d - x0) / sx * uw, v0 = v + (b - y0) / sy * vh, v1 = v + (e - y0) / sy * vh;
    ui_quad((float[4][2]){{a, b}, {a, e}, {d, e}, {d, b}}, (float[4][2]){{u0, v0}, {u0, v1}, {u1, v1}, {u1, v0}}, layer, argb);
}

static void fill(float x, float y, float w, float h, u32 argb) { blit(x, y, w, h, 1, 0, 0, 0, 0, argb); }

static Clip clip(float x, float y, float w, float h) {
    Clip old = ui.clip;
    float *c = ui.clip.c, *m = ui.m;
    c[0] = MAX(c[0], m[0] * x + m[4]), c[1] = MAX(c[1], m[3] * y + m[5]), c[2] = MIN(c[2], m[0] * (x + w) + m[4]), c[3] = MIN(c[3], m[3] * (y + h) + m[5]);
    return old;
}

static const Sprite *sprite(const char *name) {
    const Sprite *s = sprite_find(name);
    if (!s) die("missing interface texture %s", name);
    return s;
}

static void part(const char *name, float x, float y, float w, float h, float u, float v, float uw, float vh) {
    const Sprite *s = sprite(name);
    blit(x, y, w, h, GUI | s->layer, s->x + u, s->y + v, uw, vh, WHITE);
}

static void tiles(const Sprite *s, float x, float y, float w, float h, int u, int v, int uw, int vh, bool stretch) {
    if (stretch && uw > 0 && vh > 0) blit(x, y, w, h, GUI | s->layer, s->x + u, s->y + v, uw, vh, WHITE);
    else if (uw > 0 && vh > 0)
        for (float j = 0; j < h; j += vh)
            for (float i = 0; i < w; i += uw) {
                float a = MIN(w - i, uw), b = MIN(h - j, vh);
                blit(x + i, y + j, a, b, GUI | s->layer, s->x + u, s->y + v, a, b, WHITE);
            }
}

static void draw(const char *name, float x, float y, float w, float h) {
    const Sprite *s = sprite(name);
    if (s->kind != 2 || (w == s->w && h == s->h)) {
        tiles(s, x, y, w, h, 0, 0, s->w, s->h, s->kind != 1);
        return;
    }
    float l = MIN(s->b[0], w / 2), t = MIN(s->b[1], h / 2), r = MIN(s->b[2], w / 2), b = MIN(s->b[3], h / 2);
    float px[4] = {0, l, w - r, w}, py[4] = {0, t, h - b, h}, pu[4] = {0, l, s->w - r, s->w}, pv[4] = {0, t, s->h - b, s->h};
    for (int j = 0; j < 3; j++)
        for (int i = 0; i < 3; i++) tiles(s, x + px[i], y + py[j], px[i + 1] - px[i], py[j + 1] - py[j], pu[i], pv[j], pu[i + 1] - pu[i], pv[j + 1] - pv[j], s->inner);
}

static void wallpaper(const char *name, float x, float y, float w, float h, float u, float v) {
    const Sprite *s = sprite(name);
    Clip old = clip(x, y, w, h);
    for (float j = -fmodf(v, 32); j < h; j += 32)
        for (float i = -fmodf(u, 32); i < w; i += 32) blit(x + i, y + j, 32, 32, GUI | s->layer, s->x, s->y, s->w, s->h, WHITE);
    ui.clip = old;
}

static const Glyph *glyph(int c) { return gui.g + gui.at[c < 65536 && gui.at[c] ? c : '?']; }

static int text_width(const char *s) {
    int w = 0;
    while (*s) {
        int c = utf(&s);
        if (c > 2) w += glyph(c)->adv;
    }
    return w;
}

static void text(float x, float y, u32 argb, int style, const char *s) {
    for (int pass = !(style & SHADOW); pass < 2; pass++) {
        u32 base = pass ? argb : (argb & 0xff000000) | (argb >> 2 & 0x3f3f3f), col = base;
        float at = x + !pass, top = y + !pass + 7;
        for (const char *p = s; *p;) {
            int c = utf(&p);
            if (c < 3) {
                col = c == 1 ? base | 0xffffff : base;
                continue;
            }
            const Glyph *g = glyph(c);
            for (int b = 0; b <= !!(style & BOLD) && g->w; b++) blit(at + b, top - g->up, g->w, g->h, GUI | g->layer, g->x, g->y, g->w, g->h, col);
            int adv = g->adv + !!(style & BOLD);
            if (style & UNDER) fill(at - 1, y + 8 + !pass, adv + 1, 1, col);
            at += adv;
        }
    }
}

static void center(float x, float y, u32 argb, const char *s) { text(x - text_width(s) / 2, y, argb, SHADOW, s); }

static void label(float x, float y, float w, float h, u32 argb, const char *s) {
    int tw = text_width(s), ty = y + (h - 9) / 2 + 1;
    if (tw <= w) {
        text(x + (int)w / 2 - tw / 2, ty, argb, SHADOW, s);
        return;
    }
    double d = tw - w, period = MAX(d * .5, 3);
    Clip old = clip(x, y, w, h);
    text(x - (int)((sin(M_PI_2 * cos(2 * M_PI * ui.t / period)) / 2 + .5) * d), ty, argb, SHADOW, s);
    ui.clip = old;
}

static bool over(float x, float y, float w, float h) {
    const float *c = ui.clip.c;
    return !grabbed && ui.mx >= x && ui.my >= y && ui.mx < x + w && ui.my < y + h && mx >= c[0] && my >= c[1] && mx < c[2] && my < c[3];
}

static bool press(float x, float y, float w, float h, bool on) {
    if (!on || !mhit[0] || !over(x, y, w, h)) return false;
    mhit[0] = false;
    sound_ui();
    return true;
}

static void tooltip(const char *s, bool boxed) { snprintf(ui.tip, sizeof ui.tip, "%s", s), ui.boxed = boxed; }

static bool button(int x, int y, int w, const char *s, bool on) {
    bool hot = over(x, y, w, 20);
    draw(!on ? "widget/button_disabled" : hot ? "widget/button_highlighted" : "widget/button", x, y, w, 20);
    label(x + 2, y, w - 4, 20, on ? WHITE : GREY, s);
    return press(x, y, w, 20, on);
}

static bool icon_button(int x, int y, const char *name, int n, const char *tip, bool on) {
    bool hot = over(x, y, 20, 20);
    draw(!on ? "widget/button_disabled" : hot ? "widget/button_highlighted" : "widget/button", x, y, 20, 20);
    draw(name, x + (20 - n) / 2, y + (20 - n) / 2, n, n);
    if (hot) tooltip(tip, true);
    return press(x, y, 20, 20, on);
}

static bool slider(int x, int y, int w, const char *s, const void *id, double *v) {
    bool hot = over(x, y, w, 20);
    if (hot && mhit[0]) mhit[0] = false, ui.drag = id;
    double was = *v;
    if (ui.drag == id) {
        *v = CLAMP((ui.mx - x - 4) / (w - 8), 0., 1.);
        if (!mdown[0]) ui.drag = nullptr, sound_ui();
    }
    draw("widget/slider", x, y, w, 20);
    draw(hot || ui.drag == id ? "widget/slider_handle_highlighted" : "widget/slider_handle", x + (int)(*v * (w - 8)), y, 8, 20);
    label(x + 2, y, w - 4, 20, WHITE, s);
    return *v != was;
}

static void edit_put(Field *e, const char *s) {
    size_t n = strlen(e->s), l = strlen(s);
    if (n + l >= sizeof e->s) return;
    memmove(e->s + e->cur + l, e->s + e->cur, n - e->cur + 1);
    memcpy(e->s + e->cur, s, l);
    e->cur += l;
}

static void edit_set(Field *e, const char *s) {
    *e = (Field){};
    snprintf(e->s, sizeof e->s, "%s", s);
    e->cur = strlen(e->s);
}

static bool edit_keys(Field *e) {
    char was[sizeof e->s];
    memcpy(was, e->s, sizeof was);
    int back = e->cur - 1, fore = e->cur + 1;
    while (back > 0 && (e->s[back] & 0xc0) == 0x80) back--;
    while (e->s[e->cur] && (e->s[fore] & 0xc0) == 0x80) fore++;
    if (hit[GLFW_KEY_BACKSPACE] && e->cur) memmove(e->s + back, e->s + e->cur, strlen(e->s + e->cur) + 1), e->cur = back;
    else if (hit[GLFW_KEY_DELETE] && e->s[e->cur]) memmove(e->s + e->cur, e->s + fore, strlen(e->s + fore) + 1);
    else if (hit[GLFW_KEY_LEFT] && e->cur) e->cur = back;
    else if (hit[GLFW_KEY_RIGHT] && e->s[e->cur]) e->cur = fore;
    if (hit[GLFW_KEY_HOME]) e->cur = 0;
    if (hit[GLFW_KEY_END]) e->cur = strlen(e->s);
    if (hit[GLFW_KEY_V] && (down[GLFW_KEY_LEFT_CONTROL] || down[GLFW_KEY_RIGHT_CONTROL])) {
        const char *p = glfwGetClipboardString(win);
        char line[sizeof e->s];
        snprintf(line, sizeof line, "%.*s", p ? (int)strcspn(p, "\r\n") : 0, p ? p : "");
        edit_put(e, line);
    }
    edit_put(e, typed);
    *typed = 0;
    return strcmp(was, e->s);
}

static bool edit_text(Field *e, int x, int y, int w, const char *hint) {
    bool on = ui.focus == e, changed = on && edit_keys(e);
    char cut[sizeof e->s];
    if (e->off > e->cur) e->off = e->cur;
    for (;; e->off++) {
        snprintf(cut, sizeof cut, "%.*s", e->cur - e->off, e->s + e->off);
        if (text_width(cut) <= w - 6 || (e->s[e->off] & 0xc0) == 0x80) break;
    }
    int at = x + text_width(cut), n = strlen(e->s);
    Clip old = clip(x - 1, y - 2, w + 1, 13);
    if (n) text(x, y, 0xffe0e0e0, SHADOW, e->s + e->off);
    else if (!on && hint) text(x, y, 0xff555555, SHADOW, hint);
    if (on && fmod(ui.t, .6) < .3) {
        if (e->cur == n) text(at, y, 0xffd0d0d0, SHADOW, "_");
        else fill(at - 1, y - 1, 1, 11, 0xffd0d0d0);
    }
    ui.clip = old;
    return changed;
}

static bool textbox(Field *e, int x, int y, int w, const char *hint) {
    if (mhit[0]) {
        if (over(x, y, w, 20)) ui.focus = e, mhit[0] = false;
        else if (ui.focus == e) ui.focus = nullptr;
    }
    draw(ui.focus == e ? "widget/text_field_highlighted" : "widget/text_field", x, y, w, 20);
    return edit_text(e, x + 4, y + 6, w - 8, hint);
}

static void scrolled(Scroll *s, int bar, int y, int h, int content, double rate) {
    double max = MAX(content - h, 0);
    int n = content > h ? CLAMP(h * h / content, 32, h - 8) : h;
    if (ui.my >= y && ui.my < y + h) s->at -= wheel * rate, wheel = 0;
    if (max && mhit[0] && over(bar, y, 6, h)) s->drag = true, mhit[0] = false;
    if (!mdown[0]) s->drag = false;
    if (s->drag) s->at = (ui.my - y - n / 2.) / MAX(h - n, 1) * max;
    s->at = CLAMP(s->at, 0, max);
    if (max) draw("widget/scroller_background", bar, y, 6, h), draw("widget/scroller", bar, y + (int)(s->at * (h - n) / max), 6, n);
}

static void draw_tooltip(void) {
    if (!*ui.tip) return;
    char *line[8], *save;
    int n = 0, w = 0;
    for (char *l = strtok_r(ui.tip, "\n", &save); l && n < LEN(line); l = strtok_r(nullptr, "\n", &save)) line[n++] = l, w = MAX(w, text_width(*l == '#' ? l + 7 : l));
    int h = n == 1 ? 8 : 10 + (n - 1) * 10, x = ui.mx + 12, y = ui.my - 12;
    if (x + w > ui.gw) x = MAX(x - 24 - w, 4);
    if (y + h + 3 > ui.gh) y = ui.gh - h - 3;
    draw("tooltip/background", x - 12, y - 12, w + 24, h + 24), draw("tooltip/frame", x - 12, y - 12, w + 24, h + 24);
    for (int i = 0; i < n; i++, y += i == 1 ? 12 : 10) {
        u32 c = WHITE;
        if (*line[i] == '#' && sscanf(line[i] + 1, "%6x", &c) == 1) c |= 0xff000000;
        text(x, y, c, SHADOW, *line[i] == '#' ? line[i] + 7 : line[i]);
    }
    *ui.tip = 0;
}

static void backdrop(Frame *f, bool blur) {
    if (!world.open) {
        f->pano = true, f->spin = -ui.spin;
        draw("title/background/panorama_overlay", 0, 0, ui.gw, ui.gh);
    }
    if (!blur) return;
    f->back = ui.n, f->blur = opt[O_BLUR];
    wallpaper(world.open ? "inworld_menu_background" : "menu_background", 0, 0, ui.gw, ui.gh, 0, 0);
}

static void separators(int top, int bottom) {
    const char *a = world.open ? "inworld_header_separator" : "header_separator", *b = world.open ? "inworld_footer_separator" : "footer_separator";
    for (int x = 0; x < ui.gw; x += 32) part(a, x, top - 2, 32, 2, 0, 0, 32, 2), part(b, x, bottom, 32, 2, 0, 0, 32, 2);
}

static J *day;

static void track(const char *name, double t, float o[4]) {
    J *tr = jget(jget(day, "tracks"), name), *k = tr ? jget(tr, "keyframes") : nullptr, *a = nullptr, *b = nullptr, *first = k ? k->kid : nullptr, *last = nullptr;
    if (!first) die("missing timeline %s", name);
    for (k = first; k; last = k, k = k->next)
        if (jnum(k, "ticks", 0) <= t) a = k, b = k->next;
    double t0, t1;
    if (!a) a = last, b = first, t0 = jnum(a, "ticks", 0) - 24000, t1 = jnum(b, "ticks", 0);
    else t0 = jnum(a, "ticks", 0), t1 = b ? jnum(b, "ticks", 0) : jnum(b = first, "ticks", 0) + 24000;
    float f = t1 > t0 ? (t - t0) / (t1 - t0) : 0;
    J *va = jget(a, "value"), *vb = jget(b, "value");
    if (va->t == 'n') {
        o[0] = va->n + (vb->n - va->n) * f;
        return;
    }
    u32 ca = strtoul(va->s + 1, nullptr, 16), cb = strtoul(vb->s + 1, nullptr, 16);
    for (int i = 0; i < 4; i++) {
        int s = i == 3 ? 24 : 16 - 8 * i;
        float p = (ca >> s & 255) / 255.f, q = (cb >> s & 255) / 255.f;
        o[i] = p + (q - p) * f;
    }
}

static double sun_angle(double t) {
    double x = fmod(t + 18000, 24000) / 24000, lo = 0, hi = 1, s = .5;
    for (int i = 0; i < 40; i++, s = (lo + hi) / 2) {
        double v = 3 * s * (1 - s) * (1 - s) * .362 + 3 * s * s * (1 - s) * .638 + s * s * s;
        if (v < x) lo = s;
        else hi = s;
    }
    return 2 * M_PI * (3 * s * (1 - s) * (1 - s) * .241 + 3 * s * s * (1 - s) * .759 + s * s * s);
}

static struct {
    Draw solid[GRID * GRID], trans[GRID * GRID];
    Upload up[256];
    Patch patch[LEN(anims)];
    u8 px[LEN(anims)][TEX * TEX * 4];
    float sky[3], fog[3];
    bool warm;
} view;

static int near_first(const void *a, const void *b) {
    const float *p = ((const Draw *)a)->off, *q = ((const Draw *)b)->off;
    float d = (p[0] + 8) * (p[0] + 8) + (p[2] + 8) * (p[2] + 8) - (q[0] + 8) * (q[0] + 8) - (q[2] + 8) * (q[2] + 8);
    return (d > 0) - (d < 0);
}

static int far_first(const void *a, const void *b) { return near_first(b, a); }

static int animate(i64 tick) {
    int n = 0;
    for (int i = 0; i < nanim; i++) {
        Anim *a = anims + i;
        int t = tick % ((i64)a->n * a->time), k = t / a->time, f = t % a->time, key = a->lerp ? t : k;
        if (key == a->last) continue;
        a->last = key;
        const u8 *p = a->px + a->seq[k] * TEX * TEX * 4ul, *q = a->px + a->seq[(k + 1) % a->n] * TEX * TEX * 4ul;
        for (int j = 0; a->lerp && j < TEX * TEX * 4; j++) view.px[i][j] = (p[j] * (a->time - f) + q[j] * f) / a->time;
        view.patch[n++] = (Patch){a->layer, a->lerp ? view.px[i] : p};
    }
    return n;
}

static void camera(Frame *f, const double *eye, float yaw, float pitch, float fov, double time) {
    float y = yaw * (float)M_PI / 180, p = pitch * (float)M_PI / 180, t = tanf(fov * (float)M_PI / 360), as = (float)f->w / f->h;
    float fw[3] = {-sinf(y) * cosf(p), -sinf(p), cosf(y) * cosf(p)}, r[3] = {-cosf(y), 0, -sinf(y)};
    float u[3] = {r[1] * fw[2] - r[2] * fw[1], r[2] * fw[0] - r[0] * fw[2], r[0] * fw[1] - r[1] * fw[0]};
    Uni *q = &f->u;
    memset(q->vp, 0, sizeof q->vp);
    for (int i = 0; i < 3; i++) {
        q->vp[i * 4] = r[i] / t / as, q->vp[i * 4 + 1] = u[i] / t, q->vp[i * 4 + 3] = fw[i];
        q->right[i] = r[i] * t * as, q->up[i] = u[i] * t, q->fwd[i] = fw[i];
    }
    q->vp[14] = .05f;
    double tod = fmod(time, 24000), sun = sun_angle(tod);
    float sky[4], fog[4], lc[4], lf[4], dawn[4], cl[4], rd = world.rd * 16;
    track("minecraft:visual/sky_color", tod, sky), track("minecraft:visual/fog_color", tod, fog), track("minecraft:visual/sky_light_color", tod, lc);
    track("minecraft:visual/sky_light_factor", tod, lf), track("minecraft:visual/sunrise_sunset_color", tod, dawn), track("minecraft:visual/cloud_color", tod, cl);
    int bx = floor(eye[0]), bz = floor(eye[2]), in = get_block(bx, floor(eye[1]), bz);
    const Chunk *c = chunk_at(bx >> 4, bz >> 4);
    const Biome *b = W.biome + (c ? c->biome[(bz & 15) << 4 | (bx & 15)] : 0);
    float mixf = 1 - powf(MIN(world.rd, 32) / 32.f * .75f + .25f, .25f);
    for (int i = 0; i < 3; i++) {
        float s = b->name[0] ? (b->sky >> (16 - 8 * i) & 255) / 255.f : .5f, g = b->name[0] ? (b->fog >> (16 - 8 * i) & 255) / 255.f : .5f, k = view.warm ? .02f : 1;
        view.sky[i] += (s - view.sky[i]) * k, view.fog[i] += (g - view.fog[i]) * k;
        q->sky[i] = view.sky[i] * sky[i], q->fog[i] = view.fog[i] * fog[i];
        float side = MAX(fw[0] * (sin(sun) > 0 ? -1 : 1), 0) * dawn[3];
        if (world.rd >= 4) q->fog[i] += (dawn[i] - q->fog[i]) * side;
        q->fog[i] += (q->sky[i] - q->fog[i]) * mixf;
        q->light[i] = lc[i], q->dawn[i] = dawn[i], q->tint[i] = (0xffd88c >> (16 - 8 * i) & 255) / 255.f;
    }
    view.warm = c != nullptr;
    q->sky[3] = MIN(rd, 512), q->fog[3] = rd, q->range[0] = 0, q->range[1] = 1024, q->range[3] = dawn[3];
    q->light[3] = lf[0], q->tint[3] = 1.4f, q->dawn[3] = sin(sun) > 0 ? -1 : 1;
    if (in >= 0 && (state_get(in), model.fluid[in])) {
        bool lava = model.fluid[in] == 2;
        for (int i = 0; i < 3; i++) q->sky[i] = q->fog[i] = lava ? (float[]){.6f, .1f, 0}[i] : (float[]){5 / 255.f, 5 / 255.f, 51 / 255.f}[i];
        q->range[0] = lava ? .25f : -8, q->range[1] = lava ? 1 : 96, q->range[3] = 0;
    }
    q->sun[0] = sin(sun), q->sun[1] = cos(sun), q->sun[2] = SUN, q->sun[3] = SUN + 1 + (int)(time / 24000) % 8;
    q->cloud[0] = CLOUD, q->cloud[1] = 192.33 - eye[1], q->cloud[2] = fmod(fmod(eye[0] + time * .03, 3072) + 3072, 3072), q->cloud[3] = fmod(fmod(eye[2] + 3.96, 3072) + 3072, 3072);
    q->scr[2] = opt[O_GAMMA] / 100.f, q->scr[3] = cl[0];
    for (int i = 0; i < GRID * GRID; i++) {
        const Slot *s = world.s + i;
        if (!s->live || !(s->nsolid + s->ntrans)) continue;
        Draw d = {s->block, s->first, s->nsolid, {s->cx * 16. - eye[0], MINY - eye[1], s->cz * 16. - eye[2]}};
        int out[5] = {};
        for (int k = 0; k < 8; k++) {
            float v[3] = {d.off[0] + (k & 1) * 16, d.off[1] + (k >> 1 & 1) * s->top, d.off[2] + (k >> 2) * 16}, cp[4] = {};
            for (int m = 0; m < 3; m++) cp[0] += q->vp[m * 4] * v[m], cp[1] += q->vp[m * 4 + 1] * v[m], cp[3] += q->vp[m * 4 + 3] * v[m];
            out[0] += cp[0] > cp[3], out[1] += cp[0] < -cp[3], out[2] += cp[1] > cp[3], out[3] += cp[1] < -cp[3], out[4] += cp[3] <= 0;
        }
        if (out[0] == 8 || out[1] == 8 || out[2] == 8 || out[3] == 8 || out[4] == 8) continue;
        if (d.n) view.solid[f->nsolid++] = d;
        d.first += d.n, d.n = s->ntrans;
        if (d.n) view.trans[f->ntrans++] = d;
    }
    qsort(view.solid, f->nsolid, sizeof(Draw), near_first), qsort(view.trans, f->ntrans, sizeof(Draw), far_first);
    f->solid = view.solid, f->trans = view.trans, f->world = true;
}

static void present(Frame *f, i64 tick) {
    f->npatch = animate(tick), f->patch = view.patch;
    f->nup = world_uploads(view.up), f->up = view.up;
    f->ui = ui.v, f->nui = ui.n, f->back = f->back < 0 ? ui.n : f->back;
    f->cell = icons.up, f->ncell = icons.nup;
    f->u.scr[0] = f->w, f->u.scr[1] = f->h;
    f->vsync = opt[O_VSYNC];
    gpu->draw(f);
    world_uploaded();
}

static struct { int x, z, dx, dz, sx, sz, i, at[3]; bool found; } hunt;

static i64 spawn_fitness(int x, int z) {
    i64 best = INT64_MAX;
    for (const J *t = W.spawn->kid; t; t = t->next) {
        i64 sum = 0;
        for (const J *k = t->kid; k; k = k->next) {
            int c = 0;
            while (c < 5 && strcmp(strrchr(k->k, '/') + 1, CLIMATE[c])) c++;
            i64 v = df_point(W.climate[c], x & ~3, 0, z & ~3) * 10000.f, lo = (float)k->kid->n * 10000.f, hi = (float)k->kid->next->n * 10000.f, d = MAX(MAX(v - hi, lo - v), 0);
            sum += d * d;
        }
        best = MIN(best, sum);
    }
    return best * 2048 * 2048 + (i64)x * x + (i64)z * z;
}

static void spawn_find(void) {
    int x = 0, z = 0;
    thread_ready();
    i64 best = spawn_fitness(0, 0);
    for (int pass = 0; pass < 2; pass++) {
        float step = pass ? 32 : 512, turn = 0;
        int ox = x, oz = z;
        for (float r = step; r <= (pass ? 512 : 2048);) {
            int px = ox + (int)(sin(turn) * r), pz = oz + (int)(cos(turn) * r);
            i64 f = spawn_fitness(px, pz);
            if (f < best) best = f, x = px, z = pz;
            if ((turn += step / r) > 2 * M_PI) turn = 0, r += step;
        }
    }
    hunt = (typeof(hunt)){.x = x >> 4, .z = z >> 4, .sz = -1};
    me.pos[0] = hunt.x * 16 + 8.5, me.pos[2] = hunt.z * 16 + 8.5;
    thread_free();
}

static bool spawn_column(int x, int z, int *o) {
    const Chunk *c = chunk_at(x >> 4, z >> 4);
    int y = c->height[(z & 15) << 4 | (x & 15)] + MINY, st = get_block(x, y, z);
    if (blk[state_blk[st]].flags & F_NOCOL && !model.fluid[st]) return false;
    for (; y >= MINY; y--) {
        const State *m = state_get(st = get_block(x, y, z));
        if (model.fluid[st]) return false;
        if (blk[state_blk[st]].flags & (F_AIR | F_NOCOL)) continue;
        bool full = !m->nbox;
        for (int i = 0; i < m->nbox; i++) full |= !m->box[i][0] && !m->box[i][2] && m->box[i][3] == 1 && m->box[i][4] == 1 && m->box[i][5] == 1;
        if (full) return o[0] = x, o[1] = y + 1, o[2] = z, true;
    }
    return false;
}

static void spawn(void) {
    if (!isnan(me.pos[1])) return;
    for (; !hunt.found && hunt.i < 121; hunt.i++) {
        int cx = hunt.x + hunt.dx, cz = hunt.z + hunt.dz;
        if (abs(hunt.dx) <= 5 && abs(hunt.dz) <= 5) {
            me.pos[0] = me.old[0] = cx * 16 + 8.5, me.pos[2] = me.old[2] = cz * 16 + 8.5;
            if (!chunk_at(cx, cz)) return;
            for (int i = 0; !hunt.found && i < 256; i++) hunt.found = spawn_column(cx * 16 + (i >> 4), cz * 16 + (i & 15), hunt.at);
        }
        if (hunt.dx == hunt.dz || (hunt.dx < 0 && hunt.dx == -hunt.dz) || (hunt.dx > 0 && hunt.dx == 1 - hunt.dz)) {
            int s = hunt.sx;
            hunt.sx = -hunt.sz, hunt.sz = s;
        }
        hunt.dx += hunt.sx, hunt.dz += hunt.sz;
    }
    if (!hunt.found) {
        const Chunk *c = chunk_at(hunt.x, hunt.z);
        me.pos[0] = me.old[0] = hunt.x * 16 + 8.5, me.pos[2] = me.old[2] = hunt.z * 16 + 8.5;
        if (c) me.pos[1] = me.old[1] = c->height[8 << 4 | 8] + MINY + 1;
        return;
    }
    int to[3] = {hunt.at[0], hunt.at[1], hunt.at[2]}, from = rand() % 441;
    me.pos[0] = me.old[0] = to[0] + .5, me.pos[2] = me.old[2] = to[2] + .5;
    for (int i = 0; i < 9; i++) if (!chunk_at((to[0] >> 4) + i / 3 - 1, (to[2] >> 4) + i % 3 - 1)) return;
    for (int i = 0; i < 441; i++) {
        int q = (from + 17 * i) % 441, p[3];
        if (!spawn_column(hunt.at[0] + q % 21 - 10, hunt.at[2] + q / 21 - 10, p)) continue;
        bool open = true;
        for (int k = 0; k < 2; k++) {
            int st = get_block(p[0], p[1] + k, p[2]);
            open &= !model.fluid[st] && (blk[state_blk[st]].flags & (F_AIR | F_NOCOL) || !strcmp(blk[state_blk[st]].name, "snow"));
        }
        if (!open) continue;
        memcpy(to, p, sizeof to);
        break;
    }
    for (int i = 0; i < 3; i++) me.pos[i] = me.old[i] = to[i] + (i == 1 ? 0 : .5);
}

static void player_file(bool save) {
    char *p = fmt("%s/player", world.dir), *s = nullptr;
    if (save) {
        size_t n;
        FILE *f = open_memstream(&s, &n);
        fprintf(f, "%.17g %.17g %.17g %.9g %.9g %d %lld %d", me.pos[0], me.pos[1], me.pos[2], me.yaw, me.pitch, me.fly, (long long)me.time, me.sel);
        for (int i = 0; i < LEN(me.inv); i++) if (me.inv[i].n) fprintf(f, " %d:%s:%d", i, item[me.inv[i].id].name, me.inv[i].n);
        fclose(f);
        write_file(p, s, n);
    } else {
        int fly = 0, at = 0, slot = 0;
        long long t = 1000;
        memset(&me, 0, sizeof me);
        me.pos[0] = me.pos[2] = 8.5, me.pos[1] = NAN;
        s = slurp(p, nullptr);
        if (s && sscanf(s, "%lf %lf %lf %f %f %d %lld %d%n", me.pos, me.pos + 1, me.pos + 2, &me.yaw, &me.pitch, &fly, &t, &me.sel, &at) == 8)
            for (char *w = strtok(s + at, " \n"); w; w = strtok(nullptr, " \n")) {
                int i = slot++, n = 1, id = -1;
                char name[64];
                if (sscanf(w, "%d:%63[^:]:%d", &i, name, &n) == 3) id = item_find(name);
                else if (i < 9 && (unsigned)atoi(w) < (unsigned)nblk) id = block_item(atoi(w));
                if ((unsigned)i < LEN(me.inv) && id >= 0) me.inv[i] = (Stack){id, CLAMP(n, 1, item[id].stack)};
            }
        if (isnan(me.pos[1])) spawn_find();
        me.sel = CLAMP(me.sel, 0, 8), me.fly = fly, me.time = MAX(t, 0), me.fov = 1, me.eye = 1.62f;
        memcpy(me.old, me.pos, sizeof me.pos);
    }
    free(s), free(p);
}

static void eye_at(double part, double *o) {
    for (int i = 0; i < 3; i++) o[i] = me.old[i] + (me.pos[i] - me.old[i]) * part + (i == 1 ? me.eye : 0);
}

static void look_dir(double *d) {
    double y = me.yaw * M_PI / 180, p = me.pitch * M_PI / 180;
    d[0] = -sin(y) * cos(p) + 1e-9, d[1] = -sin(p) + 1e-9, d[2] = cos(y) * cos(p) + 1e-9;
}

static void outline(const Frame *f, const Hit *h, const double *eye) {
    const State *m = state_get(h->st);
    static const float cube[1][6] = {{0, 0, 0, 1, 1, 1}};
    const float(*q)[6] = m->nbox ? m->box : cube;
    for (int b = 0; b < MAX(m->nbox, 1); b++)
        for (int e = 0; e < 12; e++) {
            int ax = e >> 2, u = (ax + 1) % 3, w = (ax + 2) % 3;
            float s[2][2];
            double on[2] = {h->p[u] + q[b][u + (e & 1) * 3] - eye[u], h->p[w] + q[b][w + (e >> 1 & 1) * 3] - eye[w]};
            if ((e & 1 ? on[0] > 0 : on[0] < 0) && (e >> 1 & 1 ? on[1] > 0 : on[1] < 0)) continue;
            bool ok = true;
            for (int k = 0; k < 2; k++) {
                float p[3], c[4] = {};
                p[ax] = h->p[ax] + q[b][ax + k * 3] - eye[ax], p[u] = on[0], p[w] = on[1];
                for (int r = 0; r < 4; r++) for (int i = 0; i < 3; i++) c[r] += f->u.vp[i * 4 + r] * p[i];
                ok &= c[3] > .01f;
                s[k][0] = (c[0] / c[3] * .5f + .5f) * f->w, s[k][1] = (.5f - c[1] / c[3] * .5f) * f->h;
            }
            float dx = s[1][0] - s[0][0], dy = s[1][1] - s[0][1], l = hypotf(dx, dy), t = MAX(f->h / 1080.f * 1.25f, 1);
            if (!ok || l < .5f) continue;
            dx *= t / l, dy *= t / l;
            ui_quad((float[4][2]){{s[0][0] - dy, s[0][1] + dx}, {s[1][0] - dy, s[1][1] + dx}, {s[1][0] + dy, s[1][1] - dx}, {s[0][0] + dy, s[0][1] - dx}}, (float[4][2]){}, 1, 0x66000000);
        }
}

static i64 parse_seed(const char *s) {
    i64 v;
    char *e;
    if (!*s) return RAND_bytes((u8 *)&v, 8) == 1 ? v : time(nullptr);
    errno = 0, v = strtoll(s, &e, 10);
    if (!*e && !errno) return v;
    u32 h = 0;
    while (*s) h = h * 31 + (u8)*s++;
    return (int)h;
}

enum { NONE, GAME, TITLE, PAUSE, OPTIONS, VIDEO, SOUNDS, CONTROLS, MOUSE, WORLDS, CREATE, DELETE_WORLD, EDIT_WORLD, LOADING, INVENTORY };

typedef struct { char dir[80], name[64]; i64 seed; time_t last; } Save;

static struct { int s[8], n; } stack;
static Save *saves;
static int nsaves, picked;
static bool leave_world, enter_world;
static Field name_box, seed_box, find_box;
static Scroll scroll;

static int screen(void) { return stack.n ? stack.s[stack.n - 1] : GAME; }

static void show(int s) {
    if (stack.n == LEN(stack.s)) die("too many screens");
    stack.s[stack.n++] = s, scroll = (Scroll){}, ui.focus = nullptr, *typed = 0;
}

static void back(void) {
    if (stack.n) stack.n--;
    scroll = (Scroll){}, ui.focus = nullptr;
}

static void saves_load(void);
static void create_reset(void);

static const char *option_value(int o) {
    u32 v = opt[o];
    switch (o) {
        case O_API: return tr(strf("options.graphicsApi.%s", API[v]));
        case O_RD: return trs("options.chunks", strf("%u", v), "");
        case O_FOV: return v == 70 ? tr("options.fov.min") : v == 110 ? tr("options.fov.max") : strf("%u", v);
        case O_SCALE: return v ? strf("%u", v) : tr("options.guiScale.auto");
        case O_SENS: return !v ? tr("options.sensitivity.min") : v == 200 ? tr("options.sensitivity.max") : strf("%u%%", v);
        case O_GAMMA: return !v ? tr("options.gamma.min") : v == 50 ? tr("options.gamma.default") : v == 100 ? tr("options.gamma.max") : strf("%u", v);
        case O_FPS: return v == 260 ? tr("options.framerateLimit.max") : trs("options.framerate", strf("%u", v), "");
        case O_BLUR: return strf("%u", v);
        case O_FREQ: return tr(v == 2 ? "options.music_frequency.constant" : v ? "options.music_frequency.frequent" : "options.music_frequency.default");
    }
    if (o >= O_VOL) return v ? strf("%u%%", v) : tr("options.off");
    return tr(v ? "options.on" : "options.off");
}

static bool option(int o, int x, int y, int w) {
    const char *s = trs("options.generic_value", tr(OPT[o].label), option_value(o));
    u32 lo = OPT[o].lo, hi = OPT[o].hi, was = opt[o];
    if (o == O_SCALE) hi = MAX(MIN(ui.w / 320, ui.h / 240), 1);
    if (OPT[o].step) {
        double v = (double)(opt[o] - lo) / (hi - lo);
        if (slider(x, y, w, s, opt + o, &v)) opt[o] = lo + (u32)(v * (hi - lo) / OPT[o].step + .5) * OPT[o].step;
    } else if (button(x, y, w, s, true)) {
        bool rev = down[GLFW_KEY_LEFT_SHIFT] || down[GLFW_KEY_RIGHT_SHIFT];
        opt[o] = rev ? opt[o] <= lo ? hi : opt[o] - 1 : opt[o] >= hi ? lo : opt[o] + 1;
    }
    return opt[o] != was;
}

typedef struct { const char *key; short o; const char *val; bool wide; } Row;

static const Row VIDEO_ROWS[] = {
    {"options.video.display.header", -2}, {"options.fullscreen.resolution", -1, "options.fullscreen.current", true}, {"", O_FPS}, {"", O_VSYNC}, {"options.inactivityFpsLimit", -1, "options.off"}, {"", O_SCALE}, {"", O_FULL},
    {"options.exclusiveFullscreen", -1, "options.off"}, {"", O_GAMMA}, {"", O_API}, {"options.video.quality.header", -2}, {"options.graphics.preset", -1, "options.graphics.custom", true}, {"options.biomeBlendRadius", -1, "options.biomeBlendRadius.5"},
    {"", O_RD}, {"options.prioritizeChunkUpdates", -1, "options.prioritizeChunkUpdates.none"}, {"options.simulationDistance", -1, "-"}, {"options.ao", -1, "options.on"}, {"options.renderClouds", -1, "options.clouds.fast"}, {"options.particles", -1, "options.off"},
    {"options.mipmapLevels", -1, "4"}, {"options.entityShadows", -1, "options.off"}, {"options.entityDistanceScaling", -1, "-"}, {"", O_BLUR}, {"options.renderCloudsDistance", -1, "-"}, {"options.cutoutLeaves", -1, "options.on"},
    {"options.weatherRadius", -1, "-"}, {"options.textureFiltering", -1, "options.textureFiltering.none"}, {"options.maxAnisotropy", -1, "options.off"}, {"options.improvedFog", -1, "options.off"}, {"options.improvedTransparency", -1, "options.off"},
    {"options.video.preferences.header", -2}, {"options.autosaveIndicator", -1, "options.off"}, {"options.vignette", -1, "options.off"}, {"options.attackIndicator", -1, "options.off"}, {"options.chunkFade", -1, "options.off"}};
static const Row SOUND_ROWS[] = {{"", O_VOL, nullptr, true}, {"", O_VOL + 1}, {"", O_VOL + 2}, {"", O_VOL + 3}, {"", O_VOL + 4}, {"", O_VOL + 5}, {"", O_VOL + 6}, {"", O_VOL + 7}, {"", O_VOL + 8}, {"", O_VOL + 9}, {"", O_VOL + 10},
                                 {"options.audioDevice", -1, "options.audioDevice.default", true}, {"options.showSubtitles", -1, "options.off"}, {"options.directionalAudio", -1, "options.off"}, {"", O_FREQ}, {"options.musicToast", -1, "options.musicToast.never"}};
static const Row CONTROL_ROWS[] = {{"options.mouse_settings", MOUSE + 1000}, {"controls.keybinds", -3}, {"key.sneak", -1, "options.key.hold"}, {"key.sprint", -1, "options.key.hold"}, {"key.attack", -1, "options.key.hold"}, {"key.use", -1, "options.key.hold"},
                                   {"options.autoJump", -1, "options.off"}, {"options.sprintWindow", -1, "7"}, {"options.operatorItemsTab", -1, "options.off"}};
static const Row MOUSE_ROWS[] = {{"", O_SENS}, {"options.mouseWheelSensitivity", -1, "1.00"}, {"options.discrete_mouse_scroll", -1, "options.off"}, {"", O_INVX}, {"", O_INVY}, {"options.allowCursorChanges", -1, "options.off"}};

static bool footer_done(void) { return button(ui.gw / 2 - 100, ui.gh - 27, 200, tr("gui.done"), true) || hit[GLFW_KEY_ESCAPE]; }

static bool rows_screen(Frame *f, const char *title, const Row *r, int n) {
    int top = 33, h = ui.gh - 66, mid = ui.gw / 2, all = 4, side = 0;
    backdrop(f, true);
    center(mid, 12, WHITE, tr(title));
    for (int i = 0; i < n; i++) {
        bool one = r[i].wide || r[i].o == -2;
        if (one) side = 0;
        if (!side) all += r[i].o == -2 ? i ? 36 : 18 : 25;
        side = one ? 0 : !side;
    }
    scrolled(&scroll, mid + 163, top, h, all, 12.5);
    wallpaper(world.open ? "inworld_menu_list_background" : "menu_list_background", 0, top, ui.gw, h, ui.gw, ui.gh - 33 + (int)scroll.at);
    Clip old = clip(0, top, ui.gw, h);
    int y = top + 4 - (int)scroll.at, go = 0;
    side = 0;
    for (int i = 0; i < n; i++, r++) {
        if ((r->wide || r->o == -2) && side) y += 25, side = 0;
        if (r->o == -2) {
            int pad = i ? 18 : 0, w = text_width(tr(r->key));
            for (const char *s = tr(r->key); *s; s++) w++;
            text(mid - w / 2, y + pad, WHITE, SHADOW | BOLD | UNDER, tr(r->key));
            y += 18 + pad;
            continue;
        }
        int x = side ? mid + 5 : mid - 155, w = r->wide ? 310 : 150;
        if (r->o >= 1000) {
            if (button(x, y, w, tr(r->key), true)) go = r->o - 1000;
        } else if (r->o >= 0) {
            if (option(r->o, x, y, w)) options_apply(r->o);
        } else button(x, y, w, r->val ? trs("options.generic_value", tr(r->key), tr(r->val)) : tr(r->key), false);
        side = r->wide ? 0 : !side;
        if (!side) y += 25;
    }
    ui.clip = old;
    separators(top, ui.gh - 33);
    if (go) show(go);
    return !go && footer_done();
}

static const char *splash(void) {
    static char s[128];
    if (*s) return s;
    time_t t = time(nullptr);
    struct tm d;
    localtime_r(&t, &d);
    int day = d.tm_mon * 100 + d.tm_mday;
    char *all = jar_get("assets/minecraft/texts/splashes.txt", nullptr);
    const char *pick = day == 1124 ? "Merry X-mas!" : day == 1 ? "Happy new year!" : day == 931 ? "OOoooOOOoooo! Spooky!" : nullptr;
    int n = 0;
    for (const char *p = all; p && *p; p++) n += *p == '\n';
    int k = n ? rand() % n : 0;
    char *l = all;
    for (int i = 0; l && i < k; i++) l = strchr(l, '\n') + 1;
    if (!pick && k == 42 && *auth.name) {
        snprintf(s, sizeof s, "%s IS YOU", auth.name);
        for (char *p = s; *p; p++) *p = g_ascii_toupper(*p);
    } else if (pick || l) snprintf(s, sizeof s, "%.*s", pick ? (int)strlen(pick) : (int)strcspn(l, "\n"), pick ? pick : l);
    free(all);
    return s;
}

static void title_screen(Frame *f, double age) {
    static int logo = -1;
    int w = ui.gw, h = ui.gh, x = w / 2 - 100, y = h / 4 + 48;
    if (logo < 0) logo = rand() % 10000 == 0;
    backdrop(f, false);
    ui.alpha = CLAMP(age - 1, 0, 1);
    part(logo ? "title/minceraft" : "title/minecraft", w / 2 - 128, 30, 256, 44, 0, 0, 1024, 176);
    const Sprite *e = sprite("title/edition");
    part("title/edition", w / 2 - 64, 67, 128, 14, 0, 0, e->w, e->h * 14 / 16);
    const char *s = splash();
    int tw = text_width(s);
    float k = (1.8f - fabsf(sinf(fmod(ui.t, 1) * 2 * M_PI) * .1f)) * 100 / (tw + 32) * ui.s, c = cosf(-.34906585f) * k, n = sinf(-.34906585f) * k, keep[6];
    memcpy(keep, ui.m, sizeof keep);
    memcpy(ui.m, (float[6]){c, n, -n, c, (w / 2 + 123) * ui.s, 69 * ui.s}, sizeof ui.m);
    text(-tw / 2, -8, 0xffffff00, SHADOW, s);
    memcpy(ui.m, keep, sizeof keep);
    if (button(x, y, 200, tr("menu.singleplayer"), true)) saves_load(), show(nsaves ? WORLDS : CREATE), edit_set(&find_box, ""), create_reset();
    button(x, y + 24, 200, tr("menu.multiplayer"), false);
    button(x, y + 48, 200, tr("menu.online"), false);
    icon_button(w / 2 - 34, y + 72, "friends/friends", 16, tr("options.friendsList"), false);
    icon_button(w / 2 - 10, y + 72, "icon/language", 15, tr("options.language"), false);
    icon_button(w / 2 + 14, y + 72, "icon/accessibility", 15, tr("options.accessibility"), false);
    if (button(x, y + 96, 98, tr("menu.options"), true)) show(OPTIONS);
    if (button(w / 2 + 2, y + 96, 98, tr("menu.quit"), true)) glfwSetWindowShouldClose(win, true);
    text(2, h - 10, WHITE, SHADOW, "Minecraft " VERSION);
    s = tr("title.credits"), tw = text_width(s);
    text(w - tw - 2, h - 10, WHITE, SHADOW | (over(w - tw - 2, h - 10, tw, 10) ? UNDER : 0), s);
    ui.alpha = 1;
}

static void options_screen(Frame *f) {
    static const struct { const char *key; int to; } B[] = {{"options.skinCustomisation"}, {"options.sounds", SOUNDS}, {"options.video", VIDEO}, {"options.controls", CONTROLS}, {"options.language"}, {"options.chat"}, {"options.resourcepack"}, {"options.accessibility"}, {"options.telemetry"}, {"options.credits_and_attribution"}};
    int mid = ui.gw / 2, y = MIN(91, ui.gh - 33 - 120);
    backdrop(f, true);
    center(mid, 12, WHITE, tr("options.title"));
    if (option(O_FOV, mid - 154, 29, 150)) options_apply(O_FOV);
    button(mid + 4, 29, 150, tr("options.online"), false);
    for (int i = 0; i < LEN(B); i++) if (button(i & 1 ? mid + 4 : mid - 154, y + i / 2 * 24, 150, tr(B[i].key), B[i].to)) show(B[i].to);
    if (screen() == OPTIONS && footer_done()) back(), options_save();
}

static void pause_screen(Frame *f) {
    int mid = ui.gw / 2, y = (int)((ui.gh - 166) * .25f) + 50;
    backdrop(f, true);
    center(mid, 40, WHITE, tr("menu.game"));
    if (button(mid - 102, y, 204, tr("menu.returnToGame"), true) || hit[GLFW_KEY_ESCAPE]) {
        back();
        return;
    }
    button(mid - 102, y + 24, 98, tr("gui.advancements"), false), button(mid + 4, y + 24, 98, tr("gui.stats"), false);
    icon_button(mid - 46, y + 48, "friends/friends", 16, tr("options.friendsList"), false), icon_button(mid - 22, y + 48, "pause_menu/other_players", 16, tr("menu.other_players"), false);
    icon_button(mid + 2, y + 48, "pause_menu/bug", 13, tr("menu.reportBugs"), false), icon_button(mid + 26, y + 48, "pause_menu/feedback", 20, tr("menu.sendFeedback"), false);
    if (button(mid - 102, y + 72, 98, tr("menu.options"), true)) show(OPTIONS);
    button(mid + 4, y + 72, 98, tr("options.worldOptions.button"), false);
    if (button(mid - 102, y + 96, 204, tr("menu.returnToMenu"), true)) leave_world = true;
}

static int newest(const void *a, const void *b) {
    const Save *p = a, *q = b;
    return p->last != q->last ? p->last < q->last ? 1 : -1 : strcmp(p->dir, q->dir);
}

static void save_write(const Save *s) {
    char *p = fmt("%s/saves/%s/level", home, s->dir), *d = fmt("%s\n%lld\n%lld\n", s->name, (long long)s->seed, (long long)s->last);
    mkdirs(p);
    write_file(p, d, strlen(d));
    free(p), free(d);
}

static void saves_load(void) {
    char *p = fmt("%s/saves", home);
    DIR *d = opendir(p);
    free(p), free(saves), saves = nullptr, nsaves = 0, picked = -1;
    for (struct dirent *e; d && (e = readdir(d));) {
        if (*e->d_name == '.' || strlen(e->d_name) >= sizeof saves->dir) continue;
        Save s = {};
        struct stat st;
        snprintf(s.dir, sizeof s.dir, "%s", e->d_name);
        char *l = fmt("%s/saves/%s/level", home, s.dir), *t = slurp(l, nullptr), *end = nullptr;
        if (t) {
            size_t n = strcspn(t, "\n");
            snprintf(s.name, sizeof s.name, "%.*s", (int)n, t);
            long long seed = 0, last = 0;
            sscanf(t + n, "%lld %lld", &seed, &last);
            s.seed = seed, s.last = last;
        } else {
            s.seed = strtoll(s.dir, &end, 10);
            snprintf(s.name, sizeof s.name, "%.63s", s.dir);
            free(l), l = fmt("%s/saves/%s/player", home, s.dir);
            if (!stat(l, &st) || !fstatat(dirfd(d), s.dir, &st, 0)) s.last = st.st_mtime;
        }
        bool ok = t || (end && !*end && end != s.dir);
        free(l), free(t);
        if (!ok) continue;
        if (!(saves = realloc(saves, (nsaves + 1) * sizeof *saves))) die("out of memory");
        saves[nsaves++] = s;
    }
    if (d) closedir(d);
    if (nsaves) qsort(saves, nsaves, sizeof *saves, newest);
}

static void save_delete(const Save *s) {
    char *p = fmt("%s/saves/%s", home, s->dir);
    DIR *d = opendir(p);
    for (struct dirent *e; d && (e = readdir(d));) if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) unlinkat(dirfd(d), e->d_name, 0);
    if (d) closedir(d);
    if (rmdir(p)) fprintf(stderr, "whisker: cannot delete %s: %s\n", p, strerror(errno));
    free(p);
}

static Save playing;
static int create_tab;

static void create_reset(void) { edit_set(&name_box, tr("selectWorld.newWorld")), edit_set(&seed_box, ""), create_tab = 0; }

static void enter(const Save *s) { playing = *s, playing.last = time(nullptr), enter_world = true; }

static void worlds_screen(Frame *f) {
    static double clicked;
    int mid = ui.gw / 2, top = 49, h = ui.gh - 109, all = 4, y0, n = 0;
    backdrop(f, true);
    center(mid, 8, WHITE, tr("selectWorld.title"));
    textbox(&find_box, mid - 100, 21, 200, tr("gui.selectWorld.search"));
    char want[sizeof find_box.s];
    for (int i = 0; i < (int)sizeof want; i++) want[i] = g_ascii_tolower(find_box.s[i]);
    bool match[nsaves + 1];
    for (int i = 0; i < nsaves; i++) {
        char low[2][96];
        for (int k = 0; k < 2; k++) {
            snprintf(low[k], sizeof low[k], "%s", k ? saves[i].dir : saves[i].name);
            for (char *p = low[k]; *p; p++) *p = g_ascii_tolower(*p);
        }
        if ((match[i] = strstr(low[0], want) || strstr(low[1], want))) all += 36;
    }
    scrolled(&scroll, mid + 143, top, h, all, 18);
    wallpaper("menu_list_background", 0, top, ui.gw, h, ui.gw, top + h + (int)scroll.at);
    Clip old = clip(0, top, ui.gw, h);
    y0 = top + 2 - (int)scroll.at;
    int play = -1;
    for (int i = 0; i < nsaves; i++) {
        if (!match[i]) continue;
        int x = mid - 135, y = y0 + n++ * 36;
        const Save *s = saves + i;
        if (i == picked) fill(x, y, 270, 36, WHITE), fill(x + 1, y + 1, 268, 34, 0xff000000);
        const Sprite *icon = sprite("misc/unknown_server");
        blit(x + 2, y + 2, 32, 32, GUI | icon->layer, icon->x, icon->y, icon->w, icon->h, WHITE);
        char when[64];
        struct tm d;
        localtime_r(&s->last, &d);
        strftime(when, sizeof when, "%-m/%-d/%y, %-I:%M %p", &d);
        text(x + 37, y + 3, WHITE, SHADOW, s->name);
        text(x + 37, y + 14, 0xff808080, SHADOW, strf("%s (%s)", s->dir, when));
        text(x + 37, y + 23, 0xff808080, SHADOW, strf("%s, %s " VERSION, tr("gameMode.creative"), tr("selectWorld.version")));
        if (!over(x, y, 270, 36)) continue;
        bool icon_hot = over(x + 2, y + 2, 32, 32);
        fill(x + 2, y + 2, 32, 32, 0xa0909090);
        draw(icon_hot ? "world_list/join_highlighted" : "world_list/join", x + 2, y + 2, 32, 32);
        if (mhit[0]) {
            if (icon_hot || (picked == i && ui.t - clicked < .25)) play = i;
            picked = i, clicked = ui.t, mhit[0] = false;
            if (play >= 0) sound_ui();
        }
    }
    ui.clip = old;
    separators(top, top + h);
    bool on = picked >= 0;
    int y = ui.gh - 52;
    if (button(mid - 154, y, 150, tr("selectWorld.select"), on)) play = picked;
    if (button(mid + 4, y, 150, tr("selectWorld.create"), true)) show(CREATE), create_reset(), ui.focus = &name_box;
    else if (button(mid - 154, y + 24, 71, tr("selectWorld.edit"), on)) edit_set(&name_box, saves[picked].name), show(EDIT_WORLD), ui.focus = &name_box;
    else if (button(mid - 75, y + 24, 71, tr("selectWorld.delete"), on)) show(DELETE_WORLD);
    else if (button(mid + 4, y + 24, 71, tr("selectWorld.recreate"), on)) {
        show(CREATE), create_reset();
        edit_set(&name_box, saves[picked].name), edit_set(&seed_box, strf("%lld", (long long)saves[picked].seed));
    } else if (button(mid + 83, y + 24, 71, tr("gui.back"), true) || hit[GLFW_KEY_ESCAPE]) back();
    if (play >= 0) enter(saves + play);
}

static void create_screen(Frame *f) {
    static const char *const T[] = {"createWorld.tab.game.title", "createWorld.tab.world.title", "createWorld.tab.more.title"};
    int mid = ui.gw / 2, tw = (MIN(400, ui.gw) - 28) / 3 / 2 * 2, x0 = mid - tw * 3 / 2, h = ui.gh - 33 - 24;
    backdrop(f, true);
    wallpaper("tab_header_background", 0, 0, ui.gw, 24, 0, 0);
    for (int i = 0; i < 3; i++) {
        bool hot = over(x0 + i * tw, 0, tw, 24), on = create_tab == i;
        draw(on ? hot ? "widget/tab_selected_highlighted" : "widget/tab_selected" : hot ? "widget/tab_highlighted" : "widget/tab", x0 + i * tw, 0, tw, 24);
        label(x0 + i * tw + 1, on ? 0 : 3, tw - 2, on ? 24 : 21, WHITE, tr(T[i]));
        if (on) {
            int w = MIN(text_width(tr(T[i])), tw - 4);
            fill(x0 + i * tw + (tw - w) / 2, 22, w, 1, WHITE);
        } else if (press(x0 + i * tw, 0, tw, 24, true)) create_tab = i;
    }
    Clip old = clip(0, 0, x0, 24);
    for (int x = 0; x < x0; x += 32) part("header_separator", x, 22, 32, 2, 0, 0, 32, 2);
    ui.clip = old, old = clip(x0 + tw * 3, 0, ui.gw, 24);
    for (int x = x0 + tw * 3; x < ui.gw; x += 32) part("header_separator", x, 22, 32, 2, 0, 0, 32, 2);
    ui.clip = old;
    if (create_tab == 0) {
        int y = 24 + (h - 117) / 6;
        text(mid - 104, y, WHITE, SHADOW, tr("selectWorld.enterName"));
        textbox(&name_box, mid - 104, y + 13, 208, nullptr);
        button(mid - 105, y + 41, 210, trs("options.generic_value", tr("selectWorld.gameMode"), tr("selectWorld.gameMode.creative")), false);
        button(mid - 105, y + 69, 210, trs("options.generic_value", tr("options.difficulty"), tr("options.difficulty.peaceful")), false);
        button(mid - 105, y + 97, 210, trs("options.generic_value", tr("selectWorld.allowCommands.new"), tr("options.off")), false);
    } else if (create_tab == 1) {
        int y = 24 + (h - 121) / 6;
        button(mid - 155, y, 150, trs("options.generic_value", tr("selectWorld.mapType"), tr("generator.minecraft.normal")), false);
        button(mid + 5, y, 150, tr("selectWorld.customizeType"), false);
        text(mid - 154, y + 28, WHITE, SHADOW, tr("selectWorld.enterSeed"));
        textbox(&seed_box, mid - 154, y + 41, 308, tr("selectWorld.seedInfo"));
        text(mid - 153, y + 75, WHITE, SHADOW, tr("selectWorld.mapFeatures"));
        button(mid + 111, y + 69, 44, tr("options.off"), false);
        text(mid - 153, y + 107, WHITE, SHADOW, tr("selectWorld.bonusItems"));
        button(mid + 111, y + 101, 44, tr("options.off"), false);
    } else {
        static const char *const B[] = {"selectWorld.gameRules", "selectWorld.experiments", "selectWorld.dataPacks"};
        for (int i = 0; i < 3; i++) button(mid - 105, 24 + (h - 76) / 6 + i * 28, 210, tr(B[i]), false);
    }
    for (int x = 0; x < ui.gw; x += 32) part("footer_separator", x, ui.gh - 35, 32, 2, 0, 0, 32, 2);
    if (button(mid - 154, ui.gh - 27, 150, tr("selectWorld.create"), true) || hit[GLFW_KEY_ENTER]) {
        Save s = {.seed = parse_seed(seed_box.s)};
        snprintf(s.name, sizeof s.name, "%s", *name_box.s ? name_box.s : tr("selectWorld.newWorld"));
        char base[64];
        snprintf(base, sizeof base, "%s", s.name);
        for (char *p = base; *p; p++) if (strchr("/\\:*?\"<>|\n\r\t`", *p) || (p == base && *p == '.')) *p = '_';
        snprintf(s.dir, sizeof s.dir, "%s", base);
        for (int i = 1;; i++) {
            char *p = fmt("%s/saves/%s", home, s.dir);
            bool taken = !access(p, F_OK);
            free(p);
            if (!taken) break;
            snprintf(s.dir, sizeof s.dir, "%s (%d)", base, i);
        }
        enter(&s);
    } else if (button(mid + 4, ui.gh - 27, 150, tr("gui.cancel"), true) || hit[GLFW_KEY_ESCAPE]) back();
}

static void delete_screen(Frame *f) {
    int mid = ui.gw / 2, y = (ui.gh - 70) / 2;
    backdrop(f, true);
    center(mid, y, WHITE, tr("selectWorld.deleteQuestion"));
    center(mid, y + 17, WHITE, trs("selectWorld.deleteWarning", saves[picked].name, ""));
    if (button(mid - 152, y + 50, 150, tr("selectWorld.deleteButton"), true)) save_delete(saves + picked), back(), saves_load();
    else if (button(mid + 2, y + 50, 150, tr("gui.cancel"), true) || hit[GLFW_KEY_ESCAPE]) back();
}

static void edit_screen(Frame *f) {
    static const char *const B[] = {"selectWorld.edit.resetIcon", "selectWorld.edit.openFolder", "selectWorld.edit.backup", "selectWorld.edit.backupFolder", "selectWorld.edit.optimize"};
    int mid = ui.gw / 2, y = (ui.gh - 234) / 2;
    backdrop(f, true);
    center(mid, 15, WHITE, tr("selectWorld.edit.title"));
    text(mid - 100, y + 25, GREY, SHADOW, tr("selectWorld.enterName"));
    textbox(&name_box, mid - 100, y + 39, 200, nullptr);
    for (int i = 0; i < LEN(B); i++) button(mid - 100, y + 64 + i * 25, 200, tr(B[i]), false);
    if (button(mid - 100, y + 214, 98, tr("selectWorld.edit.save"), *name_box.s) || (*name_box.s && hit[GLFW_KEY_ENTER])) {
        snprintf(saves[picked].name, sizeof saves->name, "%s", name_box.s);
        save_write(saves + picked), back();
    } else if (button(mid + 2, y + 214, 98, tr("gui.cancel"), true) || hit[GLFW_KEY_ESCAPE]) back();
}

static bool loading_screen(Frame *f) {
    enum { R = 5 };
    int cx = (int)floor(me.pos[0]) >> 4, cz = (int)floor(me.pos[2]) >> 4, r = MIN(R, world.rd), ready = 0, all = (2 * r + 1) * (2 * r + 1), w = ui.gw, h = ui.gh;
    bool open = world.open;
    world.open = false, backdrop(f, true), world.open = open;
    int y = h / 2 - R * 2 - 27;
    center(w / 2, y, WHITE, tr("multiplayer.downloadingTerrain"));
    for (int z = -r; z <= r; z++)
        for (int x = -r; x <= r; x++) {
            const Slot *s = slot(cx + x, cz + z);
            bool mine = s->live && s->cx == cx + x && s->cz == cz + z, done = mine && s->c && s->sent && !s->busy;
            ready += done;
            fill(w / 2 + x * 2 - 1, h / 2 + z * 2 - 1, 2, 2, 0xff000000 | (done ? 0xffffff : !mine ? 0x545454 : s->c ? 0xffe0a0 : s->deco ? 0x21c600 : s->raw ? 0x303572 : 0x80b252));
        }
    fill(w / 2 - 100, y + 12, 200, 2, 0xff000000), fill(w / 2 - 100, y + 12, 200 * ready / all, 2, 0xff00ff00);
    return ready == all;
}

static const struct { const char *title, *icon; signed char list; } TAB[] = {
    {"buildingBlocks", "bricks", 0}, {"coloredBlocks", "cyan_wool", 1}, {"natural", "grass_block", 2}, {"functional", "oak_sign", 3}, {"redstone", "redstone", 4}, {"hotbar", "bookshelf", -1}, {"search", "compass", -2},
    {"tools", "diamond_pickaxe", 5}, {"combat", "netherite_sword", 6}, {"foodAndDrink", "golden_apple", 7}, {"ingredients", "iron_ingot", 8}, {"spawnEggs", "creeper_spawn_egg", 9}, {"op", "command_block", -3}, {"inventory", "chest", -4}};
enum { T_HOTBARS = 5, T_SEARCH = 6, T_OP = 12, T_INV = 13 };

static struct {
    Stack held, bar[9][9];
    int tab, nfound;
    u16 found[LEN(item)];
    Field find;
    double at;
    bool drag, ready;
    char note[96];
    double until;
} inv;

static void draw_stack(Stack s, float x, float y) {
    int at = s.n ? icon_cell(s.id) : -1;
    if (at < 0) return;
    int n = icons.n, per = icons.per;
    blit(x, y, 16, 16, GUI | (gui.layers - ICON_LAYERS + at / (per * per)), at % per * n, at / per % per * n, n, n, WHITE);
    if (s.n > 1) text(x + 17 - text_width(strf("%d", s.n)), y + 9, WHITE, SHADOW, strf("%d", s.n));
}

static void hotbars_file(bool save) {
    char *p = fmt("%s/hotbar", home), *s = nullptr;
    if (save) {
        size_t n;
        FILE *f = open_memstream(&s, &n);
        for (int i = 0; i < 81; i++) if (inv.bar[i / 9][i % 9].n) fprintf(f, "%d:%s:%d ", i, item[inv.bar[i / 9][i % 9].id].name, inv.bar[i / 9][i % 9].n);
        fclose(f);
        write_file(p, s, n);
    } else if ((s = slurp(p, nullptr)))
        for (char *w = strtok(s, " "); w; w = strtok(nullptr, " ")) {
            int i, n, id;
            char name[64];
            if (sscanf(w, "%d:%63[^:]:%d", &i, name, &n) == 3 && (unsigned)i < 81 && (id = item_find(name)) >= 0) inv.bar[i / 9][i % 9] = (Stack){id, CLAMP(n, 1, item[id].stack)};
        }
    free(s), free(p);
}

static void say(const char *s) { snprintf(inv.note, sizeof inv.note, "%s", s), inv.until = ui.t + 3; }

static void item_tip(int id) {
    static const char *const C[] = {"", "#ffff55", "#55ffff", "#ff55ff"};
    char s[256];
    int n = snprintf(s, sizeof s, "%s%s", C[item[id].rare], item_name(id));
    if (TAB[inv.tab].list < 0)
        for (int t = 0; t < LEN(TAB) && n < (int)sizeof s; t++)
            for (int k = 0; TAB[t].list >= 0 && k < ntab[TAB[t].list]; k++)
                if (tab_items[TAB[t].list][k] == id) {
                    n += snprintf(s + n, sizeof s - n, "\n#5555ff%s", tr(strf("itemGroup.%s", TAB[t].title)));
                    break;
                }
    tooltip(s, true);
}

static bool same(Stack a, Stack b) { return a.n && b.n && a.id == b.id; }

static bool wears(int id, int slot) {
    static const char *const W[] = {" _helmet _skull _head carved_pumpkin ", " _chestplate elytra ", " _leggings ", " _boots "};
    return listed(W[slot], item[id].name, true);
}

static bool slot_at(int x, int y, Stack *s, bool store, const char *empty) {
    bool hot = over(x - 1, y - 1, 18, 18);
    if (hot) draw("container/slot_highlight_back", x - 4, y - 4, 24, 24);
    if (!s->n && empty) draw(empty, x, y, 16, 16);
    draw_stack(*s, x, y);
    if (!hot) return false;
    draw("container/slot_highlight_front", x - 4, y - 4, 24, 24);
    if (s->n && !inv.held.n) item_tip(s->id);
    bool shift = down[GLFW_KEY_LEFT_SHIFT] || down[GLFW_KEY_RIGHT_SHIFT];
    for (int i = 0; i < 9; i++) {
        if (!hit[GLFW_KEY_1 + i]) continue;
        Stack old = me.inv[i];
        me.inv[i] = *s, *typed = 0;
        if (store) *s = old;
        else if (s->n) me.inv[i].n = item[s->id].stack;
    }
    if (!store) {
        Stack *h = &inv.held;
        int max = s->n ? item[s->id].stack : 0;
        if (mhit[2] && s->n) *h = (Stack){s->id, max};
        else if (mhit[0] || mhit[1]) {
            if (h->n && same(*h, *s)) {
                if (mhit[0]) h->n = shift ? max : MIN(h->n + 1, max);
                else h->n--;
            } else if (s->n && !h->n) *h = (Stack){s->id, shift ? max : 1};
            else if (mhit[0]) h->n = 0;
            else if (h->n) h->n--;
        }
    } else if (mhit[2] && s->n && !inv.held.n) inv.held = (Stack){s->id, item[s->id].stack};
    mhit[2] = false;
    return true;
}

static void slot_click(Stack *s, int only) {
    Stack *h = &inv.held, old = *s;
    int max = h->n ? item[h->id].stack : 0;
    if (only >= 0 && h->n && !wears(h->id, only)) return;
    if (only >= 0) max = MIN(max, 1);
    if (mhit[0]) {
        if (!h->n) *h = *s, s->n = 0;
        else if (!s->n) *s = (Stack){h->id, MIN(h->n, max)}, h->n -= s->n;
        else if (same(*h, *s)) s->n = MIN(old.n + h->n, max), h->n -= s->n - old.n;
        else if (h->n <= max) *s = *h, *h = old;
    } else if (mhit[1]) {
        if (!h->n) h->id = s->id, h->n = (s->n + 1) / 2, s->n -= h->n;
        else if (!s->n) *s = (Stack){h->id, 1}, h->n--;
        else if (same(*h, *s) && s->n < max) s->n++, h->n--;
    }
}

static void find_items(void) {
    static bool seen[LEN(item)];
    char want[sizeof inv.find.s];
    memset(seen, 0, sizeof seen);
    inv.nfound = 0, inv.at = 0;
    for (int i = 0; i < (int)sizeof want; i++) want[i] = g_ascii_tolower(inv.find.s[i]);
    for (int t = 0; t < 10; t++)
        for (int k = 0; k < ntab[t]; k++) {
            int id = tab_items[t][k];
            char low[96];
            snprintf(low, sizeof low, "%s", item_name(id));
            for (char *p = low; *p; p++) *p = g_ascii_tolower(*p);
            if (!seen[id] && (strstr(low, want) || strstr(item[id].name, want))) inv.found[inv.nfound++] = id;
            seen[id] = true;
        }
}

static void inventory_screen(void) {
    int x = (ui.gw - 195) / 2, y = (ui.gh - 136) / 2, was = inv.tab;
    if (!inv.ready) inv.ready = true, find_items();
    fill(0, 0, ui.gw, ui.gh, 0xc0101010);
    ui.v[ui.n - 3].color = ui.v[ui.n - 2].color = 0xd0101010;
    for (int pass = 0; pass < 2; pass++) {
        for (int t = 0; t < LEN(TAB); t++) {
            int col = t % 7, tx = x + (col > 4 ? 195 - 27 * (7 - col) + 1 : 27 * col), ty = t < 7 ? y - 28 : y + 132;
            if (t == T_OP || (t == inv.tab) != pass) continue;
            draw(strf("container/creative_inventory/tab_%s_%s_%d", t < 7 ? "top" : "bottom", pass ? "selected" : "unselected", col + 1), tx, ty, 26, 32);
            draw_stack((Stack){item_find(TAB[t].icon), 1}, tx + 5, ty + 8 + (t < 7 ? 1 : -1));
            if (over(tx + 2, ty + 3, 21, 27)) {
                tooltip(tr(strf("itemGroup.%s", TAB[t].title)), true);
                if (mhit[0]) was = t, mhit[0] = false;
            }
        }
        if (!pass) part(inv.tab == T_SEARCH ? "container/creative_inventory/tab_item_search" : inv.tab == T_INV ? "container/creative_inventory/tab_inventory" : "container/creative_inventory/tab_items", x, y, 195, 136, 0, 0, 195, 136);
    }
    if (inv.tab != T_INV) text(x + 8, y + 6, 0xff404040, 0, tr(strf("itemGroup.%s", TAB[inv.tab].title)));
    bool in = over(x, y, 195, 136);
    if (inv.tab == T_INV) {
        static const char *const E[] = {"helmet", "chestplate", "leggings", "boots"};
        for (int i = 0; i < 4; i++) if (slot_at(x + 54 + i / 2 * 54, y + 6 + i % 2 * 27, me.inv + 36 + i, true, strf("container/slot/%s", E[i]))) slot_click(me.inv + 36 + i, i);
        if (slot_at(x + 35, y + 20, me.inv + 40, true, "container/slot/shield")) slot_click(me.inv + 40, -1);
        for (int i = 0; i < 27; i++) if (slot_at(x + 9 + i % 9 * 18, y + 54 + i / 9 * 18, me.inv + 9 + i, true, nullptr)) slot_click(me.inv + 9 + i, -1);
        if (over(x + 172, y + 111, 18, 18)) {
            draw("container/slot_highlight_back", x + 169, y + 108, 24, 24), draw("container/slot_highlight_front", x + 169, y + 108, 24, 24);
            if (!inv.held.n) tooltip(tr("inventory.binSlot"), true);
            if (mhit[0]) {
                if (down[GLFW_KEY_LEFT_SHIFT] || down[GLFW_KEY_RIGHT_SHIFT]) memset(me.inv, 0, sizeof me.inv);
                inv.held.n = 0;
            }
        }
    } else {
        int list = TAB[inv.tab].list, n = list >= 0 ? ntab[list] : inv.tab == T_SEARCH ? inv.nfound : 81, rows = MAX((n + 8) / 9 - 5, 0), bar = y + 18;
        if (rows) inv.at = CLAMP(inv.at - wheel / rows, 0, 1);
        if (rows && mhit[0] && over(x + 175, bar, 14, 112)) inv.drag = true, mhit[0] = false;
        if (!mdown[0]) inv.drag = false;
        if (inv.drag) inv.at = CLAMP((ui.my - bar - 7.5) / 97, 0, 1);
        draw(rows ? "container/creative_inventory/scroller" : "container/creative_inventory/scroller_disabled", x + 175, bar + (int)(95 * inv.at), 12, 15);
        int first = (int)(inv.at * rows + .5) * 9;
        for (int i = 0; i < 45; i++) {
            int k = first + i, sx = x + 9 + i % 9 * 18, sy = y + 18 + i / 9 * 18;
            Stack s = {};
            if (inv.tab == T_HOTBARS) {
                s = inv.bar[k / 9][k % 9];
                bool none = true;
                for (int q = 0; q < 9; q++) none &= !inv.bar[k / 9][q].n;
                if (none && k % 9 == k / 9) {
                    draw_stack((Stack){item_find("paper"), 1}, sx, sy);
                    if (over(sx - 1, sy - 1, 18, 18)) tooltip(trs("inventory.hotbarInfo", "C", strf("%d", k / 9 + 1)), true);
                    continue;
                }
            } else if (k < n) s = (Stack){list >= 0 ? tab_items[list][k] : inv.found[k], 1};
            slot_at(sx, sy, &s, false, nullptr);
        }
        if (inv.tab == T_SEARCH) {
            ui.focus = &inv.find;
            if (edit_text(&inv.find, x + 82, y + 6, 80, nullptr)) find_items();
        }
    }
    for (int i = 0; i < 9; i++) if (slot_at(x + 9 + i * 18, y + 112, me.inv + i, true, nullptr)) slot_click(me.inv + i, -1);
    if (!in && (mhit[0] || mhit[1])) inv.held.n = mhit[1] && inv.held.n ? inv.held.n - 1 : 0;
    if (inv.held.n) draw_stack(inv.held, (int)ui.mx - 8, (int)ui.my - 8);
    if (was != inv.tab) inv.tab = was, inv.at = 0, *typed = 0, inv.ready = was != T_SEARCH, ui.focus = nullptr, edit_set(&inv.find, "");
    if (hit[GLFW_KEY_ESCAPE] || (hit[GLFW_KEY_E] && inv.tab != T_SEARCH)) inv.held.n = 0, back();
}

static void facts(bool right, int *y, const char *title, u32 accent, int n, const char *const (*row)[2]) {
    int names = 0, w = title ? text_width(title) + 3 : 0, h = n * 9 + (title ? 9 : 0);
    for (int i = 0; i < n; i++) if (row[i][0]) names = MAX(names, text_width(row[i][0]));
    for (int i = 0; i < n; i++) w = MAX(w, row[i][0] ? names + 5 + text_width(row[i][1]) : text_width(row[i][1]));
    int x = right ? ui.gw - 3 - w : 3, at = *y;
    if (title) fill(x - 1, at - 1, w + 2, 9, 0x90303030), text(x + 3, at, WHITE, 0, title), at += 9;
    fill(x - 1, at - 1, w + 2, *y + h + 2 - at, 0x90505050);
    for (int i = 0; i < n; i++, at += 9) {
        if (row[i][0]) text(x + names - text_width(row[i][0]), at, 0xffe0e0e0, 0, strf("%s:", row[i][0])), text(x + names + 5, at, 0xffd0d0d0, 0, row[i][1]);
        else text(x, at, 0xffe0e0e0, 0, row[i][1]);
    }
    if (title) fill(right ? ui.gw - 1 : 0, *y - 1, 1, h + 2, accent | 0xff000000);
    *y += h + 9;
}

static void debug_text(double fps) {
    static const char *const way[] = {"south", "west", "north", "east"}, *const sign[] = {"Towards positive Z", "Towards negative X", "Towards negative Z", "Towards positive X"};
    static char cpu[128];
    int l = 2, r = 2, b[3], look = (int)floorf(me.yaw / 90 + .5f) & 3;
    for (int i = 0; i < 3; i++) b[i] = floor(me.pos[i]);
    int cx = b[0] >> 4, cz = b[2] >> 4;
    if (!*cpu) {
        FILE *f = fopen("/proc/cpuinfo", "r");
        char line[256], *m = nullptr;
        while (f && fgets(line, sizeof line, f)) if (!strncmp(line, "model name", 10) && (m = strchr(line, ':'))) break;
        snprintf(cpu, sizeof cpu, "\1%ldx %.*s", sysconf(_SC_NPROCESSORS_ONLN), m ? (int)strcspn(m + 2, "\n") : 7, m ? m + 2 : "unknown");
        if (f) fclose(f);
    }
    long pages = 0, all = sysconf(_SC_PHYS_PAGES), unit = sysconf(_SC_PAGESIZE);
    FILE *f = fopen("/proc/self/statm", "r");
    if (f) {
        if (fscanf(f, "%*d %ld", &pages) != 1) pages = 0;
        fclose(f);
    }
    int ready = 0, sections = 0;
    for (int i = 0; i < GRID * GRID; i++) ready += world.s[i].c != nullptr, sections += world.s[i].nsolid + world.s[i].ntrans > 0;
    facts(false, &l, nullptr, 0, 1, (const char *const[][2]){{nullptr, "Minecraft " VERSION " (" VERSION "/Whisker)"}});
    facts(true, &r, nullptr, 0, 1, (const char *const[][2]){{nullptr, strf("%.0f fps T: %s%s", fps, opt[O_FPS] == 260 ? "inf" : strf("%u", opt[O_FPS]), opt[O_VSYNC] ? " (fifo)" : " (immediate)")}});
    facts(false, &l, "Position", 0xffffff, 6, (const char *const[][2]){{"XYZ", strf("\1%.3f\2 / \1%.5f\2 / \1%.3f", me.pos[0], me.pos[1], me.pos[2])}, {"Block", strf("\1%d %d %d", b[0], b[1], b[2])},
          {"Chunk", strf("\1%d %d %d\2 [\1%d %d\2 in \1r.%d.%d.mca\2]", cx, b[1] >> 4, cz, cx & 31, cz & 31, cx >> 5, cz >> 5)}, {"Facing", strf("\1%s\2 (\1%s\2) (\1%.1f\2 / \1%.1f\2)", way[look], sign[look], remainderf(me.yaw, 360), me.pitch)},
          {"Dimension", "\1minecraft:overworld"}, {"Section-Relative", strf("\1%02d %02d %02d", b[0] & 15, b[1] & 15, b[2] & 15)}});
    facts(true, &r, "Memory", 0xff9900, 1, (const char *const[][2]){{"Used", strf("\1%2ld\2%% \1%03ld\2MiB", pages * 100 / MAX(all, 1), pages * unit >> 20)}});
    facts(true, &r, "System Specs", 0xff0000, 5, (const char *const[][2]){{"CPU", cpu}, {"Display", strf("\1%d\2x\1%d\2 (\1%s\2)", ui.w, ui.h, gpu_info[0])}, {"Window", strf("\1%d\2x\1%d", ui.w, ui.h)}, {nullptr, gpu_info[1]}, {nullptr, strf("%s %s", gpu->name, gpu_info[2])}});
    facts(true, &r, "Performance Impactors", 0x00ff00, 2, (const char *const[][2]){{"Client Chunks", strf("\1%d\2 loaded", ready)}, {"Sections", strf("\1%d\2 drawn", sections)}});
}

static void hud(Frame *f, double fps, bool debug) {
    int w = ui.gw, h = ui.gh, x = w / 2 - 91;
    if (debug) {
        static const u32 col[] = {0xffff0000, 0xff00ff00, 0xff7f7fff};
        float keep[6];
        memcpy(keep, ui.m, sizeof keep);
        for (int pass = 0; pass < 2; pass++)
            for (int i = 0; i < 3; i++) {
                float r = f->u.right[i], u = f->u.up[i], rl = 0, ul = 0;
                for (int k = 0; k < 3; k++) rl += f->u.right[k] * f->u.right[k], ul += f->u.up[k] * f->u.up[k];
                float dx = r / sqrtf(rl) * ui.s, dy = -u / sqrtf(ul) * ui.s, l = hypotf(dx, dy);
                if (l < .01f) continue;
                memcpy(ui.m, (float[6]){dx, dy, -dy / l, dx / l, ui.w / 2.f, ui.h / 2.f}, sizeof ui.m);
                fill(0, pass ? -ui.s / 2.f : -ui.s, 10, pass ? ui.s : 2 * ui.s, pass ? col[i] : 0xff000000);
            }
        memcpy(ui.m, keep, sizeof keep);
    } else f->cross = ui.n, draw("hud/crosshair", (w - 15) / 2, (h - 15) / 2, 15, 15);
    draw("hud/hotbar", x, h - 22, 182, 22);
    draw("hud/hotbar_selection", x - 1 + me.sel * 20, h - 23, 24, 23);
    if (me.inv[40].n) draw("hud/hotbar_offhand_left", x - 29, h - 23, 29, 24), draw_stack(me.inv[40], x - 26, h - 19);
    for (int i = 0; i < 9; i++) draw_stack(me.inv[i], x + 3 + i * 20, h - 19);
    static int shown = -1;
    static double since;
    Stack s = me.inv[me.sel];
    int id = s.n ? s.id : -1;
    if (id != shown) shown = id, since = ui.t;
    int left = 40 - (int)((ui.t - since) * 20), alpha = MIN(left * 256 / 10, 255);
    static const u32 rare[] = {0xffffff, 0xffff55, 0x55ffff, 0xff55ff};
    if (s.n && alpha > 0) center(w / 2, h - 45, (u32)alpha << 24 | rare[item[s.id].rare], item_name(s.id));
    if (inv.until > ui.t) center(w / 2, h - 72, (u32)(CLAMP(inv.until - ui.t, 0, 1) * 255) << 24 | 0xffffff, inv.note);
    if (debug) debug_text(fps);
}

static const char BLOCK_SOUNDS[] =
"stone*8 grass gravel*3 stone wood*5 cherry_wood wood*5 bamboo_wood*2 grass*5 cherry_sapling grass*4 stone -*2 sand suspicious_sand sand gravel suspicious_gravel stone deepslate "
"stone deepslate stone deepslate nether_gold_ore wood*5 cherry_wood wood*4 mangrove_roots muddy_mangrove_roots bamboo_wood wood*4 cherry_wood wood*5 bamboo_wood wood*5 cherry_wood "
"wood*8 cherry_wood wood*4 grass*5 cherry_leaves grass*3 poplar_leaves*3 azalea_leaves*2 sponge wet_sponge glass stone deepslate stone*5 wood*17 straw_bed metal*2 stone cobweb "
"grass*4 red_shrub grass*2 wet_grass*2 stone*2 wool*48 stone grass*17 metal iron stone grass wood chiseled_bookshelf shelf*13 stone*2 wood*2 fire*2 spawner creaking_heart wood*2 "
"stone*2 deepslate metal wood crop gravel stone wood*4 cherry_wood wood*5 bamboo_wood wood ladder metal stone wood*4 cherry_wood wood*5 bamboo_wood hanging_sign*4 "
"cherry_wood_hanging_sign hanging_sign*3 nether_wood_hanging_sign*2 hanging_sign*2 bamboo_wood_hanging_sign hanging_sign*4 cherry_wood_hanging_sign hanging_sign*5 "
"nether_wood_hanging_sign*2 bamboo_wood_hanging_sign stone*2 iron wood*5 cherry_wood wood*4 bamboo_wood stone deepslate wood*2 stone snow ice snow*5 wool cactus_flower gravel grass "
"wood*2 netherrack soul_sand soul_soil basalt*2 wood*4 glass*2 wood*2 wool stone glass*16 wood*5 cherry_wood wood*4 bamboo_wood stone*4 packed_mud mud_bricks stone*6 wood*3 iron "
"copper*8 chain*9 glass wood*4 hard_crop*2 vine glow_lichen resin wood stone*2 mud_bricks grass lily_pad resin resin_bricks*5 nether_bricks*3 nether_wart stone*7 glass stone*2 glass "
"wood shelf_mushroom stone*2 deepslate stone wood stone metal wood*3 stone*35 crop*2 wood*5 cherry_wood wood*4 bamboo_wood stone*14 anvil*3 wood metal iron stone wood metal "
"nether_ore metal stone*4 metal stone*17 glass*16 wood cherry_wood wood*4 bamboo_wood*2 slime_block stone*2 iron stone*9 glass grass wool*16 stone*2 packed_ice*6 grass*6 wood*32 "
"stone*4 wood*5 cherry_wood wood*4 bamboo_wood*2 stone*7 mud_bricks nether_bricks stone*8 wood*4 cherry_wood wood*4 bamboo_wood wood*4 cherry_wood wood*4 bamboo_wood wood*4 "
"cherry_wood wood*4 bamboo_wood wood*3 stone*5 crop*4 grass stone*3 frosted_ice brittle_ice stone wart_block nether_bricks bone_block stone*83 sand*16 wet_grass*2 grass metal*2 "
"dried_ghast stone*5 coral_block*5 stone*5 wet_grass*5 stone*5 wet_grass*5 stone*5 wet_grass*5 slime_block blue_ice stone bamboo_sapling bamboo stone*3 - stone*11 nether_bricks "
"stone*12 nether_bricks stone*8 mud_bricks nether_bricks stone nether_bricks stone*3 scaffolding wood*2 stone*2 wood*2 stone wood*2 stone anvil lantern*10 wood*2 sweet_berry_bush "
"stem*4 nylium fungus wart_block roots nether_sprouts stem*4 nylium fungus shroomlight weeping_vines*4 roots nether_wood*22 stone*4 wood grass wood*2 honey_block coral_block "
"netherite_block ancient_debris stone*6 lodestone stone*11 gilded_blackstone stone*5 nether_bricks*2 stone candle*17 wool*17 amethyst_block ice_crystal amethyst_block "
"amethyst_cluster large_amethyst_bud medium_amethyst_bud small_amethyst_bud tuff*4 polished_tuff*4 tuff tuff_bricks*5 sulfur potent_sulfur sulfur*12 cinnabar*13 calcite*13 glass "
"powder_snow sculk_sensor*2 sculk sculk_vein sculk_catalyst sculk_shrieker chiseled_soulshale copper*8 stone deepslate copper*48 copper_grate*8 copper_bulb*8 copper*8 "
"copper_golem_statue*8 copper*8 dripstone_block icicle pointed_dripstone sulfur_spike cave_vines*2 spore_blossom azalea flowering_azalea moss_carpet pink_petals*2 leaf_litter moss "
"big_dripleaf*2 small_dripleaf hanging_roots rooted_dirt mud deepslate*5 polished_deepslate*4 deepslate_tiles*4 deepslate_bricks*6 deepslate_tiles deepslate basalt stone*5 "
"froglight*3 frogspawn deepslate stone*2 trial_spawner vault heavy_core moss moss_carpet*2 grass*2 stone*2 sweet_berry_bush";

enum { C_MASTER, C_MUSIC, C_RECORD, C_WEATHER, C_BLOCKS, C_HOSTILE, C_NEUTRAL, C_PLAYERS, C_AMBIENT, C_VOICE, C_UI };
enum { SND_PLACE, SND_BREAK, SND_STEP, SND_MUFFLED };
enum { VOICES = 64, CHUNK = 32768, QUEUE = 4 };

typedef struct {
    Job job;
    char name[96];
    short *pcm;
    int frames, ch, rate;
    ALuint buf;
    atomic_int ready;
} Sample;

typedef struct { const char *name; float vol, pitch, dist; } Pick;

typedef struct {
    ALuint src;
    Sample *s;
    float vol;
    int cat;
    bool on, started;
} Voice;

typedef struct {
    Job job;
    char name[96], *data;
    size_t len, at;
    OggVorbis_File vf;
    ALuint src, buf[QUEUE];
    short pcm[CHUNK * 2];
    float vol;
    int frames, ch, rate, filled;
    bool on, open, over, stop;
    atomic_int busy;
} Stream;

typedef struct { char step[64], put[64], broke[64]; float vol, pitch; } SoundSet;

static struct {
    ALCdevice *dev;
    ALCcontext *ctx;
    typeof(objects) index;
    Sample *s[512];
    Voice v[VOICES];
    Stream music;
    u8 *of;
    const u64 *both, *inside;
    SoundSet set[160];
    int ns, delay, playing;
    double tick;
    float gain[C_UI + 1];
    int fade, under;
} snd;

static size_t ogg_read(void *to, size_t size, size_t n, void *arg) {
    Stream *m = arg;
    n = MIN(size * n, m->len - m->at);
    memcpy(to, m->data + m->at, n);
    m->at += n;
    return size ? n / size : 0;
}

static bool ogg_open(Stream *m) {
    char *p = fmt("assets/minecraft/sounds/%s.ogg", m->name);
    m->at = 0, m->data = data_get(p, &m->len);
    free(p);
    if (!m->data || ov_open_callbacks(m, &m->vf, nullptr, 0, (ov_callbacks){ogg_read})) {
        free(m->data), m->data = nullptr;
        return false;
    }
    const vorbis_info *i = ov_info(&m->vf, -1);
    m->ch = i->channels, m->rate = i->rate;
    if (m->ch == 1 || m->ch == 2) return true;
    ov_clear(&m->vf), free(m->data), m->data = nullptr;
    return false;
}

static int ogg_fill(Stream *m, short *to, int frames) {
    int n = 0, link;
    while (n < frames) {
        long r = ov_read(&m->vf, (char *)(to + n * m->ch), (frames - n) * m->ch * 2, 0, 2, 1, &link);
        if (r == OV_HOLE) continue;
        if (r <= 0) break;
        n += r / (m->ch * 2);
    }
    return n;
}

static void sample_run(Job *j) {
    Sample *s = (Sample *)j;
    Stream *m = xalloc(sizeof *m);
    snprintf(m->name, sizeof m->name, "%s", s->name);
    if (ogg_open(m)) {
        s->ch = m->ch, s->rate = m->rate;
        for (int cap = CHUNK, n;; cap *= 2) {
            if (!(s->pcm = realloc(s->pcm, cap * 2ul * s->ch))) die("out of memory");
            s->frames += n = ogg_fill(m, s->pcm + s->frames * s->ch, cap - s->frames);
            if (s->frames < cap) break;
        }
        ov_clear(&m->vf), free(m->data);
    }
    free(m);
    atomic_store(&s->ready, 1);
}

static void music_run(Job *j) {
    Stream *m = (Stream *)j;
    if (!m->open) m->open = ogg_open(m), m->over = !m->open;
    m->frames = m->open ? ogg_fill(m, m->pcm, CHUNK) : 0;
    if (m->frames < CHUNK) m->over = true;
    atomic_store(&m->busy, 2);
}

static Sample *sample(const char *name) {
    for (int i = 0; i < LEN(snd.s); i++) {
        Sample *s = snd.s[i];
        if (s && !strcmp(s->name, name)) return s;
        if (s) continue;
        snd.s[i] = s = xalloc(sizeof *s);
        s->job.run = sample_run;
        snprintf(s->name, sizeof s->name, "%s", name);
        submit(&s->job);
        return s;
    }
    return nullptr;
}

static int weight(const J *e) {
    int n = 0;
    for (const J *k = e ? jget(e, "sounds")->kid : nullptr; k; k = k->next) n += k->t == 's' ? 1 : !strcmp(js(k, "type") ? js(k, "type") : "", "event") ? weight(find_key(&snd.index, js(k, "name"))) : (int)jnum(k, "weight", 1);
    return n;
}

static bool pick_sound(const char *event, Pick *p) {
    const J *e = find_key(&snd.index, event);
    int n = weight(e), at = n ? rand() % n : 0;
    for (const J *k = n ? jget(e, "sounds")->kid : nullptr; k; k = k->next) {
        bool plain = k->t == 's', nest = !plain && js(k, "type") && !strcmp(js(k, "type"), "event");
        int w = plain ? 1 : nest ? weight(find_key(&snd.index, js(k, "name"))) : (int)jnum(k, "weight", 1);
        if ((at -= w) >= 0) continue;
        const char *name = plain ? k->s : js(k, "name");
        if (nest) return pick_sound(name, p);
        *p = (Pick){name + (strncmp(name, "minecraft:", 10) ? 0 : 10), plain ? 1 : jnum(k, "volume", 1), plain ? 1 : jnum(k, "pitch", 1), plain ? 16 : jnum(k, "attenuation_distance", 16)};
        return true;
    }
    return false;
}

static Voice *play_sound(const char *event, int cat, float vol, float pitch, const double *at) {
    Pick p;
    if (!snd.ctx || !opt[O_VOL] || !opt[O_VOL + cat] || !pick_sound(event, &p)) return nullptr;
    for (Voice *v = snd.v; v < snd.v + VOICES; v++) {
        Sample *s = v->on ? nullptr : sample(p.name);
        if (!s) continue;
        *v = (Voice){.src = v->src, .s = s, .vol = CLAMP(vol * p.vol, 0, 1), .cat = cat, .on = true};
        alSourcef(v->src, AL_PITCH, CLAMP(pitch * p.pitch, .5f, 2.f));
        alSourcei(v->src, AL_LOOPING, 0);
        alSourcei(v->src, AL_SOURCE_RELATIVE, !at);
        alSourcef(v->src, AL_ROLLOFF_FACTOR, at ? 1 : 0);
        alSourcef(v->src, AL_REFERENCE_DISTANCE, 0);
        alSourcef(v->src, AL_MAX_DISTANCE, MAX(vol * p.vol, 1) * p.dist);
        alSource3f(v->src, AL_POSITION, at ? at[0] : 0, at ? at[1] : 0, at ? at[2] : 0);
        return v;
    }
    return nullptr;
}

static void sound_ui(void) { play_sound("ui.button.click", C_UI, .25f, 1, nullptr); }

static void sound_block(int st, int kind, const int *p) {
    if (!snd.ctx || st < 0 || !snd.of[state_blk[st]]) return;
    const SoundSet *s = snd.set + snd.of[state_blk[st]];
    const char *name = kind == SND_PLACE ? s->put : kind == SND_BREAK ? s->broke : s->step;
    double at[3] = {p[0] + .5, p[1] + .5, p[2] + .5};
    if (kind == SND_STEP) play_sound(name, C_PLAYERS, s->vol * .15f, s->pitch, me.pos);
    else if (kind == SND_MUFFLED) play_sound(name, C_PLAYERS, s->vol * .05f, s->pitch * .8f, me.pos);
    else play_sound(name, C_BLOCKS, (s->vol + 1) / 2, s->pitch * .8f, at);
}

static float wobble(void) { return 1 + (rand() - rand()) / (float)RAND_MAX * .4f; }

static float swim_volume(float k) { return MIN(sqrt(me.vel[0] * me.vel[0] * .2 + me.vel[1] * me.vel[1] + me.vel[2] * me.vel[2] * .2) * k, 1); }

static void sound_step(bool was_wet) {
    static float dist, next = 1;
    float v = swim_volume(.2f);
    if (me.wet && !was_wet) play_sound(v < .25f ? "entity.player.splash" : "entity.player.splash.high_speed", C_PLAYERS, v, wobble(), me.pos);
    if (me.fly || (me.ground && me.sneak)) return;
    dist += hypot(me.pos[0] - me.old[0], me.pos[2] - me.old[2]) * .6f;
    int p[3] = {floor(me.pos[0]), floor(me.pos[1] - .2), floor(me.pos[2])};
    double best = INFINITY;
    for (int i = 0; me.ground && i < 9; i++) {
        int x = floor(me.pos[0] + (i % 3 - 1) * .3), z = floor(me.pos[2] + (i / 3 - 1) * .3), y = floor(me.pos[1] - 1e-5), s = get_block(x, y, z), low = floor(me.pos[1] - .2);
        double d = hypot(x + .5 - me.pos[0], z + .5 - me.pos[2]);
        if (s < 0 || d >= best || blk[state_blk[s]].flags & (F_AIR | F_NOCOL)) continue;
        const char *n = blk[state_blk[s]].name;
        best = d, p[0] = x, p[1] = strstr(n, "fence") || strstr(n, "_wall") ? y : low, p[2] = z;
    }
    int st = get_block(p[0], p[1], p[2]);
    if (dist <= next || st < 0 || (!me.wet && !me.ground)) return;
    next = (int)dist + 1;
    if (me.wet) play_sound("entity.player.swim", C_PLAYERS, swim_volume(.35f), wobble(), me.pos), sound_block(me.ground ? st : -1, SND_MUFFLED, p);
    else {
        int up = get_block(p[0], p[1] + 1, p[2]);
        if (up >= 0 && has(snd.both, up)) sound_block(up, SND_STEP, p), sound_block(st, SND_MUFFLED, p);
        else sound_block(up >= 0 && has(snd.inside, up) ? up : st, SND_STEP, p);
    }
}

static void sound_listen(const double *eye) {
    if (!snd.ctx) return;
    double d[3];
    look_dir(d);
    float yaw = me.yaw * (float)M_PI / 180, pitch = me.pitch * (float)M_PI / 180;
    alListener3f(AL_POSITION, eye[0], eye[1], eye[2]);
    alListenerfv(AL_ORIENTATION, (float[]){d[0], d[1], d[2], -sinf(yaw) * sinf(pitch), cosf(pitch), cosf(yaw) * sinf(pitch)});
    int st = get_block(floor(eye[0]), floor(eye[1]), floor(eye[2]));
    if (st >= 0) state_get(st);
    snd.under = st >= 0 && model.fluid[st] && !(blk[state_blk[st]].flags & F_LAVA);
}

static const char *music_event(void) {
    static char name[64];
    static Arena mem;
    if (!world.open) return "music.menu";
    int x = floor(me.pos[0]), y = floor(me.pos[1]), z = floor(me.pos[2]);
    const Chunk *c = chunk_at(x >> 4, z >> 4);
    const char *biome = c ? W.biome[biome_at(c->quart, nullptr, c->cx * 16, c->cz * 16, x, CLAMP(y, MINY, MINY + HEIGHT - 1), z)].name : "plains";
    afree(&mem);
    const J *m = jget(jget(jar_json(&mem, "data/minecraft/worldgen/biome/%s.json", biome), "attributes"), "minecraft:audio/background_music");
    if (!m) m = jget(jget(jar_json(&mem, "data/minecraft/dimension_type/%s.json", "overworld"), "attributes"), "minecraft:audio/background_music");
    const J *k = snd.under ? jget(m, "underwater") : nullptr;
    if (!k) k = jget(m, "creative");
    if (!k) k = jget(m, "default");
    snprintf(name, sizeof name, "%s", k ? js(k, "sound") + 10 : "music.creative");
    return name;
}

static void music_start(void) {
    Stream *m = &snd.music;
    Pick p;
    if (!pick_sound(music_event(), &p)) return;
    snprintf(m->name, sizeof m->name, "%s", p.name);
    m->vol = p.vol, m->on = true, m->over = m->stop = false, m->filled = 0, m->job.run = music_run;
    atomic_store(&m->busy, 1);
    submit(&m->job);
}

static void music_tick(void) {
    Stream *m = &snd.music;
    int busy = atomic_load(&m->busy), done, state;
    if (!m->on || busy == 1) return;
    alSourcef(m->src, AL_GAIN, m->vol * snd.gain[C_MUSIC]);
    alGetSourcei(m->src, AL_SOURCE_STATE, &state);
    alGetSourcei(m->src, AL_BUFFERS_PROCESSED, &done);
    if (busy == 2 && !m->stop && (m->filled < QUEUE || done)) {
        ALuint b;
        if (m->filled < QUEUE) b = m->buf[m->filled++];
        else alSourceUnqueueBuffers(m->src, 1, &b);
        if (m->frames) {
            alBufferData(b, m->ch == 2 ? AL_FORMAT_STEREO16 : AL_FORMAT_MONO16, m->pcm, m->frames * m->ch * 2, m->rate);
            alSourceQueueBuffers(m->src, 1, &b);
            if (state != AL_PLAYING) alSourcePlay(m->src);
        }
        atomic_store(&m->busy, m->over ? 0 : 1);
        if (!m->over) submit(&m->job);
        return;
    }
    if (!m->stop && (!m->over || busy || state == AL_PLAYING)) return;
    alSourceStop(m->src), alSourcei(m->src, AL_BUFFER, 0);
    if (m->open) ov_clear(&m->vf), free(m->data);
    m->on = m->open = false;
    atomic_store(&m->busy, 0);
}

static void sound_tick(bool paused) {
    static const struct { const char *name; float below; } deep[] = {{"ambient.underwater.loop.additions.ultra_rare", 1e-4f}, {"ambient.underwater.loop.additions.rare", 1e-3f}, {"ambient.underwater.loop.additions", 1e-2f}};
    static Voice *loop;
    static bool in, menu = true, busy;
    if (!snd.ctx) return;
    for (int i = 0; i <= C_UI; i++) snd.gain[i] = opt[O_VOL] / 100.f * (i ? opt[O_VOL + i] / 100.f : 1);
    if (menu == world.open) {
        menu = !world.open, in = false, snd.under = 0, loop = nullptr;
        for (Voice *v = snd.v; v < snd.v + VOICES; v++) if (v->on && v->cat != C_UI) alSourceStop(v->src), v->on = false;
        snd.music.stop = true;
    }
    if (snd.music.on && !snd.gain[C_MUSIC]) snd.music.stop = true;
    for (; ui.t - snd.tick >= .05; snd.tick = MAX(snd.tick + .05, ui.t - .25)) {
        int lo = menu ? 20 : 12000, hi = menu ? 600 : 24000, most = (int[]){24000, 12000, 0}[opt[O_FREQ]];
        if (busy && !snd.music.on) snd.delay = MIN(snd.delay, opt[O_FREQ] == 2 ? 100 : MIN(lo, most) + rand() % (MIN(hi, most) - MIN(lo, most) + 1));
        busy = snd.music.on;
        snd.delay = MIN(snd.delay, hi);
        if (!busy && screen() != LOADING && --snd.delay <= 0 && snd.gain[C_MUSIC]) music_start(), busy = snd.music.on, snd.delay = INT32_MAX;
        if (menu || paused) continue;
        if (snd.under != in) {
            in = snd.under;
            play_sound(in ? "ambient.underwater.enter" : "ambient.underwater.exit", C_AMBIENT, 1, 1, nullptr);
            if (in && !loop && (loop = play_sound("ambient.underwater.loop", C_AMBIENT, 1, 1, nullptr))) alSourcei(loop->src, AL_LOOPING, 1), snd.fade = 0;
        }
        float r = rand() / (RAND_MAX + 1.);
        for (int i = 0; in && i < LEN(deep); i++)
            if (r < deep[i].below) {
                play_sound(deep[i].name, C_AMBIENT, 1, 1, nullptr);
                break;
            }
        if (!loop) continue;
        snd.fade = MIN(snd.fade + (in ? 1 : -2), 40), loop->vol = CLAMP(snd.fade / 40.f, 0, 1);
        if (snd.fade < 0) alSourceStop(loop->src), loop->on = false, loop = nullptr;
    }
    music_tick();
    for (Voice *v = snd.v; v < snd.v + VOICES; v++) {
        if (!v->on || !atomic_load(&v->s->ready)) continue;
        Sample *s = v->s;
        if (s->pcm) {
            alGenBuffers(1, &s->buf);
            alBufferData(s->buf, s->ch == 2 ? AL_FORMAT_STEREO16 : AL_FORMAT_MONO16, s->pcm, s->frames * s->ch * 2, s->rate);
            free(s->pcm), s->pcm = nullptr;
        }
        int state;
        alSourcef(v->src, AL_GAIN, v->vol * snd.gain[v->cat]);
        if (!v->started) {
            v->started = true;
            alSourcei(v->src, AL_BUFFER, s->buf), alSourcePlay(v->src);
            continue;
        }
        alGetSourcei(v->src, AL_SOURCE_STATE, &state);
        if (state == AL_STOPPED || state == AL_INITIAL) alSourcei(v->src, AL_BUFFER, 0), v->on = false;
        else if (v->cat != C_UI && (state == AL_PAUSED) != paused) paused ? alSourcePause(v->src) : alSourcePlay(v->src);
    }
}

static void sound_data(void) {
    size_t len;
    index_keys(&snd.index, json(&snd.index.mem, data_get("assets/minecraft/sounds.json", &len)));
    snd.both = tag("combination_step_sound_blocks"), snd.inside = tag("inside_step_sound_blocks");
    char *all = strdup(BLOCK_SOUNDS), name[160][32] = {};
    int n = 0;
    snd.of = xalloc(nblk), snd.ns = 1;
    for (char *w = strtok(all, " "); w; w = strtok(nullptr, " ")) {
        char *star = strchr(w, '*');
        int times = star ? atoi(star + 1) : 1, k = 1;
        if (star) *star = 0;
        while (k < snd.ns && strcmp(name[k], w)) k++;
        if (*w == '-') k = 0;
        else if (k == snd.ns) {
            if (k == LEN(name)) die("too many block sound sets");
            snd.ns++, snprintf(name[k], sizeof name[k], "%s", w);
            Arena a = nullptr;
            const J *j = jar_json(&a, "data/minecraft/block_sound_set/%s.json", w);
            SoundSet *s = snd.set + k;
            if (!j) die("missing block sounds %s", w);
            for (int i = 0; i < 3; i++) {
                const J *e = jget(j, (const char *[]){"step_sound", "place_sound", "break_sound"}[i]);
                const char *id = !e ? "" : e->t == 's' ? e->s : js(e, "sound_id");
                snprintf((char *[]){s->step, s->put, s->broke}[i], sizeof s->step, "%s", *id ? id + 10 : "");
            }
            s->vol = jnum(j, "volume", 1), s->pitch = jnum(j, "pitch", 1);
            afree(&a);
        }
        while (times-- && n < nblk) snd.of[n++] = k;
    }
    free(all);
    if (n != nblk) die("block sounds cover %d of %d blocks", n, nblk);
}

static void sound_start(void) {
    sound_data();
    snd.dev = alcOpenDevice(nullptr), snd.ctx = snd.dev ? alcCreateContext(snd.dev, nullptr) : nullptr;
    if (!snd.ctx || !alcMakeContextCurrent(snd.ctx)) {
        fprintf(stderr, "whisker: no sound device, playing without sound\n");
        snd.ctx = nullptr;
        return;
    }
    alDistanceModel(AL_LINEAR_DISTANCE);
    for (int i = 0; i < VOICES; i++) alGenSources(1, &snd.v[i].src);
    alGenSources(1, &snd.music.src), alGenBuffers(QUEUE, snd.music.buf);
    alSourcei(snd.music.src, AL_SOURCE_RELATIVE, 1), alSourcef(snd.music.src, AL_ROLLOFF_FACTOR, 0);
    snd.delay = 100;
}

static void sound_stop(void) {
    if (!snd.ctx) return;
    while (atomic_load(&snd.music.busy) == 1) usleep(1000);
    alcMakeContextCurrent(nullptr), alcDestroyContext(snd.ctx), alcCloseDevice(snd.dev);
    snd.ctx = nullptr;
}

static void assets_load(void) {
    if (!jar_open()) die("no game files in %s yet: run whisker, sign in and press Play", home);
    data_init();
    blocks_init();
    free(texels);
    textures_init();
    models_init();
    items_init();
    hotbars_file(false);
    static Arena mem;
    if (!(day = jar_json(&mem, "data/minecraft/timeline/%s.json", "day"))) die("missing day timeline");
}

static void ui_begin(Frame *f, int w, int h, double dt) {
    *f = (Frame){.w = w, .h = h, .cross = -1, .back = -1};
    ui.w = w, ui.h = h, ui.n = 0, ui.t += dt, ui.spin = fmodf(ui.spin + dt * 2, 360), ui.alpha = 1;
    ui.s = MAX(MIN(w / 320, h / 240), 1);
    if (opt[O_SCALE]) ui.s = MIN((u32)ui.s, opt[O_SCALE]);
    ui.gw = (w + ui.s - 1) / ui.s, ui.gh = (h + ui.s - 1) / ui.s, ui.mx = floor(mx / ui.s), ui.my = floor(my / ui.s);
    ui.clip = (Clip){{0, 0, w, h}};
    memcpy(ui.m, (float[6]){ui.s, 0, 0, ui.s}, sizeof ui.m);
    icons.frame++, icons.nup = 0;
    if (icons.n != ui.s * 16) icons_reset(ui.s * 16);
}

static void draw_screen(Frame *f, int s) {
    switch (s) {
        case TITLE: return title_screen(f, ui.t);
        case PAUSE: return pause_screen(f);
        case OPTIONS: return options_screen(f);
        case VIDEO: if (rows_screen(f, "options.videoTitle", VIDEO_ROWS, LEN(VIDEO_ROWS))) back(); return;
        case SOUNDS: if (rows_screen(f, "options.sounds.title", SOUND_ROWS, LEN(SOUND_ROWS))) back(); return;
        case CONTROLS: if (rows_screen(f, "controls.title", CONTROL_ROWS, LEN(CONTROL_ROWS))) back(); return;
        case MOUSE: if (rows_screen(f, "options.mouse_settings.title", MOUSE_ROWS, LEN(MOUSE_ROWS))) back(); return;
        case WORLDS: return worlds_screen(f);
        case CREATE: return create_screen(f);
        case DELETE_WORLD: return delete_screen(f);
        case EDIT_WORLD: return edit_screen(f);
        case LOADING: if (loading_screen(f)) stack.n = 0; return;
        case INVENTORY: return inventory_screen();
    }
}

static void use_block(const Hit *h, const double *eye, const double *d) {
    Stack s = me.inv[me.sel];
    int id = s.n ? item[s.id].block : -1, p[3] = {h->p[0], h->p[1], h->p[2]};
    if (id < 0) return;
    if (!(blk[state_blk[h->st]].flags & F_REPL)) for (int i = 0; i < 3; i++) p[i] += FACING[h->dir][i];
    if (h->dir > UP) {
        const char *n = blk[id].name, *cut = strrchr(n, '_');
        for (int i = 0; i < nblk; i++)
            if (!strcmp(blk[i].name, strf("%.*swall_%s", cut ? (int)(cut + 1 - n) : 0, n, cut ? cut + 1 : n))) id = i;
    }
    int st = place_state(id, h, eye[1] + d[1] * h->t - h->p[1]), to[2][3] = {{p[0], p[1], p[2]}, {p[0], p[1] + 1, p[2]}}, put[2] = {st, st};
    bool bed = strstr(blk[id].name, "_bed"), pair = bed || with_prop(st, "half", "upper") != st;
    if (bed) {
        static const signed char step[4][2] = {{0, 1}, {-1, 0}, {0, -1}, {1, 0}};
        const signed char *v = step[(int)floorf(me.yaw / 90 + .5f) & 3];
        to[1][0] += v[0], to[1][1]--, to[1][2] += v[1];
        put[0] = with_prop(st, "part", "foot"), put[1] = with_prop(st, "part", "head");
    } else if (pair) put[1] = with_prop(st, "half", "upper");
    Box b = body_box();
    for (int i = 0; i <= pair; i++) {
        int was = get_block(to[i][0], to[i][1], to[i][2]);
        bool in = true;
        for (int k = 0; k < 3; k++) in &= to[i][k] < b.b[k] && to[i][k] + 1 > b.a[k];
        if (was < 0 || !(blk[state_blk[was]].flags & (F_AIR | F_REPL)) || (in && !(blk[state_blk[put[i]]].flags & F_NOCOL))) return;
    }
    for (int i = 0; i <= pair; i++) set_block(to[i][0], to[i][1], to[i][2], put[i]);
    sound_block(st, SND_PLACE, p);
}

static void destroy(const Hit *h) {
    int p[3] = {h->p[0], h->p[1], h->p[2]}, other = -1, q[3] = {p[0], p[1], p[2]};
    if (state_is(h->st, "half", "lower")) q[1]++, other = with_prop(h->st, "half", "upper");
    else if (state_is(h->st, "half", "upper")) q[1]--, other = with_prop(h->st, "half", "lower");
    else if (strstr(blk[state_blk[h->st]].name, "_bed"))
        for (int i = NORTH; i <= EAST; i++) {
            static const char *const face[] = {"", "", "north", "south", "west", "east"};
            bool foot = state_is(h->st, "part", "foot");
            if (!state_is(h->st, "facing", face[i])) continue;
            q[0] += FACING[i][0] * (foot ? 1 : -1), q[2] += FACING[i][2] * (foot ? 1 : -1);
            other = with_prop(h->st, "part", foot ? "head" : "foot");
        }
    if (other >= 0 && get_block(q[0], q[1], q[2]) == other) set_block(q[0], q[1], q[2], S_AIR);
    set_block(p[0], p[1], p[2], S_AIR);
    sound_block(h->st, SND_BREAK, p);
}

static void pick_block(int b) {
    int id = block_item(b), to = me.sel;
    if (id < 0) return;
    for (int i = 0; i < 9; i++) if (me.inv[i].n && me.inv[i].id == id) return (void)(me.sel = i);
    for (int i = 8; i >= 0; i--) if (!me.inv[(me.sel + i) % 9].n) to = (me.sel + i) % 9;
    me.inv[me.sel = to] = (Stack){id, 1};
}

static void png_save(const char *path, int w, int h, u8 *px) {
    png_image p = {.version = PNG_IMAGE_VERSION, .width = w, .height = h, .format = PNG_FORMAT_RGBA};
    for (int i = 0; i < w * h; i++) px[i * 4 + 3] = 255;
    if (!png_image_write_to_file(&p, path, 0, px, 0, nullptr)) fprintf(stderr, "whisker: cannot write %s\n", path);
}

static void world_frame(Frame *f, int top, double dt, double fps) {
    static double acc, busy, space, forward, saved;
    static bool debug, hide;
    bool on = top == GAME;
    double t = ui.t;
    grab(on && glfwGetWindowAttrib(win, GLFW_FOCUSED));
    if (on) {
        double k = opt[O_SENS] / 200. * .6 + .2, turn = k * k * k * 8 * .15;
        me.yaw += look_x * turn * (opt[O_INVX] ? -1 : 1), me.pitch = CLAMP(me.pitch + look_y * turn * (opt[O_INVY] ? -1 : 1), -90., 90.);
        look_x = look_y = 0;
        if (hit[GLFW_KEY_SPACE]) {
            if (t - space < .35) me.fly ^= true, space = -1;
            else space = t;
        }
        if (hit[GLFW_KEY_W]) me.sprint |= t - forward < .35, forward = t;
        if (hit[GLFW_KEY_F3]) debug ^= true;
        if (hit[GLFW_KEY_F1]) hide ^= true;
        if (hit[GLFW_KEY_F]) {
            Stack s = me.inv[40];
            me.inv[40] = me.inv[me.sel], me.inv[me.sel] = s;
        }
        for (int i = 0; i < 9; i++) {
            if (!hit[GLFW_KEY_1 + i]) continue;
            if (down[GLFW_KEY_C]) memcpy(inv.bar[i], me.inv, sizeof *inv.bar), hotbars_file(true), say(trs("inventory.hotbarSaved", "X", strf("%d", i + 1)));
            else if (down[GLFW_KEY_X]) memcpy(me.inv, inv.bar[i], sizeof *inv.bar);
            else me.sel = i;
        }
        me.sel = ((me.sel - (int)wheel) % 9 + 9) % 9;
    }
    if (on || top == INVENTORY) acc += dt * 20;
    spawn();
    for (; acc >= 1; acc--) {
        bool wet = me.wet;
        player_tick(!on ? (Input){} : (Input){down[GLFW_KEY_A] - down[GLFW_KEY_D], down[GLFW_KEY_W] - down[GLFW_KEY_S], down[GLFW_KEY_SPACE], down[GLFW_KEY_LEFT_SHIFT], down[GLFW_KEY_LEFT_CONTROL]});
        sound_step(wet);
    }
    double eye[3], d[3];
    Hit h;
    me.eye += ((me.sneak ? 1.27f : 1.62f) - me.eye) * (1 - expf(-dt * 14));
    me.fov += ((me.sprint ? 1.15f : 1) * (me.fly ? 1.1f : 1) - me.fov) * (1 - expf(-dt * 14));
    eye_at(acc, eye), look_dir(d);
    if (isnan(eye[1])) eye[1] = 100;
    bool aim = raycast(eye, d, 5, &h);
    if (on && aim) {
        if (mhit[0] || (mdown[0] && t - busy > .25)) busy = t, destroy(&h);
        else if (mhit[1] || (mdown[1] && t - busy > .2)) busy = t, use_block(&h, eye, d);
        else if (mhit[2]) pick_block(state_blk[h.st]);
    }
    world_drain();
    world_stream(floor(me.pos[0]), floor(me.pos[2]));
    if (top != LOADING) {
        camera(f, eye, me.yaw, me.pitch, MIN(opt[O_FOV] * me.fov, 150), me.time + acc);
        if (!hide) {
            if (aim) outline(f, &h, eye);
            hud(f, fps, debug);
        }
    }
    if (t - saved > 30) {
        saved = t, player_file(true);
        for (int i = 0; i < GRID * GRID; i++) chunk_save(world.s + i);
    }
    if (on && hit[GLFW_KEY_E]) show(INVENTORY), inv.held.n = 0;
    else if (on && (hit[GLFW_KEY_ESCAPE] || !glfwGetWindowAttrib(win, GLFW_FOCUSED))) show(PAUSE);
    sound_listen(eye);
}

static void play(void) {
    u32 api = opt[O_API];
    double last = now(), second = last, fps = 0;
    int frames = 0;
    srand((unsigned)time(nullptr));
    options_apply(O_FULL);
    sound_start();
    show(TITLE);
    while (!glfwWindowShouldClose(win)) {
        memset(hit, 0, sizeof hit), memset(mhit, 0, sizeof mhit), *typed = 0, wheel = 0;
        glfwPollEvents();
        double t = now(), dt = MIN(t - last, .25);
        Frame f;
        int w, h;
        last = t, frames++;
        if (t - second >= 1) fps = frames / (t - second), frames = 0, second = t;
        glfwGetFramebufferSize(win, &w, &h);
        if (!w || !h) {
            usleep(20000);
            continue;
        }
        if (hit[GLFW_KEY_F11]) opt[O_FULL] ^= 1, options_apply(O_FULL), options_save();
        ui_begin(&f, w, h, dt);
        int top = screen();
        if (world.open) world_frame(&f, top, dt, fps);
        draw_screen(&f, top);
        draw_tooltip();
        if (hit[GLFW_KEY_F2]) f.shot = xalloc(w * h * 4ul);
        present(&f, world.open ? me.time : (i64)(t * 20));
        sound_tick(world.open && top != GAME && top != INVENTORY && top != LOADING);
        if (f.shot) {
            char name[64];
            time_t c = time(nullptr);
            struct tm d;
            strftime(name, sizeof name, "%Y-%m-%d_%H.%M.%S.png", localtime_r(&c, &d));
            char *p = fmt("%s/screenshots/%s", home, name);
            mkdirs(p), png_save(p, w, h, f.shot), say(trs("screenshot.success", name, ""));
            free(p), free(f.shot);
        }
        if (leave_world) {
            player_file(true), playing.last = time(nullptr), save_write(&playing), world_close();
            leave_world = false, stack.n = 0, show(TITLE);
        }
        if (enter_world) {
            enter_world = false, stack.n = 0, show(LOADING);
            world_distance(opt[O_RD]), world_open(playing.dir, playing.seed), save_write(&playing), player_file(false), view.warm = false;
        }
        if (api != opt[O_API] && screen() != VIDEO) {
            api = opt[O_API], options_save();
            if (!gpu_start(api, true, false)) die("neither Vulkan 1.3 nor OpenGL 4.6 is available");
            world_remesh(), icons_reset(icons.n), options_apply(O_FULL);
        }
        double limit = 1. / (world.open ? opt[O_FPS] : 60), wait;
        if (world.open && opt[O_FPS] == 260) continue;
        while ((wait = t + limit - now()) > 0) usleep(wait > .001 ? (wait - .0005) * 1e6 : 0);
    }
    if (world.open) player_file(true), playing.last = time(nullptr), save_write(&playing), world_close();
    sound_stop();
}

static bool settle(int x, int z) {
    world_drain();
    world_stream(x, z);
    return !atomic_load(&world.flying) && !atomic_load(&world.done) && !world.nup;
}

static void shot(const char *path, int pref, i64 seed, const double *at, float yaw, float pitch, i64 time, int rd, const char *scene, double x, double y) {
    static const char *const names[] = {"world", "game", "title", "pause", "options", "video", "sounds", "controls", "mouse", "worlds", "create", "delete", "edit", "loading", "inventory"};
    enum { SW = 1280, SH = 720 };
    int s = 0;
    for (int i = 0; i < LEN(names); i++) if (!strcmp(names[i], scene)) s = i;
    bool menu = s && s != GAME && s != PAUSE && s != INVENTORY && s != LOADING;
    if (!gpu_start(pref, false, true)) die("that graphics API is not available");
    u8 *px = xalloc(SW * SH * 4);
    double eye[3] = {at[0], at[1], at[2]}, t = now();
    Frame f;
    if (menu) {
        mx = x, my = y;
        saves_load(), create_reset(), picked = nsaves ? 0 : -1, create_tab = rd % 3;
        if (s == DELETE_WORLD && !nsaves) die("no world to delete");
        show(s), ui.t = 9, ui.spin = yaw;
        for (int i = 0; i < 3; i++) ui_begin(&f, SW, SH, 0), f.shot = i == 2 ? px : nullptr, draw_screen(&f, s), draw_tooltip(), present(&f, 0);
    } else {
        world_distance(rd);
        world_open(strf("%lld", (long long)seed), seed);
        player_file(false);
        for (int i = 0; i < 9; i++) me.inv[i] = (Stack){item_find((const char *[]){"grass_block", "stone", "chest", "torch", "oak_stairs", "red_bed", "diamond_sword", "white_banner", "glass"}[i]), i == 1 ? 64 : 1};
        if (s >= PAUSE) show(s);
        for (int done = 0; done < 3;) {
            mhit[0] = s == INVENTORY && done == 1;
            done = settle(floor(at[0]), floor(at[2])) || s == LOADING ? done + 1 : 0;
            const Chunk *c = chunk_at((int)floor(at[0]) >> 4, (int)floor(at[2]) >> 4);
            if (isnan(eye[1]) && c) eye[1] = c->height[((int)floor(at[2]) & 15) << 4 | ((int)floor(at[0]) & 15)] + MINY + 1 + 1.62;
            ui_begin(&f, SW, SH, 0);
            f.shot = done == 3 ? px : nullptr;
            mx = x, my = y, ui.mx = floor(mx / ui.s), ui.my = floor(my / ui.s);
            view.warm = false;
            me.pos[0] = eye[0], me.pos[1] = eye[1] - 1.62, me.pos[2] = eye[2], me.yaw = yaw, me.pitch = pitch, me.time = time;
            if (s != LOADING) camera(&f, isnan(eye[1]) ? (double[3]){at[0], 100, at[2]} : eye, yaw, pitch, 70, time);
            double d[3];
            Hit h;
            look_dir(d);
            if (done && s != LOADING && raycast(eye, d, 5, &h)) outline(&f, &h, eye);
            if (s != LOADING) hud(&f, 0, !s);
            if (s >= PAUSE) draw_screen(&f, s), draw_tooltip();
            present(&f, time);
            if (!done) usleep(1000);
        }
        printf("%s: %d chunks ready in %.0f ms\n", gpu->name, (2 * rd + 1) * (2 * rd + 1), (now() - t) * 1e3);
        world_close();
    }
    png_save(path, SW, SH, px);
    free(px);
    gpu_stop();
}

static double cpu_time(void) {
    struct rusage r;
    getrusage(RUSAGE_SELF, &r);
    return r.ru_utime.tv_sec + r.ru_stime.tv_sec + (r.ru_utime.tv_usec + r.ru_stime.tv_usec) * 1e-6;
}

static void bench(int pref, int rd) {
    world_distance(rd);
    world_open("12345", 12345);
    player_file(false);
    if (!gpu_start(pref, false, true)) {
        printf("%s: not available\n", API[pref]);
        world_close();
        return;
    }
    opt[O_VSYNC] = 0;
    double t = now(), c = cpu_time(), eye[3] = {8, 110, 8}, worst = 0;
    int n = 0;
    while (!settle(8, 8)) {
        Frame f = {.w = 1920, .h = 1080, .cross = -1};
        camera(&f, eye, 0, 20, 70, 6000);
        present(&f, n++);
    }
    double load = now() - t, cores = (cpu_time() - c) / load;
    size_t quads = 0;
    for (int i = 0; i < GRID * GRID; i++) quads += world.s[i].nsolid + world.s[i].ntrans;
    t = now(), n = 0;
    for (double a = t, b; (b = now()) - t < 4; n++, a = b) {
        if (n > 5) worst = MAX(worst, b - a);
        Frame f = {.w = 1920, .h = 1080, .cross = -1};
        camera(&f, eye, (b - t) * 90, 20, 70, 6000);
        present(&f, n);
    }
    t = now() - t;
    struct rusage r;
    getrusage(RUSAGE_SELF, &r);
    int all = (2 * rd + 3) * (2 * rd + 3);
    printf("%-7s rd %d: %d chunks in %.0f ms (%.0f/s, %.1f of %ld cores), %zu quads, %.0f fps, worst frame %.1f ms, peak RAM %ld MB\n", gpu->name, rd, all, load * 1e3, all / load, cores, sysconf(_SC_NPROCESSORS_ONLN), quads, n / t, worst * 1e3, r.ru_maxrss / 1024);
    world_close();
    gpu_stop();
}

static int failed;
#define CHECK(c, ...) ((c) ? (void)printf("ok   " __VA_ARGS__) : (void)(failed++, printf("FAIL " __VA_ARGS__)), (void)puts(""))

static Chunk *made[81];
static u64 sums[81];

static u64 chunk_sum(const Chunk *c) {
    u64 h = 14695981039346656037ull;
    for (int i = 0; i < c->top * 256; i++) h = (h ^ (u64)chunk_get(c, i)) * 1099511628211ull;
    for (int i = 0; i < 256; i++) h = (h ^ c->biome[i]) * 1099511628211ull;
    return h;
}

static void make_one(int i, void *u) {
    Chunk *c = generate(i % 9 - 4, i / 9 - 4);
    if (u) made[i] = c;
    else {
        sums[i] = chunk_sum(c);
        chunk_drop(c);
    }
}

static Decor *decked[49];

static u64 decor_sum(const Decor *d) {
    u64 h = 14695981039346656037ull;
    for (int i = 0; i < d->from[9]; i++) h = (h ^ (d->e[i].at * 65536ull + d->e[i].st)) * 1099511628211ull;
    return h;
}

static void dress_one(int i, void *u) {
    Chunk *nb[9];
    for (int k = 0; k < 9; k++) nb[k] = made[(i / 7 + k / 3) * 9 + i % 7 + k % 3];
    Decor *d = decorate(nb);
    if (u) decked[i] = d;
    else {
        sums[i] = decor_sum(d);
        decor_drop(d);
    }
}

static void tests(void) {
    Arena a = nullptr;
    char js1[] = "{\"a\":[1,-2.5e1,true,null],\"b\":{\"c\":\"x\\u00e9\\n\"}}", bad[] = "{\"a\":[1,", deep[] = "[\"\\u12\"]";
    J *j = json(&a, js1);
    CHECK(j && jget(j, "a")->kid->next->n == -25 && !strcmp(js(jget(j, "b"), "c"), "x\303\251\n"), "json parses values and escapes");
    CHECK(!json(&a, bad) && !json(&a, deep), "json rejects truncated input");
    afree(&a);
    char ch[64], q[32];
    challenge("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk", ch);
    CHECK(!strcmp(ch, "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"), "sign-in PKCE matches RFC 7636");
    CHECK(query("GET /?code=a%2Fb&state=z HTTP/1.1", "code", q, sizeof q) && !strcmp(q, "a/b"), "sign-in callback is decoded");
    char *url = authorize_url("id", 1234, "c", "s");
    CHECK(!strncmp(url, "https://login.live.com/oauth20_authorize.srf?", 45), "sign-in only opens login.live.com");
    free(url);
    CHECK(legacy_int(0, 100) == 60 && legacy_int(42, 10) == 0, "legacy random matches java.util.Random");
    CHECK(nblk == 1311 && nstates == 37840 && S_STONE == 1 && ST("grass_block") == 9, "block table: %d blocks, %d states", nblk, nstates);
    int empty = 0;
    for (int i = 0; i < nstates; i++) empty += !state_get(i)->n && !strstr(blk[state_blk[i]].name, "wall");
    CHECK(!empty, "every state has a model");
    world_init(0), features_init(), tints_init();
    parallel(81, make_one, made);
    parallel(81, make_one, nullptr);
    int same = 0;
    u64 all = 0;
    for (int i = 0; i < 81; i++) same += chunk_sum(made[i]) == sums[i], all = all * 31 + sums[i];
    CHECK(same == 81 && all == 0x44d44bc47578d098, "terrain is identical across threads (%016lx)", all);
    int wrong = 0, dark = 0;
    for (int i = 0; i < 81; i++)
        for (int k = 0; k < 256; k++) wrong += chunk_get(made[i], k) != ST("bedrock"), dark += at(made[i], k & 15, made[i]->height[k] + MINY, k >> 4) == S_AIR;
    CHECK(!wrong && !dark, "bedrock floor and heightmaps hold");
    Chunk *nb[9];
    for (int i = 0; i < 9; i++) nb[i] = made[(3 + i / 3) * 9 + 3 + i % 3];
    Mesh *m = mesh_build(nb), *m2 = mesh_build(nb);
    CHECK(m->nsolid > 1000 && m->nsolid == m2->nsolid && !memcmp(m->v, m2->v, (m->nsolid + m->ntrans) * sizeof(Vtx)), "meshing is repeatable (%d quads)", (m->nsolid + m->ntrans) / 4);
    free(m->v), free(m), free(m2->v), free(m2);
    parallel(49, dress_one, decked);
    parallel(49, dress_one, nullptr);
    same = 0;
    for (int i = 0; i < 49; i++) same += decor_sum(decked[i]) == sums[i];
    CHECK(same == 49, "decoration is identical across threads");
    int seen[6] = {}, lost = 0;
    static const char *const what[] = {"coal_ore", "iron_ore", "deepslate_diamond_ore", "deepslate_redstone_ore", "copper_ore", "leaves"};
    for (int i = 0; i < 25; i++) {
        Decor *de[9];
        int x = i % 5 + 2, z = i / 5 + 2;
        for (int k = 0; k < 9; k++) de[k] = decked[(z + k / 3 - 2) * 7 + x + k % 3 - 2];
        Chunk *c = assemble(made[z * 9 + x], de);
        for (int k = 0; k < c->top * 256; k++) {
            int st = chunk_get(c, k);
            const Blk *b = blk + state_blk[st];
            for (int w = 0; w < 6; w++) seen[w] += w < 5 ? !strcmp(b->name, what[w]) : !!strstr(b->name, what[w]);
            lost += b->flags & F_LEAF && state_is(st, "distance", "7") && state_is(st, "persistent", "false");
        }
        chunk_drop(c);
    }
    CHECK(seen[0] && seen[1] && seen[2] && seen[3] && seen[4] && seen[5], "chunks have ores and trees (coal %d, iron %d, diamond %d, redstone %d, copper %d, leaves %d with %d detached; %d vanilla features missing)", seen[0], seen[1],
          seen[2], seen[3], seen[4], seen[5], lost, F.missing);
    for (int i = 0; i < 49; i++) decor_drop(decked[i]);
    for (int i = 0; i < 81; i++) chunk_drop(made[i]);
    int b1, b2;
    u32 p1, p2, p3;
    heap_take(100, &b1, &p1), heap_take(50, &b2, &p2), heap_give(b1, p1, 100), heap_take(60, &b1, &p3), heap_give(b1, p3, 60), heap_give(b2, p2, 50);
    CHECK(!p3 && heap[0].n == 1 && heap[0].f[0].n == BLOCK_QUADS, "mesh memory is reused and merged");
    memset(heap, 0, sizeof heap);
    char keep[512], dir[] = "/tmp/whisker-XXXXXX";
    memcpy(keep, home, sizeof keep);
    if (!mkdtemp(dir)) die("cannot create a test folder");
    snprintf(home, sizeof home, "%s", dir);
    world_distance(2), world_open("0", 0), player_file(false);
    while (!settle(8, 8)) world.seen = world.nup, world_uploaded();
    spawn();
    double floor_y = me.pos[1];
    me.pos[1] = me.old[1] += 3;
    for (int i = 0; i < 40; i++) player_tick((Input){});
    CHECK(me.ground && fabs(me.pos[1] - floor_y) < 1e-6, "player falls and lands");
    me.vel[1] = 0;
    double peak = me.pos[1];
    for (int i = 0; i < 12; i++) player_tick((Input){.jump = !i}), peak = MAX(peak, me.pos[1]);
    CHECK(fabs(peak - floor_y - 1.2522) < 1e-3, "jump peaks at 1.2522 blocks (%.4f)", peak - floor_y);
    int gx = floor(me.pos[0]), gy = floor_y - 1, gz = floor(me.pos[2]), was = get_block(gx, gy, gz);
    set_block(gx, gy + 9, gz, S_STONE), set_block(gx, gy, gz, S_AIR);
    CHECK(was != S_AIR && get_block(gx, gy, gz) == S_AIR && get_block(gx, gy + 9, gz) == S_STONE, "blocks can be broken and placed");
    world_close(), world_open("0", 0);
    while (!settle(gx, gz)) world.seen = world.nup, world_uploaded();
    CHECK(get_block(gx, gy, gz) == S_AIR && get_block(gx, gy + 9, gz) == S_STONE, "edits survive a reload");
    Slot *edited = slot(gx >> 4, gz >> 4);
    Flat *flat = chunk_flat(edited->c, HEIGHT);
    Chunk *again = chunk_pack(chunk_flat(edited->c, HEIGHT));
    same = 0;
    for (int k = 0; k < CELLS; k++) same += flat->b[k] == at(again, k & 15, (k >> 8) + MINY, k >> 4 & 15) && flat->b[k] == at(edited->c, k & 15, (k >> 8) + MINY, k >> 4 & 15);
    for (int k = 0; k < 4096; k++) flat->b[k] = k % 300, flat->b[4096 + k] = k % 256, flat->b[8192 + k] = k % 17, flat->b[12288 + k] = k % 16;
    flat->top = 63;
    Flat *mixed = xalloc(sizeof *mixed + CELLS * 2ul);
    memcpy(mixed, flat, sizeof *mixed + CELLS * 2ul);
    chunk_drop(again), again = chunk_pack(flat);
    for (int k = 0; k < 63 * 256; k++) same += mixed->b[k] == chunk_get(again, k);
    CHECK(same == CELLS + 63 * 256, "packed chunks keep every block");
    chunk_drop(again), free(mixed);
    world_close();
    Save old = {.name = "a / b", .seed = -5, .last = 1ll << 40};
    snprintf(old.dir, sizeof old.dir, "x"), save_write(&old), saves_load();
    CHECK(nsaves && !strcmp(saves[0].name, "a / b") && saves[0].seed == -5, "worlds are listed with their name and seed");
    save_delete(saves), saves_load();
    CHECK(nsaves == 1 && strcmp(saves[0].dir, "x"), "deleted worlds are gone");
    char *rm = fmt("%s/saves/0/0.0.chunk", dir);
    unlink(rm), *strrchr(rm, '/') = 0, rmdir(rm), *strrchr(rm, '/') = 0, rmdir(rm), rmdir(dir);
    free(rm);
    memcpy(home, keep, sizeof keep);
    sound_data();
    int heard = 0, silent = 0;
    for (int i = 1; i < snd.ns; i++)
        for (int k = 0; k < 3; k++) {
            Pick p;
            const char *e = k ? k == 1 ? snd.set[i].put : snd.set[i].broke : snd.set[i].step;
            if (!*e) continue;
            char *file = pick_sound(e, &p) ? data_get(strf("assets/minecraft/sounds/%s.ogg", p.name), &(size_t){}) : nullptr;
            file ? heard++ : silent++, free(file);
        }
    CHECK(heard && !silent, "every block sound has a file (%d events)", heard);
    static Stream music;
    snprintf(music.name, sizeof music.name, "random/click_stereo");
    CHECK(ogg_open(&music) && ogg_fill(&music, music.pcm, CHUNK) == 12204, "sounds decode to the right length");
    ov_clear(&music.vf), free(music.data);
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "", *base = getenv("WHISKER_HOME"), *data = getenv("XDG_DATA_HOME"), *user = getenv("HOME");
    if (base) snprintf(home, sizeof home, "%s", base);
    else if (data && *data == '/') snprintf(home, sizeof home, "%s/whisker", data);
    else snprintf(home, sizeof home, "%s/.local/share/whisker", user ? user : ".");
    bool test = !strcmp(mode, "--test"), draw = !strcmp(mode, "--shot"), perf = !strcmp(mode, "--bench"), game = !strcmp(mode, "--play");
    if (*mode && !test && !draw && !perf && !game) {
        puts("usage: whisker [--test | --bench [distance] | --shot out.png opengl|vulkan [seed x y z yaw pitch time distance screen]]");
        return 2;
    }
    signal(SIGPIPE, SIG_IGN);
    curl_global_init(CURL_GLOBAL_DEFAULT);
    pool.exit = thread_free;
    pool_start();
    if (!*mode) _exit(launcher());
    options_load();
#ifndef WHISKER_DEV
    const char *e = game ? session() : nullptr;
    if (e) die("%s", e);
#endif
    assets_load();
    if (test) tests();
    else if (!glfwInit()) die("cannot open a display");
    if (draw) {
        double at[3] = {argc > 5 ? atof(argv[5]) : 8.5, argc > 6 ? atof(argv[6]) : NAN, argc > 7 ? atof(argv[7]) : 8.5};
        if (argc < 4) die("--shot needs a file and a graphics API");
        shot(argv[2], !strcmp(argv[3], "vulkan") ? 2 : 1, argc > 4 ? atoll(argv[4]) : 0, at, argc > 8 ? atof(argv[8]) : 0, argc > 9 ? atof(argv[9]) : 15, argc > 10 ? atoll(argv[10]) : 6000, argc > 11 ? atoi(argv[11]) : 12, argc > 12 ? argv[12] : "world", argc > 13 ? atof(argv[13]) : -1, argc > 14 ? atof(argv[14]) : -1);
    }
    if (perf) for (int i = 1; i < 3; i++) bench(i, argc > 2 ? atoi(argv[2]) : 12);
    if (game) {
        if (!gpu_start(opt[O_API], true, false)) die("neither Vulkan 1.3 nor OpenGL 4.6 is available");
        play();
        gpu_stop();
    }
    if (!test) glfwTerminate();
    pool_stop();
    return failed != 0;
}
