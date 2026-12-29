# Whisker

A native C23 Minecraft Java Edition 26.4.1 client for Linux. No JVM, and no Java code is ever run.
It is an early build: a launcher, the vanilla menus, and creative building in generated overworld terrain with ores and trees. Most of the game is still missing. See [parity](#parity).

## Build

Needs GCC or Clang with C23, CMake, Ninja, glfw, gtk4, curl, openssl, libdeflate, libpng, libsecret, openal and vorbisfile.
Vulkan also needs `vulkan-headers` and `shaderc`; without them the build has OpenGL only.

```bash
cmake -G Ninja -B build && ninja -C build
```

## Run

```bash
./build/whisker
```

This opens the launcher. Sign in, then press Play: it downloads the official 26.4.1 files from Mojang into `~/.local/share/whisker`, checks every SHA-1 and starts the game. Nothing is downloaded before you sign in, and nothing of Mojang's is in this repository.

| Command | What it does |
| --- | --- |
| `whisker --test` | self-tests |
| `whisker --bench 12` | benchmark each graphics API at a render distance |
| `whisker --shot out.png vulkan 0 8.5 95 40` | render one frame without a window: seed, x, y, z |

Controls: WASD, space, shift, ctrl to sprint, double space to fly, left click to break, right click to place, middle click to pick, 1-9 or the wheel for the hotbar, E for the inventory, Esc for the menu, F1 to hide the HUD, F2 for a screenshot, F3 for details, F11 for fullscreen.

**Graphics API** is in Options, Video Settings: Default, Prefer OpenGL or Prefer Vulkan. It switches when you press Done, with no restart. Default and Vulkan try Vulkan 1.3 first, OpenGL tries OpenGL 4.6 first, and each falls back to the other.

## Memory

RAM used by the whole process on a Ryzen 7 8700F and RTX 5060. About 160 MB of the OpenGL figure is the graphics driver.

| Render distance 12 | Loading, peak | Settled |
| --- | --- | --- |
| OpenGL | 547 MB | 324 MB |
| Vulkan | 680 MB | 404 MB |

The Vulkan figures were taken in a process that had already run OpenGL.

## Sign-in

Sign-in opens `login.live.com` in your browser and nowhere else. Whisker never sees your password, and keeps the refresh token in the system keyring.
It needs a Microsoft application ID with the redirect `http://localhost`, which Mojang must approve for Minecraft services:

```bash
cmake -G Ninja -B build -DWHISKER_CLIENT_ID=your-id
```

Playing needs an account that owns the game. For development, `-DWHISKER_DEV=ON` lets `whisker --play` start without one, using files that are already there.

## Parity

Done and checked:

- [x] manifest, client and asset downloads: concurrent, SHA-1 checked, resumed, repaired, cached
- [x] all 1,311 blocks and 37,840 states with vanilla models and textures, checked against the 26.4.1 blockstate files
- [x] overworld shape, biomes, surface, aquifers, ore veins, caves and canyons (compared with 200 real 1.21.1 chunks: every biome and 99.96% of blocks agree by type)
- [x] walking, sprinting, sneaking, jumping, stepping, swimming and creative flight, from the vanilla constants
- [x] breaking and placing blocks, edits kept between sessions
- [x] Vulkan and OpenGL with live switching

Built from the vanilla files and code and checked by eye, but not side by side with the running game:

- [x] title screen with panorama and splash, pause, options, world list, create, edit and delete world
- [x] HUD, F3, creative inventory with its tabs, search and saved hotbars
- [x] block, step, interface and underwater sounds, menu and game music

Written but not verified against the real game or service:

- [ ] Microsoft, Xbox and Minecraft sign-in (needs an approved application ID)
- [ ] sky, fog, sun, moon, sunrise and day cycle
- [ ] smooth lighting, sky and block light, fluids
- [ ] terrain, ores, trees, plants, lakes, geodes and dripstone against a real 26.4.1 world
- [ ] world spawn position

Partly done:

- [ ] placement rules: axis, facing, halves and slabs only; no doors, beds, connections or support checks
- [ ] collision uses the block models, which differ from vanilla shapes for some blocks
- [ ] clouds are flat, translucent faces are sorted by chunk only
- [ ] saves use Whisker's own format
- [ ] options for features that do not exist yet are greyed out

Missing:

- [ ] structures, dungeons, fossils, icebergs, blue ice, coral, large dripstone, sculk patches
- [ ] Nether and End
- [ ] multiplayer, skins, chat, commands
- [ ] Anvil world loading and saving
- [ ] mobs, dropped items, entities, particles, chests and other block entities in the world
- [ ] survival: health, hunger, crafting, tools, combat
- [ ] potion, enchanted book, painting and instrument variants, enchantment glint, animated icons
- [ ] ticking: fluid flow, redstone, growth, random ticks
- [ ] biome ambience, languages other than English, resource packs, data packs
- [ ] weather, stars, held item, player model
- [ ] key binding, controller, accessibility and most other options
