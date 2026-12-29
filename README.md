# Whisker

A native C23 Minecraft Java Edition 26.4.1 client for Linux. No JVM, and no Java code is ever run.
It is an early build: you can explore and build in generated overworld terrain, but most of the game is still missing. See [parity](#parity).

## Build

Needs GCC or Clang with C23, CMake, Ninja, glfw, curl, openssl, libdeflate, libpng and libsecret.
Vulkan also needs `vulkan-headers` and `shaderc`; without them the build has OpenGL only.

```bash
cmake -G Ninja -B build && ninja -C build
```

## Run

```bash
./build/whisker
```

The first start downloads the official 26.4.1 files from Mojang into `~/.local/share/whisker` and checks every SHA-1. Nothing of Mojang's is in this repository.

| Command | What it does |
| --- | --- |
| `whisker --fetch` | download and verify every file, then exit |
| `whisker --test` | self-tests |
| `whisker --bench 12` | benchmark each graphics API at a render distance |
| `whisker --shot out.png vulkan 0 8.5 95 40` | render one frame without a window: seed, x, y, z |

Controls: WASD, space, shift, ctrl to sprint, double space to fly, left click to break, right click to place, middle click to pick, E for blocks, F1 to hide the HUD, F3 for details.

**Graphics API** is in Options: Default, Prefer OpenGL or Prefer Vulkan. It switches when you press Done, with no restart. Default and Vulkan try Vulkan 1.3 first, OpenGL tries OpenGL 4.6 first, and each falls back to the other.

## Sign-in

Sign-in opens `login.live.com` in your browser and nowhere else. Whisker never sees your password, and keeps the refresh token in the system keyring.
It needs a Microsoft application ID with the redirect `http://localhost`, which Mojang must approve for Minecraft services:

```bash
cmake -G Ninja -B build -DWHISKER_CLIENT_ID=your-id
```

Singleplayer needs an account that owns the game. For development, `-DWHISKER_DEV=ON` lifts that for singleplayer only.

## Parity

Done and checked:

- [x] manifest, client and asset downloads: concurrent, SHA-1 checked, resumed, repaired, cached
- [x] all 1,311 blocks and 37,840 states with vanilla models and textures, checked against the 26.4.1 blockstate files
- [x] overworld shape, biomes, surface, aquifers, ore veins, caves and canyons (compared with 200 real 1.21.1 chunks: every biome and 99.96% of blocks agree by type)
- [x] walking, sprinting, sneaking, jumping, stepping, swimming and creative flight, from the vanilla constants
- [x] breaking and placing blocks, block picker, edits kept between sessions
- [x] Vulkan and OpenGL with live switching

Written but not verified against the real game or service:

- [ ] Microsoft, Xbox and Minecraft sign-in (needs an approved application ID)
- [ ] sky, fog, sun, moon, sunrise and day cycle
- [ ] smooth lighting, sky and block light, fluids
- [ ] terrain against a real 26.4.1 world

Partly done:

- [ ] placement rules: axis, facing, halves and slabs only; no doors, beds, connections or support checks
- [ ] collision uses the block models, which differ from vanilla shapes for some blocks
- [ ] clouds are flat, translucent faces are sorted by chunk only
- [ ] saves use Whisker's own format

Missing:

- [ ] trees, plants, ores, dungeons, icebergs, structures
- [ ] Nether and End
- [ ] multiplayer, skins, chat, commands
- [ ] Anvil world loading and saving
- [ ] mobs, items, entities, particles, block entities
- [ ] survival: health, hunger, inventory, crafting, tools, combat
- [ ] ticking: fluid flow, redstone, growth, random ticks
- [ ] sound, music, languages, resource packs, data packs
- [ ] weather, stars, held item, player model
- [ ] key binding, controller, accessibility and most other options
