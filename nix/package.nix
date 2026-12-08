# This fork built as a single Lean toolchain package, laid out the way elan
# expects (bin/{lean,lake,leanc,clang}, lib/lean/...).
#
# Adapted from nixpkgs' pkgs/by-name/le/lean4/package.nix: `src` and `version`
# are parameters (the flake passes `self`), and `clang` is symlinked into
# bin/ so `lake build` finds a C compiler under `elan run` (Lake resolves it as
# <sysroot>/bin/clang, and `elan run` does not add the toolchain bin/ to PATH).
{
  lib,
  stdenv,
  cmake,
  cctools,
  fetchFromGitHub,
  git,
  gmp,
  cadical,
  clang,
  leangz,
  rustPlatform,
  makeWrapper,
  pkg-config,
  libuv,
  openssl,
  perl,

  src,
  version,
  githash ? version,
  elanName ? "lean-${version}",
  enableMimalloc ? true,
}:

let
  # Lean links libcadical.a into its own libraries, so it needs the flags upstream's
  # cadical ExternalProject uses; all of CADICAL{,_LIB,_INCLUDE_DIR} must be passed
  # or CMake falls back to fetching cadical.
  cadical' = (cadical.override { version = "2.1.3"; }).overrideAttrs (old: {
    env = old.env // {
      NIX_CFLAGS_COMPILE = "-fPIC -fvisibility=hidden";
    };
    doCheck = false;
  });

  # nixpkgs' leangz lags behind the `LEANTAR_VERSION` in `CMakeLists.txt`.
  leangz' = leangz.overrideAttrs (
    final: _old: {
      version = "0.1.20";
      src = fetchFromGitHub {
        owner = "digama0";
        repo = "leangz";
        tag = "v${final.version}";
        hash = "sha256-EDei1ykLtjj8Qd9soL2p0h8lL+wQOgi5vQGWDbf1NK4=";
      };
      cargoDeps = rustPlatform.fetchCargoVendor {
        inherit (final) pname version src;
        hash = "sha256-h0cbvqmX5p0/Me6kPKpcuMUcVivII2n4Z0D/DNyAVDI=";
      };
    }
  );
in
stdenv.mkDerivation (finalAttrs: {
  pname = "lean4-toolchain";
  inherit src version;

  # Vendored to match the version Lean expects exactly (perf-sensitive).
  mimalloc-src = fetchFromGitHub {
    owner = "microsoft";
    repo = "mimalloc";
    tag = "v3.4.5";
    hash = "sha256-vNVZw2YsDkf0GcdFTNb/fXMQLQYvoc8P425LupPShpo=";
  };

  patches = [ ./mimalloc.patch ];

  postPatch =
    let
      pattern = "\${LEAN_BINARY_DIR}/../mimalloc/src/mimalloc";
    in
    ''
      substituteInPlace src/CMakeLists.txt \
        --replace-fail 'set(GIT_SHA1 "")' 'set(GIT_SHA1 "${githash}")'

      # Expects sourceRoot to be a git repository.
      rm -rf src/lake/examples/git/
    ''
    + lib.optionalString enableMimalloc ''
      substituteInPlace CMakeLists.txt \
        --replace-fail 'MIMALLOC-SRC' '${finalAttrs.mimalloc-src}'
      for file in stage0/src/CMakeLists.txt stage0/src/runtime/CMakeLists.txt src/CMakeLists.txt src/runtime/CMakeLists.txt; do
        substituteInPlace "$file" \
          --replace-fail '${pattern}' '${finalAttrs.mimalloc-src}'
      done
    '';

  preConfigure = ''
    patchShebangs stage0/src/bin/ src/bin/
  '';

  nativeBuildInputs = [
    cmake
    pkg-config
    makeWrapper
    leangz' # provides leantar
    # CMake resolves ExternalProject git downloads at configure time (lean4lean etc., never built).
    git
  ]
  ++ lib.optionals stdenv.hostPlatform.isDarwin [ cctools.libtool ];

  buildInputs = [
    gmp
    libuv
    openssl
    cadical'
  ];

  cmakeFlags = [
    "-DUSE_GITHASH=OFF"
    "-DINSTALL_LICENSE=OFF"
    "-DINSTALL_CADICAL=OFF"
    "-DCADICAL=${lib.getExe cadical'}"
    "-DCADICAL_LIB=${lib.getLib cadical'}/lib/libcadical.a"
    "-DCADICAL_INCLUDE_DIR=${lib.getDev cadical'}/include"
    "-DUSE_MIMALLOC=${if enableMimalloc then "ON" else "OFF"}"
  ];

  # Upstream ships stage2 in releases. On a release branch stage0 lags behind src, so the
  # stage1 library is elaborated by an older compiler and differs from the official one.
  buildFlags = [ "stage2" ];
  installPhase = ''
    runHook preInstall
    make -C stage2 install
    runHook postInstall
  '';

  doCheck = false;
  nativeCheckInputs = [
    git
    perl
  ];

  postInstall = ''
    wrapProgram $out/bin/lean --prefix PATH : ${cadical'}/bin
    ln -s ${lib.getExe' clang "clang"} $out/bin/clang
  '';

  passthru = { inherit elanName; };

  meta = {
    description = "Lean 4 (semantic-highlighting fork) as an elan toolchain";
    homepage = "https://github.com/leanprover/lean4";
    license = lib.licenses.asl20;
    platforms = lib.platforms.unix;
    mainProgram = "lean";
  };
})
