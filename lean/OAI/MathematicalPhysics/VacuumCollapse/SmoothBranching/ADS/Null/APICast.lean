module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow

/-!
# Stability of the input conditions

Closure of the acceptable and tested states used in the critical estimates,
in particular under reflection in the wall.
We also include some operator facts on that reflection.

Interface `CastAPI` (assume that, not the smaller classes under `Cast`).
Use e.g. `Player.reflect` or `Player.mirror`
(for the projection).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Micro RM Years Action

variable [Request] [Design] [Scene]

namespace Cast

class Wall : Prop where
  deep : Deep (reflectRun .wall)
  motif {k : ℕ} {x : Hy RunField} (hx : Motif k x) : Motif k (reflectRun .wall x)
  mirror_motif {k : ℕ} {x : Hy RunField} (hx : Motif k x) : Motif k (testMirror x)
  bw {l p : Hy ℝ} {x : Hy RunField} (hx : Leak.Bw l p x) : Leak.Bw l p (reflectRun .wall x)
  mirror_bw {l p : Hy ℝ} {x : Hy RunField} (hx : Leak.Bw l p x) : Leak.Bw l p (testMirror x)

  reflect_mbd : MBd 1 1 (reflectRun .wall) 1
  reflect_inv (x : RunField) : reflectRun .wall (reflectRun .wall x) = x
  reflect_cbar (x : RunField) : cbar (reflectRun .wall x) = reflectRun .wall (cbar x)
  reflect_cbra {x y : RunField} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (reflectRun .wall x) y = cbra x (reflectRun .wall y)
  mirror_cbra {x y : RunField} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (testMirror x) y = cbra x (testMirror y)

class Admissible : Prop where
  zero : Acceptable 0
  add {x y : Hy RunField} (hx : Acceptable x) (hy : Acceptable y) :
    Acceptable (x + y)
  neg {x : Hy RunField} (hx : Acceptable x) : Acceptable (-x)
  sub {x y : Hy RunField} (hx : Acceptable x) (hy : Acceptable y) :
    Acceptable (x - y)
  smul {x : Hy RunField} (hx : Acceptable x) {a : Hy ℂ}
      (ha : ‖a‖ ≲[coarse] 1) :
    Acceptable (a • x)
  rsmul {x : Hy RunField} (hx : Acceptable x) {a : Hy ℝ}
      (ha : a ≲[coarse] 1) :
    Acceptable (a • x)
  congr {x y : Hy RunField} (hx : Acceptable x) (h : Ev (x = y)) :
    Acceptable y
  reflect {x : Hy RunField} (hx : Acceptable x) :
    Acceptable (reflectRun .wall x)
  mirror {x : Hy RunField} (hx : Acceptable x) :
    Acceptable (testMirror x)

class Players [Kit] : Prop where
  zero {i : HPane} : Player i 0
  add {i : HPane} {x y : Hy RunField} (hx : Player i x) (hy : Player i y) :
    Player i (x + y)
  neg {i : HPane} {x : Hy RunField} (hx : Player i x) : Player i (-x)
  sub {i : HPane} {x y : Hy RunField} (hx : Player i x) (hy : Player i y) :
    Player i (x - y)
  smul {i : HPane} {x : Hy RunField} (hx : Player i x) {a : Hy ℂ}
      (ha : ‖a‖ ≲[faint] 1) :
    Player i (a • x)
  rsmul {i : HPane} {x : Hy RunField} (hx : Player i x) {a : Hy ℝ}
      (ha : a ≲[faint] 1) :
    Player i (a • x)
  congr {i : HPane} {x y : Hy RunField} (hx : Player i x) (h : Ev (x = y)) :
    Player i y
  reflect {i : HPane} {x : Hy RunField} (hx : Player i x) :
    Player i (reflectRun .wall x)
  mirror {i : HPane} {x : Hy RunField} (hx : Player i x) :
    Player i (testMirror x)

class Tests [Kit] [Pace] : Prop where
  zero [Span] [GoodSpan] {i : HPane} : Tested i 0
  add [Span] {i : HPane} {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    Tested i (x + y)
  neg [Span] {i : HPane} {x : Hy RunField} (hx : Tested i x) : Tested i (-x)
  sub [Span] {i : HPane} {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    Tested i (x - y)
  smul [Span] {i : HPane} {x : Hy RunField} (hx : Tested i x) {a : Hy ℂ}
      (ha : ‖a‖ ≲[faint] 1) :
    Tested i (a • x)
  rsmul [Span] {i : HPane} {x : Hy RunField} (hx : Tested i x) {a : Hy ℝ}
      (ha : a ≲[faint] 1) :
    Tested i (a • x)
  congr [Span] {i : HPane} {x y : Hy RunField} (hx : Tested i x) (h : Ev (x = y)) :
    Tested i y
  reflect [Span] {i : HPane} {x : Hy RunField} (hx : Tested i x) :
    Tested i (reflectRun .wall x)
  mirror [Span] {i : HPane} {x : Hy RunField} (hx : Tested i x) :
    Tested i (testMirror x)

end Cast

class CastAPI [Kit] [Pace] : Prop where
  wall : Cast.Wall
  acceptable : Cast.Admissible
  players : Cast.Players
  tests : Cast.Tests

attribute [instance] CastAPI.wall CastAPI.acceptable CastAPI.players CastAPI.tests

namespace Acceptable
export Cast.Admissible (zero add neg sub smul rsmul congr reflect mirror)
end Acceptable

namespace Player
export Cast.Players (zero add neg sub smul rsmul congr reflect mirror)
end Player

namespace Tested
export Cast.Tests (zero add neg sub smul rsmul congr reflect mirror)
end Tested

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
