module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow

/-!
# Blocks of the interaction

See ADS Xflat. We keep the critical trilinear and exchange terms
separate from the easier terms (quartic vertex, or a cubic with
correction(s) other than an exchange). This file gives conventions
including the localization of these critical terms, per exchange
frequency and tile.

* A: trilinear compensation — the raw cubic with one low input
  versus the correction tested through the Hessian
* B: cubic on one correction and two ordinary inputs
* C: two corrections through the Hessian

Each event takes an ordered pair of high inputs. A vote on dyads is
used for A, to choose the low input.

Normalization:

* `cube` uses three times the cubic (localized).
* A sums also over cyclic permutations, to match the polarized
  cubic after the change (see `Years.gThree`).
* B and C have an additional factor of two in `Years.gFour`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Micro RM Years Action

/-- Vote for the first dyad as minimum, with ties shared. -/
def vote (k p q : ℝ) : ℝ :=
  if k ≤ p ∧ k ≤ q then
    (1 + (if k = p then 1 else 0) + (if k = q then 1 else 0))⁻¹
  else 0

/-- Pointwise magnitude for products at frequency `k`. -/
def fieldMag [RawKit] [Period] (k : ℝ) (v : RawField) (y : ESU) : ℝ :=
  ‖toFn v y‖ + ‖realizePhase v y‖ + k * ‖toFn (projectConn v) y‖

variable [Request] [Design]

section

variable [Moment] [Horizon] [KitPt] [StagePt] [TieSym] [RawKit]

def band (p : ℝ) (x : RunField) : RawField :=
  cutTop p (injectPair x)

def Event.correction (e : Event) (p q : ℝ) (x y : RunField) : RawField :=
  if e.k ∈ dyads ∧ p ∈ dyads ∧ q ∈ dyads then
    e.turnRaw (tieBlock e.tile e.k p q (e.turnRaw (injectPair x)) (e.turnRaw (injectPair y)))
  else 0

/-- Optional trimming factor to use the smoothed wall sign. -/
def trimming (trim : Bool) (k : ℝ) (y : ESU) : ℝ :=
  if trim then Real.smoothTransition (2 * |ESU.z y| / hWall k - 1) else 1

def Event.tri (e : Event) (trim : Bool) (v w x : RawField) : ℂ :=
  hintegral cylVol fun y =>
    (e.weight y * trimming trim e.k y) •
      triAt y (realizePhase v y) (realizePhase w y) (realizePhase x y)

def Event.cube (e : Event) (trim : Bool) (v w x : RawField) : ℂ :=
  triShuffle (e.tri trim) v w x / 2

def blockA (e : Event) (p q : ℝ) (trim : Bool) (x y z : RunField) : ℂ :=
  vote e.k p q • e.cube trim (band e.k x) (band p y) (band q z) +
    cbra (e.correction p q y z) (opK (injectPair x))

def blockB (e : Event) (p q : ℝ) (f : Event) (r s : ℝ) (trim : Bool)
    (x y z t : RunField) : ℂ :=
  e.cube trim (f.correction r s z t) (band p x) (band q y)

def blockC (e : Event) (p q : ℝ) (f : Event) (r s : ℝ)
    (x y z t : RunField) : ℂ :=
  cbra (f.correction r s z t) (opK (e.correction p q x y))

end

attribute [irreducible] Event.cube Event.correction

/-! ## Hypotheses -/

variable [Scene] [Pace] [Span]

structure Playing [Mosaic] (i : HPane) (e : Hy Event) : Prop where
  band : Ev (e.k ∈ allBands)
  tile : Ev (e.tile ∈ tiles e.k)
  factor : Ev (e.tile.factor tT ≠ 0)
  halo : arc (mark i) e.center.1 ≲ d ^ (-2 : ℝ)

/-- A slot with one of the two smallness conditions (soft or dispersed). -/
structure Lively [Kit] [Front.RakeData] (i : HPane) (x : Hy RunField) : Prop
    extends Tested i x where
  either : Confined lam (N ^ (2 * zed)) x ∨
    (Dispersed i (wavePart x) ∧ Ev (ellPart x = 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
