module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XStitchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Pair

/-!
# Exterior trial and channel interface

Choice of the root pair (giving admissibility conditions for all trials)
and of the finishing seal.

Definitions needed to specify the exterior tapes (`Screen`):
which trial hosts to run them on, and how to measure progress along them.
See `Bedrock` and `Channel` for the estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Ribbon Cyl Set Filter Topology

/-! ## Trial hosts -/

section
variable [Epoch]

/-- Trial starting pair requirements. -/
structure Footing (u : ℋ Duo) : Prop where
  anchor : Ev (Cocycle Δ u)
  collar : Stitched (u .inner)
  band (s : Side) : (View.all H _).Band 0 (0.1 * hostX) 0 (u s)
  near (s : Side) :
    (View.of H (tube 1)).Low cuffOrder (-0.1) (u s - station.g s)

/-- Finishing clip requirements. -/
structure Seal (F : Ten ℝ → Ten ℝ) : Prop extends Clip F where
  fits (s : Side) (x : X 4) : x ∈ tube 1 → x 0 ∈ Icc 0 Δ →
    F =ᶠ[𝓝 (flatStation.g s x)] id

def rootPair : ℋ Duo :=
  let u : Cur → Duo := Classical.epsilon fun u => Footing (u inferInstance)
  u inferInstance

def sealMap : Ten ℝ → Ten ℝ := Classical.epsilon Seal

/-- Smooth torus host obtained by finishing a trial, changing the raw
fields negligibly on the cylinders. -/
def mellow (w : Trial) : ℋ Duo := glazed sealMap w.g

def first : Trial := ⟨0.1 * hostX, rootPair⟩

/-- Admissible slow pairs. Same requirements as Driver eligibility,
with our specific root. Restated to start work before having
the rest of the Driver in hand. -/
structure TrialOK (T : ℋ ℝ) (w : Trial) : Prop where
  period : Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ)
  budget : w.slope ∈ Icc (0.1 * hostX) σX
  cocycle : Ev (Cocycle T w.g)
  late : Ev (Late .inner 1 (w.g - rootPair))
  change (s : Side) : (View.all H _).Band 0 w.slope (-0.04) (w.g s - rootPair s)

end

/-! ## Navigation -/

/-- Weak order on levels or times. -/
def Ahead (x y : ℋ ℝ) : Prop := Ev (x ≤ y) ∨ Fleck x y

/-- Positive separation at least inverse subpower. -/
def Gap (x y : ℋ ℝ) : Prop := ¬ Ahead y x

def toMaster : Side → X 4 → X 4
  | .inner => id
  | .outer => cross .outer

/-- Validity for chart to master. -/
def maps : Side → X 4 → Prop
  | .inner, _ => True
  | .outer, x => 0 < rad x ∧ rad x < 1.5

variable [Epoch]

/-- Cylinder with a mild entrance requirement in the inner chart. -/
def quay [Cur] : Side → Set (X 4)
  | .inner => {x ∈ tube 1 | 0.2 ≤ startX .inner x}
  | .outer => tube 1

section
variable [Cur]

/-- Full extended tape time, starting as for the uncut interior (U)
construction but ending later. -/
def spanX (l : Kit.Lens) : Set ℝ := Icc (album l).s.lo (xAlbum l).hi

/-- Level along the ruling as function of mixed timestamp. -/
def levelAt (s : Side) (l : Kit.Lens) (t : ℝ) := gate s ((rail l).line t)

end

/-- A mixed timestamp. -/
structure Tick (l : ℋ Kit.Lens) (t : ℋ ℝ) : Prop where
  ok : Ev l.Ok
  span : Ev (t ∈ spanX l)

/-- A cut: gate level attained, up to power-small differences.
Comparison lemmas do not depend on which cut is used for a level. -/
structure Cut (s : Side) (l : ℋ Kit.Lens) (a t : ℋ ℝ) : Prop extends Tick l t where
  range : Ev (a ∈ Icc 0.17 40)
  near : Fleck a (levelAt s l t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
