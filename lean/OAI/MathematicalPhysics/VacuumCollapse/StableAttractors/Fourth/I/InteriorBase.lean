module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialShape

/-!
# Interior jobs and scales

Three problems: nominal (including slot injection), and the rough a priori bounds
for the reduced and constraint equations. The same strategy using local tests
works for all three, at differing derivative orders. The unknowns are band-limited
all-axis histories with an exponential growth rate. We'll have exact
solvability in powers with prefix uniqueness (for nominal, targeting rate zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Ep (K Weight)

/-- Nominal job uses root derivatives and all the slots.
`red`, `c`: rough jobs (100 derivatives; reduced resp. constraint). -/
inductive Job
  | nominal | red | c
  deriving DecidableEq

namespace Job

def rough : Job → Bool
  | .nominal => false
  | .red | .c => true

/-- Shape of local equation. -/
abbrev shape : Job → Shape
  | .nominal | .red => .red
  | .c => .c

abbrev Idx (j : Job) := j.shape.Idx

variable (j : Job)

/-- Growth rates considered: finite nonnegative, and for rough reduced
high enough (according to threshold A). -/
structure Rate (γ : ℋ ℝ) (A : ℝ) : Prop extends Weight γ where
  high : j = red → Ev (A ≤ γ)

variable [Epoch]

/-- Accounting order. -/
def order : Job → ℕ
  | .nominal => Ep.root
  | .red | .c => 100

/-- Price available for incidental losses in local tests at cap x.
Wide toll even for small caps; narrow cheap toll for rough only. -/
def Toll (x fee : ℝ) : Prop :=
  (x ≤ Epoch.big 700000 ∧ 0.000001 * Ep.b ≤ fee) ∨
  (j.rough ∧ x ≤ 1.5 * Ep.eps0 ∧ 0.00000001 ≤ fee)

end Job

variable [Epoch]

/-- A slow cap allowed for residuals. -/
@[price_unfold] def slowCut : ℝ := Ep.a * Epoch.tiny 68000000

/-- State view: wedge with growth weight. -/
def wedS (a γ : ℋ ℝ) := (Ep.stateV (Ep.wedgeV a)).growth γ

/-- State view: full cylinder with growth weight. -/
def fullS (a γ : ℋ ℝ) := (Ep.stateV (Ep.workV a)).growth γ

lemma wedS.zero (a : ℋ ℝ) : wedS a 0 = Ep.stateV (Ep.wedgeV a) := by
  change Ep.SView.mk (wed a 0) (Ep.streamV 0) (Ep.streamV 0) = _
  rw [wed.zero, Ep.streamV.zero]
  rfl

lemma fullS.zero (a : ℋ ℝ) : fullS a 0 = Ep.stateV (Ep.workV a) := by
  change Ep.SView.mk (full a 0) (Ep.streamV 0) (Ep.streamV 0) = _
  rw [full.zero, Ep.streamV.zero]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
