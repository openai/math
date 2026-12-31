module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Two types of experiments

`Mode.line` means paths affine in b. We will realize the pulse strength result
for these paths: at every angle the incoming energy has positive derivative.
`Mode.curve` allows bending the path; we will realize constant angular energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

inductive Mode
| line
| curve
deriving DecidableEq

namespace Mode

/-- Our two different prescriptions for the behavior of scalar energy
profiles at the center of an experiment. -/
def Slope (mode : Mode) (m : ℝ → ℝ) : Prop :=
  match mode with
  | line => ContDiff ℝ ∞ m ∧ ∀ b ∈ Icc (-2) 2, 0 < deriv m b
  | curve => ∃ c, m = fun _ => c

end Mode

namespace Pulse

abbrev Param := ℝ × (Fin 3 → ℝ)

/-- Compact domain for the (b,y) family; always used with a margin. -/
def params : Set Param :=
  Icc (-2) 2 ×ˢ Metric.closedBall 0 1

lemma isCompact_params : IsCompact params :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

lemma zero_mem_params : (0 : Param) ∈ params :=
  ⟨⟨by change (-2 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 2; norm_num⟩,
   Metric.mem_closedBall_self zero_le_one⟩

lemma convex_params : Convex ℝ params :=
  (convex_Icc _ _).prod (convex_closedBall _ _)

end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
