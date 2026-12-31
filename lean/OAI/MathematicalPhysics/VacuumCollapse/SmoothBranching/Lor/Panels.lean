module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Smooth panels

See Theorem C (“smooth portions of the horizon”),
and likewise Theorem A(3) (off one generator). The local formulation suffices,
for instance, as input geometry for branching constructions not requiring
a global smooth defining function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
@[expose] public section

open scoped ContDiff Matrix

variable {N : Mfd 4}

/-- `H` consists of smooth null panels, with `M` on the past side.

Used when the metric is smooth near `H` in an extension and `H` coincides
locally with the frontier of `M`. Around each point there is a smooth defining
function f whose gradient at every panel point in that patch is nonzero,
null and past-directed. Thus observers cross transversely towards {f > 0}. -/
def Panels (g : Lor N) (M H : Set N) : Prop :=
  ∀ x ∈ H, ∃ (f : N → ℝ) (U : Set N), IsOpen U ∧ x ∈ U ∧ CdOn N line ∞ f U ∧
    ∀ y ∈ U, (y ∈ M ↔ f y < 0) ∧ (y ∈ H ↔ f y = 0) ∧
      (f y = 0 → ∃ k : V 4, k ≠ 0 ∧ g.causal y k ∧ bil (g.mat y) k k = 0 ∧
        jac N line f y 0 = -(g.mat y *ᵥ k))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
