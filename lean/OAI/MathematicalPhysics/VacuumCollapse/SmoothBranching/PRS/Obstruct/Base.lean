module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Removability test in the independent project

Simple local criterion: a coordinate singularity would pass this test
for a $C^2$ regular metric and $C^2$ local pullback taking the puncture
to a regular point. No injectivity or onto requirement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct

set_option autoImplicit false
@[expose] public section

open Filter
open scoped Matrix.Norms.Elementwise Topology

/-- Even local pullback via a map taking the puncture to a regular point. -/
def Removable (g : V 4 → Mat 4 4) : Prop :=
  ∃ (F : V 4 → V 4) (p : V 4) (h : V 4 → Mat 4 4),
    ContDiffAt ℝ 2 h p ∧ (∀ᶠ y in 𝓝 p, Lorentz (h y)) ∧
    Tendsto F (𝓝[≠] 0) (𝓝 p) ∧
    ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 2 F x ∧ g x = Coord.pullback F h x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct
