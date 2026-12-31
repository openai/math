module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
@[expose] public section

open Graph Graph.HJ Set

/-- A positional estimate for causal paths in E ending at fold near
a target angle (squared angular discrepancy O(height)).
After enough blocks, the path closely shadows the corresponding
generator at every seam. -/
def Shadow (ge : V 4 → Mat 4 4) (G : Horizon) (T : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ C : ℝ, ∃ D : ℝ, ∀ (q p z : V 4) (n : ℕ) (a : V 3), rad a = 1 →
    (Lor.ofSlice ge).Causal (chamber (Iic 0)) q p →
    D ≤ p 0 - q 0 → p 0 = seam T n →
    (Lor.ofSlice ge).Causal (chamber (Iic 0)) p z →
    z 0 = 0 → G.gap z ≤ 0 →
    dist (angle (sp z)) a ^ 2 ≤ C * -G.gap z →
    dist (sp p) (sp (G.cyl (seam T n, a))) ≤ ε

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
