module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-! Kretschmann scalar bounds in conformal coordinates. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
public section

open SmoothBranching
open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

class KBoundAPI : Prop where
  K_smul (g : V 4 → Mat 4 4) (z : V 4) {c : ℝ} (hc : c ≠ 0) :
    Coord.K (c • g) z = c⁻¹ ^ 2 * Coord.K g z
  K_pullback {g : V 4 → Mat 4 4} {f : V 4 → V 4} {z : V 4}
    (hg : Coord.IsMetricAt 2 g (f z)) (hf : ContDiffAt ℝ 3 f z) (hr : (jacmat f z).det ≠ 0) :
    Coord.K (Coord.pullback f g) z = Coord.K g (f z)
  K_bound (M : ℝ) : ∃ C : ℝ, ∀ {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4},
    Coord.IsMetricAt 2 g z → ContDiffAt ℝ 2 Ω z → 0 < Ω z →
    ‖g z‖ ≤ M → ‖(g z)⁻¹‖ ≤ M →
    Ω z * ‖fderiv ℝ g z‖ ≤ M → (Ω z)^2 * ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M →
    ‖fderiv ℝ Ω z‖ ≤ M → Ω z * ‖fderiv ℝ (fderiv ℝ Ω) z‖ ≤ M →
    |Coord.K (fun y => ((Ω y)^2)⁻¹ • g y) z| ≤ C

export KBoundAPI (K_smul K_pullback K_bound)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
