module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Input chart for extracting AP fields starting at scri

Here `h` is the conformal metric, `d` the rescaled Weyl tensor, in the
Cartesian AP chart. Signature −+++. Advanced coordinate v,
lapse one, conformal factor w=x(z), physical metric h/w². The round
normalization is used at past null infinity w=0. An additional
trace-free gauge on the radial derivative of the screen metric is not
required for the extraction; we leave it to users where needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace AP
open SmoothBranching SmoothBranching.Extensions
open Kerr (polar x ang)
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

structure BondiChart where
  h : V 4 → Mat 4 4
  d : V 4 → T4 4

namespace BondiChart

variable (b : BondiChart)

/-- Requirements at a point of the chart. The last two fields
record affine-gauge identities; we include them so users establishing the
chart and needing these identities separately can supply them just once. -/
structure GoodAt (z : V 4) : Prop where
  lt : x z < 2
  metric : Coord.IsMetricAt 6 b.h z
  cd : ContDiffAt ℝ 3 b.d z
  cross : ∀ ξ, bil (b.h z) (depthVec z) ξ = -ξ 0
  ricci : 0 < x z → Coord.ricci (fun q => (x q)⁻¹ ^ 2 • b.h q) z = 0
  weyl : 0 < x z → Coord.weyl b.h z = x z • b.d z
  round : x z = 0 → ∀ ξ η, bil (b.h z) ξ η =
    -(ξ 0 * fderiv ℝ x z η + η 0 * fderiv ℝ x z ξ) +
    (fderiv ℝ ang z ξ) ⬝ᵥ (fderiv ℝ ang z η)
  hessian : x z = 0 → Coord.hessian b.h x z = 0
  affine : Coord.christApply b.h z (depthVec z) (depthVec z) = 0
  radial : bil (Coord.schouten b.h z) (depthVec z) (depthVec z) = 0

end BondiChart

-- Smoothness helper used with the d field (as in Cap.cd_pull4).

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.cd_pull4 {k : ℕ∞ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {d : E → T4 4} {A : E → Mat 4 4}
    (hd : ContDiffAt ℝ k d p) (hA : ContDiffAt ℝ k A p) :
    ContDiffAt ℝ k (fun q => pull4 (d q) (A q)) p := by
  simp only [pull4, eval4, contDiffAt_pi] at hd ⊢
  intro i j a b
  iterate 4 apply ContDiffAt.sum; intro _ _
  exact ((((hd _ _ _ _).mul (hA.matrix_elem _ _)).mul (hA.matrix_elem _ _)).mul
    (hA.matrix_elem _ _)).mul (hA.matrix_elem _ _)

end AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
