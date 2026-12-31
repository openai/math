module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Basic

/-!
# Coercive estimates for gauge fixing

Contract at the analytic step. The constants in the coercive estimate
matter only for uniformity. See also `Raw` for the preliminaries,
in particular the weak lift and strong operator identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class Ellipse : Prop where
  hardy {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      {p : A → A → ℝ} (hp : Dot p) {m : ℝ} {f : X3 → A} (hf : Test (ball m) f) :
    (∫ x, p ((ℓ m x)⁻¹ • f x) ((ℓ m x)⁻¹ • f x)) ≤
      4 * ∫ x, ∑ i, p (D f x i) (D f x i)
  coercive {m : ℝ} {ξ : Smearing} (h : Test (ball m) ξ) :
    ‖(hCore m).ι ξ‖^2 ≤ 100 * lRaw m ξ ξ
  strong {m : Hy ℝ} (hm : m ≲ 1) {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    cost m ξ ≐ weight (elliptic m ξ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
