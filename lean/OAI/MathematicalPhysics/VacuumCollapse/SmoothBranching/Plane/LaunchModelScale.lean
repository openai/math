module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-! Homogeneity of the plane solution operator. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane

set_option autoImplicit false
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : V 3 → F) {r : ℝ}
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

public lemma ramp_smul (hr : 0 ≤ r) (z) : ramp B (r • z) = r • ramp B z := by
  unfold ramp
  rw [smul_comm r, ← integral_smul r]
  congr 2
  funext n
  rw [show sp (r • z) = r • sp z from rfl, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_smul, mul_max_of_nonneg _ _ hr, mul_sub, mul_zero]

lemma pd_smul {f : V 4 → F} {c : ℝ} (hr : r ≠ 0)
    (hf : ∀ z, f (r • z) = c • f z) (i) (z) :
    pd i f (r • z) = (r⁻¹ * c) • pd i f z := by
  have h : (fun z => f (r • z)) = c • f := funext hf
  unfold pd
  rw [← inv_smul_smul₀ hr ((fderiv ℝ f (r • z)) _), ← smul_apply,
    ← fderiv_comp_smul, h, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_smul]

public lemma L_smul (hr : 0 < r) (z) : L B (r • z) = r⁻¹ • L B z := by
  simpa only [L, inv_mul_cancel₀ hr.ne', mul_one] using pd_smul hr.ne'
    (pd_smul hr.ne' (ramp_smul B hr.le) 0) 0 z

public lemma pd_L_smul (hr : 0 < r) (i) (z) :
    pd i (L B) (r • z) = (r⁻¹ * r⁻¹) • pd i (L B) z :=
  pd_smul hr.ne' (L_smul B hr) i z

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane
