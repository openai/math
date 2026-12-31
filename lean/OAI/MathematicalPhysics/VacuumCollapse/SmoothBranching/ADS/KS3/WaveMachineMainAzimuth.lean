module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The axial subgroup on the zoom sphere
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3

set_option autoImplicit false

public section

open ZoomCalc

variable [Zoom]

theorem az_add (a b : K) : az (a + b) = az a * az b := by
  rw [← exp_az, add_div, exp_add_smul, exp_az, exp_az]

theorem az_zero : az 0 = 1 := by
  rw [← exp_az, zero_div, zero_smul, exp_zero]

theorem az_neg (a : K) : az (-a) = (az a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← az_add, neg_add_cancel, az_zero])

theorem val_az (a : K) :
    (az a).1 = arr4 0 0 (K.sin (a/2)) (K.cos (a/2)) :=
  have h := Reads.rep a
  have g := h.div (.ofNat 2) two_ne_zero
  h.ks3_az.ksph_val.uniq (.arr4 .zero .zero g.sin g.cos)

private theorem price_half {p : ℝ} {a b : K} (h : Price p (a - b)) : Price p (a/2 - b/2) := by
  rw [← sub_div]
  zprice [h]

theorem price_sub_az {p : ℝ} {a b : K} (h : Price p (a - b)) :
    Price p ((az a).1 - (az b).1) := by
  rw [val_az, val_az]
  intro i
  rw [Pi.sub_apply]
  fin_cases i
  · simp
  · simp
  · exact (price_half h).sin_sub
  · exact (price_half h).cos_sub

theorem price_az {p : ℝ} {a : K} (h : Price p a) :
    Price p ((az a).1 - (1 : KS3).1) := by
  rw [← az_zero]
  exact price_sub_az (by simpa)

theorem arc_az [ElemTheory] {f : K → K} (hf : Arc f)
    (h : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => az (f t)) := by
  have ha : Arc (fun t => f t / 2) := by simp only [div_eq_mul_inv]; exact hf.mul (.const _)
  change Arc (fun t => (az (f t)).1)
  simp only [val_az]
  intro i
  fin_cases i
  · exact Arc.const 0
  · exact Arc.const 0
  · exact ha.sin (fun t ht => price_half (h t ht))
  · exact ha.cos (fun t ht => price_half (h t ht))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3
