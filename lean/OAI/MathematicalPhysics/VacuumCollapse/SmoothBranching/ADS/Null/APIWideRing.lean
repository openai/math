module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource

/-!
# Wide ring

Basic properties of the auxiliary broad cutoff used in the
quantization of the quadratic correction. In particular it is
identically one on a larger annulus than the dyadic cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

public section

open scoped ContDiff

theorem wideRing_mem (ξ : V 4) : wideRing ξ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [wideRing]
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  · exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (sub_le_self _ (Real.smoothTransition.nonneg _))).trans (Real.smoothTransition.le_one _)

theorem wideRing_one {ξ : V 4} (h : rad ξ ∈ Set.Icc (1 / 4) 4) :
    wideRing ξ = 1 := by
  rw [wideRing, ← rad_sq, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos, sub_zero, mul_one]
  · linarith only [pow_le_pow_left₀ (by norm_num) h.1 2]
  · linarith only [pow_le_pow_left₀ (rad_nonneg ξ) h.2 2]

theorem wideRing_support {ξ : V 4} (h : wideRing ξ ≠ 0) :
    rad ξ ∈ Set.Ioo (1 / 8) 6 := by
  rw [wideRing, ← rad_sq] at h
  constructor
  · by_contra! hx
    apply h
    have ht : 1 ≤ 2 - 64 * rad ξ ^ 2 := by
      linarith only [pow_le_pow_left₀ (rad_nonneg ξ) hx 2]
    rw [Real.smoothTransition.one_of_one_le ht, sub_self, mul_zero]
  · by_contra! hx
    apply h
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]

theorem wideRing_contDiff : ContDiff ℝ ∞ wideRing := by
  have h : ContDiff ℝ ∞ (fun ξ : V 4 => ξ ⬝ᵥ ξ) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ..)
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (h.div_const 16))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul h))))

/-! The same for scaled arguments. -/

theorem wideRing_one_scale {p : ℝ} (hp : 0 < p) {ξ : V 4}
    (h : rad ξ ∈ Set.Icc (p / 4) (4 * p)) :
    wideRing (p⁻¹ • ξ) = 1 := by
  apply wideRing_one
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [h.1]), (div_le_iff₀ hp).mpr h.2⟩

theorem wideRing_support_scale {p : ℝ} (hp : 0 < p) {ξ : V 4}
    (h : wideRing (p⁻¹ • ξ) ≠ 0) :
    rad ξ ∈ Set.Ioo (p / 8) (6 * p) := by
  have ht := wideRing_support h
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at ht
  exact ⟨by linarith only [(lt_div_iff₀ hp).mp ht.1], (div_lt_iff₀ hp).mp ht.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
