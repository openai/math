module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Discrete Fourier orthogonality -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tone

open Complex (I)

public theorem dft_orth {m : ℕ} (hm : 0 < m) (a : ℤ) (ha : |a| < m) :
    ∑ j ∈ Finset.range m,
      Complex.exp ((j : ℂ) * ((a : ℂ) * (2 * Real.pi * I) / m)) =
        if a = 0 then (m : ℂ) else 0 := by
  split
  · rename_i ha; subst a; simp
  rename_i hn
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hu : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [Complex.exp_nat_mul]
  rw [geom_sum_eq]
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm',
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨b, hb⟩
  have hab : a = b * (m : ℤ) := by
    have : (a : ℂ) = (b : ℂ) * m := by
      apply mul_right_cancel₀ hu
      rw [(div_eq_iff hm').mp hb, mul_right_comm]
    exact_mod_cast this
  apply ha.not_ge
  apply Int.le_of_dvd (abs_pos.mpr hn)
  rw [dvd_abs, hab]
  exact dvd_mul_left _ _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tone
