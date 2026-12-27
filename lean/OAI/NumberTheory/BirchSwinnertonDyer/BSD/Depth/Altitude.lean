module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

/-!
# Slope height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

def slopeHeight (z : ℂ) : ℝ :=
  1 + log (2 + |z.im| / (1 + |z.re|))

theorem one_le_slopeHeight (z : ℂ) : 1 ≤ slopeHeight z :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_le_of_nonneg (by norm_num) (by positivity)))

theorem slopeHeight_pos (z : ℂ) : 0 < slopeHeight z :=
  zero_lt_one.trans_le (one_le_slopeHeight z)

theorem slopeHeight_add_le (z w : ℂ) :
    slopeHeight (z + w) ≤ slopeHeight z + ell ‖w‖ := by
  rw [slopeHeight, slopeHeight, add_assoc, ell, ← log_mul (by positivity) (by positivity),
    abs_of_nonneg (norm_nonneg _)]
  have d : 1 + |z.re| ≤ (1 + |(z + w).re|) * (1 + ‖w‖) := by
    have h : |z.re| ≤ |(z+w).re| + ‖w‖ :=
      calc
        _ = |(z+w).re - w.re| := by rw [Complex.add_re, add_sub_cancel_right]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm _))
    linarith [mul_nonneg (abs_nonneg (z+w).re) (norm_nonneg w)]
  gcongr
  calc
    _ ≤ 2 + (|z.im| + ‖w‖)/(1+|(z+w).re|) := by
      gcongr
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Complex.abs_im_le_norm w))
    _ ≤ _ := by
      have h₁ : |z.im|/(1+|(z+w).re|) ≤ |z.im|/(1+|z.re|) * (1+‖w‖) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
          mul_assoc, mul_comm (1+‖w‖)]
        gcongr
      have h₂ := div_le_self (norm_nonneg w) (show 1 ≤ 1+|(z+w).re| by simp)
      rw [add_div]
      linarith [norm_nonneg w]

theorem slopeHeight_le (z : ℂ) : slopeHeight z ≤ slopeHeight 0 + ell ‖z‖ := by
  simpa using slopeHeight_add_le 0 z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
