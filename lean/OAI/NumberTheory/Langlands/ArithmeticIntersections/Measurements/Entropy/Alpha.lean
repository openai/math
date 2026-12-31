module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Horizontal ridge grid

Scale factors used in P1, `measurements:N:ridge` and the downstream realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-- The factor at index `j` when there are `J` indices per octave. -/
def alpha (J j : ℕ) : ℝ := Real.exp (Real.log 2 * j / J)

theorem alpha_pos (J j : ℕ) : 0 < alpha J j := Real.exp_pos _

@[simp] theorem alpha_zero (J : ℕ) : alpha J 0 = 1 := by simp [alpha]

variable {J : ℕ}

theorem alpha_self (hJ : 0 < J) : alpha J J = 2 := by
  simp [alpha, mul_div_cancel_right₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hJ.ne'),
    Real.exp_log zero_lt_two]

theorem alpha_strictMono (hJ : 0 < J) : StrictMono (alpha J) :=
  fun _ _ hij => Real.exp_strictMono <| div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (Real.log_pos one_lt_two))
    (Nat.cast_pos.mpr hJ)

theorem one_le_alpha (J j : ℕ) : 1 ≤ alpha J j :=
  Real.one_le_exp <| div_nonneg (mul_nonneg (Real.log_pos one_lt_two).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem alpha_lt_two {j : ℕ} (hj : j < J) : alpha J j < 2 :=
  (alpha_strictMono (Nat.zero_le j |>.trans_lt hj) hj).trans_eq
    (alpha_self (Nat.zero_le j |>.trans_lt hj))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
