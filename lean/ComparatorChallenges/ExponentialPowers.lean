module

public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.Exponential

theorem transcendental_two_pow_e : Transcendental ℚ ((2 : ℝ) ^ Real.exp 1) := by
  sorry

theorem transcendental_e_pow_e_mul_two_pow_e (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    Transcendental ℚ ((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential
