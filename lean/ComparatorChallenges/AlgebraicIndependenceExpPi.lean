module

public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.Exponential

/-- Algebraic numbers as a subfield of the complex numbers. -/
local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem algebraicIndependent_exp_pi (β : ℂ) (hβ : β ∈ ℚ̄) (hne : β ≠ 0) :
    AlgebraicIndependent ℚ̄ (![Complex.exp β, (Real.pi : ℂ)] : Fin 2 → ℂ) := by
  sorry

theorem algebraicIndependent_e_add_pi_e_mul_pi :
    AlgebraicIndependent ℚ̄ ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)] := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential
