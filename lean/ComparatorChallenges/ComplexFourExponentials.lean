module

public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.Exponential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- The algebraic-coefficient logarithm form of the four exponentials conjecture. -/
theorem four_exponentials_logarithm (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄}) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential
