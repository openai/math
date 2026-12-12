module

public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

open Filter Polynomial Real

/-- The minimum of |P(π)| for nonzero integer polynomials of degree at most d
and coefficient norm at most H is H^(-d + o(1)). -/
theorem polynomial_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval π P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval π P| ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

/-- The best simultaneous approximation to π, …, π^d with a common denominator
at most H has error H^(-1/d + o(1)) after multiplication by the denominator. -/
theorem simultaneous_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
