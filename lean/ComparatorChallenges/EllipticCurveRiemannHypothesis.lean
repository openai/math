module

public import Mathlib

public section

namespace OAI.NumberTheory.EllipticCurve.LSeries

open scoped Real

theorem riemann_hypothesis (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((√N / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s) ∧
      (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s) ∧
      ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  sorry

end OAI.NumberTheory.EllipticCurve.LSeries
