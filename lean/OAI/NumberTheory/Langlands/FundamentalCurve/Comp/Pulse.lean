module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw

/-! Prime supply needed in the reception arguments. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Filter

/-- Asymptotic lower weight bound on every sliding log-window. -/
def Pulse (σ : Set Nat.Primes) (g : ℝ) : Prop :=
  ∀ {w t : ℝ}, 0 < w → t < w / g →
    ∀ᶠ x in atTop, ∃ P : Finset Nat.Primes,
      (∀ q ∈ P, q ∈ σ ∧ logPrime q ∈ Set.Icc x (x+w)) ∧
      t ≤ ∑ q ∈ P, deltaPrime q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
