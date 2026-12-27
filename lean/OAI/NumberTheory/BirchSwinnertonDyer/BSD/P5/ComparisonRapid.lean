module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Punctures
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Metric

namespace BSD.P5

/-- On each sufficiently distant moving disk of fixed fractional radius one can enlarge S₀,
opening (at least) all primes of log ≤100T, so the potential has arbitrarily small exponential
absolute integral on this disk. -/
def Rapid (S₀ : Finset Nat.Primes) (Φ : Finset Nat.Primes → ℂ → ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop, ∃ S, S₀ ⊆ S ∧
    (∀ p : Nat.Primes, Real.log p ≤ 100 * (T : ℝ) → p ∈ S) ∧
    IntegrableOn (Φ S) (closedBall (T : ℂ) (β * T)) volume ∧
    (∫ z in closedBall (T : ℂ) (β * T), |Φ S z|) ≤ Real.exp (-a * T)

theorem rapid_of_punctures {S₀ : Finset Nat.Primes} {Φ : Finset Nat.Primes → ℂ → ℝ}
    {β : ℝ} (hβ : 0 < β)
    (h : ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop,
      IntegrableOn (Φ (punctures S₀ T)) (closedBall (T : ℂ) (β * T)) volume ∧
      (∫ z in closedBall (T : ℂ) (β * T), |Φ (punctures S₀ T) z|) ≤ Real.exp (-a * T)) :
    Rapid S₀ Φ := by
  refine ⟨β, hβ, fun a ha => ?_⟩
  filter_upwards [h a ha] with T hT
  exact ⟨punctures S₀ T, subset_punctures S₀ T, fun _ => mem_punctures_of_le S₀, hT⟩

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
