module

public import Mathlib

/-! # The unramified Fontaine–Mazur conjecture -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

/-- A continuous p-adic representation of the absolute Galois group of a number field
has finite image if it is unramified outside finitely many primes and everywhere over p.
At a place above ℓ, inertia acts trivially on the residue field of the valuation ring. -/
theorem finiteImageOfUnramifiedAtP
    {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L]
    {p : ℕ} [Fact p.Prime] {k : Type} [NormedField k] [NormedAlgebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Gal(L/F) V)
    (hc : ∀ (x : V) (f : V →ₗ[k] k), Continuous (fun g => f (ρ g x)))
    (S : Finset Nat.Primes) (hp : ∀ ℓ ∈ S, ℓ.val ≠ p)
    (hu : ∀ ℓ : Nat.Primes, ℓ ∉ S → ∀ w : AbsoluteValue L ℝ, w ℓ.val < 1 →
      ∀ g : Gal(L/F), (∀ x : L, w x ≤ 1 → w (g x - x) < 1) → ρ g = 1) :
    (Set.range ρ).Finite := by
  sorry

end OAI.NumberTheory.Langlands.WeightMonodromy
