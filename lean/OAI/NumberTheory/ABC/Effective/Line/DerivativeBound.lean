module

public import OAI.NumberTheory.ABC.Witt.Defs
public import OAI.RingTheory.LogValuation.Basic

/-!
# From valued estimate to invariant derivative

The output used for the span lemma (`lem:span` in the Effective abc paper).
Uniform for large primes. The bound on derivative weight is P = p^(s−1)
rather than ρD₀. We allow several Witt vectors, an arbitrary value group,
and even support (nonzero elements of norm zero) for the valuation.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial

def DerivativeBound (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
      {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (t : Γ), 0 < t →
    ∀ v : LogValuation (WP σ s K) Γ,
      (∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0) →
      (∀ i, v (X i) ≤ ↑(p ^ i.2.val • t)) →
    ∀ f, f ≠ 0 → Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f →
      ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
        0 ≤ v (invDeriv p m f) + ↑(p ^ (s - 1) • t)

end OAI.NumberTheory.ABC.Effective.Line
