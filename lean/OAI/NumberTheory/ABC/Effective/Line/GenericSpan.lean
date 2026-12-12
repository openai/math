module

public import OAI.NumberTheory.ABC.Witt.Defs

/-!
# Identity over the generic base (statement)

Instead of passing to a ratio first, use all base coordinates as coefficient
variables. We will apply with two Witt variables.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Span
open ABC.Witt MvPolynomial

/-- Polynomial algebra in the base coordinates only. -/
def base (σ : Type*) (s : ℕ) [NeZero s] (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (σ × Fin s) K) :=
  (rename (fun i => (i, 0))).range

/-- Over the generic base the products of generators span 1; even products with
lengths packed in a short window beginning at a Frobenius power. Stated after
clearing denominators (span over the base polynomial algebra). -/
def Identity (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (y : σ) (G : Set (WP σ s K))
    {f : WP σ s K} (_ : f ≠ 0) (_ : Deg (wt p) (T * (p : ℝ) ^ (s-1)) f)
    (_ : ∀ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1) → ∀ j : σ × Fin s, ∃ n : ℕ,
      X (y, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈ G)
    (S : ℕ),
    ∃ (n : ℕ) (h : WP σ s K), h ≠ 0 ∧ h ∈ base σ s K ∧
      h ∈ Submodule.span (base σ s K) {g | ∃ l : List (WP σ s K),
        (∀ a ∈ l, a ∈ G) ∧ p ^ n ≤ l.length ∧ S * l.length ≤ (S+1) * p ^ n ∧ g = l.prod}

end OAI.NumberTheory.ABC.Effective.Line.Span
