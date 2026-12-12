module

public import OAI.NumberTheory.ABC.Zero.Tangent
public import OAI.RingTheory.LogValuation.Basic

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

open Filter

/-- Minimal data and properties of the log norms used by the argument.

In `recover`, if increasing the radii raised the norm of the (low degree)
polynomial, we can witness the increase only on a monomial using a level-`k`
slot. Thus one level-`k` tangent derivative retains full norm. -/
structure Data (σ : Type) (s M p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  t : WithBot Γ
  nonneg : 0 ≤ t
  μ : ℕ → LogValuation (WP σ s K) Γ
  faithful (n : ℕ) : (μ n).Faithful
  enlarge (k : Fin s) : μ s ≤ μ k.val
  slot (n : ℕ) (x : σ × Fin s) : μ n (MvPolynomial.X x) ≤ (p ^ x.2.val) • t
  tangent (i : σ) (k : Fin s) (f) : μ s (D p i k f) ≤ μ s f + (M * p ^ k.val) • t
  free (i : σ) (k : Fin s) (f) : μ k.val (D p i k f) ≤ μ k.val f
  base {f} {L : ℕ} (hL : L < p) (hf : f ≠ 0) (hd : Deg (wt p) L f) :
    0 ≤ μ s f ∧ μ 0 f ≤ 0
  recover (k : Fin s) {f} {L : ℕ} (hL : L < p)
      (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (h : μ s f < μ k.val f) :
    ∃ i, μ k.val f ≤ μ k.val (D p i k f)

/-- Valued estimate: lower bound and comparison, uniformly for large primes. -/
def Estimate : Prop :=
  ∀ (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] (M L : ℕ) (k : Fin s),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K} [Field K] [CharP K p] [PerfectRing K p]
      {Γ} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (g : Data σ s M p K Γ) {f}, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ k.val) f →
        max 0 (g.μ k.val f) ≤ g.μ s f + (p ^ k.val) • g.t

end OAI.NumberTheory.ABC.Effective.Line.Valued
