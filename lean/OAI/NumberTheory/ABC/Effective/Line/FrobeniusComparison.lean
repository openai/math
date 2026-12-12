module

public import OAI.NumberTheory.ABC.Effective.Line.FrobeniusEstimate
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusExtraction
import OAI.NumberTheory.ABC.Witt.Determinant

/-!
# Cost in a second valuation

This proves `Compare` (`FrobeniusEstimate`) by greedy extraction
(`FrobeniusExtraction`, which contains an overview). In addition to preserving one
chosen valuation as guaranteed there, bound the cost in a second valuation
using that all steps are inexpensive multiplications and differentiation.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt MvPolynomial OAI.RingTheory

section
variable {σ K Γ : Type} [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime]
    {w : LogValuation (WP σ s K) Γ} {t u : WithBot Γ}

private lemma iter_bound
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u)
    (i : σ) (j : Fin s) (n : ℕ) (f) :
    w ((D p i j)^[n] f) ≤ w f + n • (p ^ j.val • u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact (h i j _).trans (add_le_add_left ih _)

private lemma Reach.bound {c : ℕ} {f g} (r : Reach p c f g)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : ∀ j, w (X j) ≤ p ^ j.2.val • t)
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u) :
    w g ≤ w f + c • (t + u) := by
  induction r with
  | refl => exact le_add_of_nonneg_right (nsmul_nonneg (add_nonneg ht hu) _)
  | trans _ _ hab hbc =>
    rw [add_smul, ← add_assoc]
    exact hbc.trans (add_le_add_left hab _)
  | op f i j n a ha =>
    refine (iter_bound h i j n _).trans ?_
    rw [w.map_mul, w.map_pow, smul_add, mul_smul, mul_smul, ← add_assoc]
    refine add_le_add_left (add_le_add_right ?_ _) _
    exact (nsmul_le_nsmul_right (hx (i, j)) a).trans
      (nsmul_le_nsmul_left (nsmul_nonneg ht _) ha)

end

public theorem comparison : Compare := by
  intro σ K Γ _ _ _ _ _ p s _ _ _ _ k v w t u ht hu hv hw hd f hf d hdeg
  obtain ⟨g, r, h⟩ := greedy p v ht hv k.val k.isLt.le f
    (fun i _ hj => by rw [Fin.ext hj]; exact hf i)
  refine ⟨g, (r.degree hdeg).of_frobenius, ?_, ?_⟩
  · rw [← v.map_pow]
    exact h
  · rw [← w.map_pow]
    exact r.bound ht hu hw hd

end OAI.NumberTheory.ABC.Effective.Line.Root
