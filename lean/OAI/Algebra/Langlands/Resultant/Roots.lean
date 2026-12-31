module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Fewer equations than variables
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι k : Type} [Field k]

private lemma height_bound [Fintype ι] :
    Fintype.card ι ≤ (RingHom.ker (eval (0 : ι → k))).height := by
  classical
  let f (s : Finset ι) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    aeval fun i => if i ∈ s then 0 else X i
  have H (s : Finset ι) : s.card ≤ (RingHom.ker (f s)).height := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      let t := insert i s
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have := RingHom.ker_isPrime (f s)
      have := RingHom.ker_isPrime (f t)
      apply (add_le_add_left ih 1).trans
      apply Ideal.height_add_one_le_of_lt_of_isPrime
      constructor
      · have e : (f t).comp (f s) = f t := by
          ext j
          by_cases h : j ∈ s <;> simp [f,h,t]
        intro x hx
        exact RingHom.mem_ker.mpr (by rw [← e, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])
      · intro h
        have hz : X i ∈ RingHom.ker (f t) := by simp [f,t]
        simpa [f,hi] using h hz
  exact (H Finset.univ).trans (Ideal.height_mono (by
    have e : (aeval (R := k) (0 : ι → k)).comp (f .univ) = aeval 0 := by ext; simp [f]
    intro x hx
    rw [RingHom.mem_ker, ← aeval_eq_eval, ← e, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]))

lemma fewer_equations [IsAlgClosed k] [Finite ι] {σ : Type} [Finite σ]
    (h : Nat.card σ < Nat.card ι) (f : σ → MvPolynomial ι k)
    (hzero : ∀ i, eval 0 (f i) = 0) :
    ∃ x : ι → k, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let s := Finset.univ.image f
  let p := RingHom.ker (eval (0 : ι → k))
  by_contra hn
  have hm : p ∈ (Ideal.span (s : Set (MvPolynomial ι k))).minimalPrimes := by
    refine ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.mpr ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
      exact hzero i
    · rintro J ⟨hJ,hf⟩ -
      rw [← hJ.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro u hu
      refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
      by_cases h : x = 0
      · rw [h, aeval_eq_eval]
        exact hu
      · refine (hn ⟨x,h, fun i => ?_⟩).elim
        rw [← aeval_eq_eval]
        exact mem_zeroLocus_iff.mp hx _ (hf (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hh := (height_bound (ι := ι) (k := k)).trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm)
  exact h.not_ge (by
    simp only [Nat.card_eq_fintype_card]
    exact le_trans (by exact_mod_cast hh) (show s.card ≤ (Finset.univ (α := σ)).card from Finset.card_image_le))

end OAI.Algebra.Langlands.Resultant
