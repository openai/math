module

public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Uniqueness from point counts

For two multisets of nonzero eigenvalues of absolute value strictly below one, if
`∏ (1 - α^n)` agrees for every positive `n`, the multisets agree.

Use moments to read off the signed multiplicities of products in the expansion. At
maximum absolute value among the eigenvalues, no product of two or more contributes.
We spell this last point out using a coefficient computation in the monoid algebra.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open OAI.NumberTheory.Transcendence SpecCycle

private def alt (s : Multiset ℂ) : SpecCycle ℂ :=
  (s.map (fun x => 1 - eAtom x)).prod

private lemma coeff_large (s : Multiset ℂ) (hs : ∀ x ∈ s, x ≠ 0 ∧ ‖x‖ < 1)
    (x : ℂ) (hx : ∀ y ∈ s, ‖y‖ ≤ ‖x‖) :
    (alt s).coeff x = (eAtom (1 : ℂ)).coeff x - s.count x := by
  induction s using Multiset.induction_on generalizing x with
  | empty => simp [alt]
  | @cons y s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs hx
    let z := x/y
    have hz : 1 ≤ ‖z‖ := by
      rw [norm_div, one_le_div (norm_pos_iff.mpr hs.1.1)]
      exact hx.1
    have hz' : z ∉ s := fun h => (hs.2 _ h).2.not_ge hz
    have step := ih hs.2 z (fun _ h => (hs.2 _ h).2.le.trans hz)

    have test : 1 = z ↔ x = y := eq_comm.trans (div_eq_one_iff_eq hs.1.1)
    simp only [Multiset.count_eq_zero.mpr hz', Nat.cast_zero, sub_zero, coeff_eAtom, test] at step
    have e : (eAtom y * alt s).coeff x = 1 * (alt s).coeff z :=
      MonoidAlgebra.coeff_single_mul_eq_mul_coeff z fun a _ => by
        rw [mul_comm, ← eq_div_iff hs.1.1]
    rw [show alt (y ::ₘ s) = (1 - eAtom y) * alt s by simp [alt], sub_mul, one_mul,
      MonoidAlgebra.coeff_sub, Finsupp.sub_apply, ih hs.2 x hx.2, e, one_mul, step,
      Multiset.count_cons, Nat.cast_add, sub_add_eq_sub_sub]
    split <;> simp

private lemma coeff_eq_of_moments (a b : SpecCycle ℂ)
    (h : ∀ n : ℕ, 0 < n → moment n a = moment n b)
    {x : ℂ} (hx : x ≠ 0) : a.coeff x = b.coeff x := by
  have e : (1 - eAtom 0) * a = (1 - eAtom 0) * b := by
    apply moment_ext
    rintro (_|n)
    · simp
    · rw [map_mul, map_mul, h _ (Nat.succ_pos _)]
  have rem (v : SpecCycle ℂ) : ((1 - eAtom 0) * v).coeff x = v.coeff x := by
    rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_self]
    exact MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ (by simp [Ne.symm hx])
  rw [← rem, e, rem]

private lemma moment_alt (n : ℕ) (s : Multiset ℂ) :
    moment n (alt s) = (s.map (fun x => 1 - x^n)).prod := by
  simp [alt, map_multiset_prod]

public theorem uniqueness {s t : Multiset ℂ}
    (hs : ∀ x ∈ s, x ≠ 0 ∧ ‖x‖ < 1)
    (ht : ∀ x ∈ t, x ≠ 0 ∧ ‖x‖ < 1)
    (h : ∀ n : ℕ, 0 < n →
      (s.map (fun x => 1 - x^n)).prod = (t.map (fun x => 1 - x^n)).prod) :
    s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases he : (s+t).toFinset = ∅
    · simp at he
      rw [he.1, he.2]
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image _ (‖·‖) (Finset.nonempty_iff_ne_empty.mpr he)
    simp only [Multiset.mem_toFinset, Multiset.mem_add] at hx hmax
    have hx0 := hx.elim (hs x) (ht x)
    have hc : s.count x = t.count x := by
      have e := coeff_eq_of_moments (alt s) (alt t) (fun n hn => by
        rw [moment_alt, moment_alt, h n hn]) hx0.1
      rwa [coeff_large s hs x (fun y hy => hmax y (.inl hy)),
        coeff_large t ht x (fun y hy => hmax y (.inr hy)),
        sub_right_inj, Nat.cast_inj] at e
    have mem : x ∈ s ↔ x ∈ t := by rw [← Multiset.count_pos, ← Multiset.count_pos, hc]
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem (hx.elim id mem.mpr)
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (hx.elim mem.mp id)
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs ht
    apply congrArg (Multiset.cons x)
    apply ih s (Multiset.lt_cons_self ..) hs.2 ht.2
    intro n hn
    have ne : (1 - x^n) ≠ 0 := by
      apply sub_ne_zero.mpr
      apply ne_of_apply_ne (‖·‖)
      rw [norm_one, norm_pow]
      exact (pow_lt_one₀ (norm_nonneg _) hx0.2 hn.ne').ne'
    apply mul_left_cancel₀ ne
    simpa using h n hn

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
