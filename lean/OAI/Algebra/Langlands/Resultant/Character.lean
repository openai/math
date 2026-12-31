module

public import OAI.Algebra.Langlands.Resultant.Forms
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.Algebra.Langlands.Resultant.Hypersurface
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-!
# The character of the resultant equation
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι : Type} [Finite ι] {q : ℕ}
variable {k : Type} [Field k]
variable [IsAlgClosed k]

private structure Minimal (r : MvPolynomial (Idx ι q) k) : Prop where
  root (a) : eval a r = 0 ↔ Bad a
  dvd (g : MvPolynomial (Idx ι q) k) (hg : ∀ a, Bad a → eval a g = 0) : r ∣ g

open Classical

private lemma exists_minimal [Nonempty ι] (hq : 0 < q) :
    ∃ r : MvPolynomial (Idx ι q) k, Minimal r := by
  obtain ⟨I,hI,h⟩ := exists_prime_bad ι q k
  obtain ⟨r,hr⟩ := (principal_bad hq I h).principal
  change I = Ideal.span {r} at hr
  refine ⟨r, fun a => ?_, fun g hg => ?_⟩
  · rw [h, hr, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  · rw [← Ideal.mem_span_singleton, ← hr, ← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    rw [mem_vanishingIdeal_iff]
    intro a ha
    rw [aeval_eq_eval]
    exact hg a ((h a).mpr (fun f hf =>
      RingHom.mem_ker.mpr (by rw [← aeval_eq_eval]; exact mem_zeroLocus_iff.mp ha f hf)))

variable {r : MvPolynomial (Idx ι q) k}

omit [IsAlgClosed k] in
private lemma Minimal.multiple (h : Minimal r) (g : MvPolynomial (Idx ι q) k)
    (hg : ∀ a, Bad a → eval a g = 0) (hd : g.totalDegree ≤ r.totalDegree) :
    ∃ z, g = C z * r := by
  by_cases hz : g = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨u,rfl⟩ := h.dvd g hg
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)] at hd
  exact ⟨_, (mul_comm ..).trans (congrArg (· * r)
    (totalDegree_eq_zero_iff_eq_C.mp (by omega)))⟩

private def scale (i : ι) (t : k) (a : Idx ι q → k) :=
  fun z => (if z.1 = i then t else 1) * a z

omit [IsAlgClosed k] in
private lemma Minimal.exists_good (h : Minimal r) : ∃ a, eval a r ≠ 0 :=
  ⟨(fun z => (Pi.single (eye q z.1) 1 : Deg ι q → k) z.2), fun ha =>
    good_eye _ (fun _ => rfl) ((h.root _).mp ha)⟩

omit [IsAlgClosed k] in
private lemma Minimal.single (h : Minimal r) (i : ι) :
    ∃ d : ℕ, ∀ t a, eval (scale i t a) r = t^d * eval a r := by
  obtain ⟨a₀,ha₀⟩ := h.exists_good
  have hn : r ≠ 0 := fun e => ha₀ (by rw [e,map_zero])
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr (show r.support ≠ ∅ by simpa)
  let deg (e : Idx ι q →₀ ℕ) := ∑ z ∈ e.support, (if z.1 = i then e z else 0)
  refine ⟨deg v, fun t a => ?_⟩
  let g := ∑ e ∈ r.support, monomial e (t^deg e * r.coeff e)
  have cg e : g.coeff e = t^deg e * r.coeff e := by
    simp [g, coeff_monomial, mem_support_iff]
    exact Or.inr
  have eg b : eval b g = eval (scale i t b) r := by
    nth_rw 1 [r.as_sum]
    unfold g
    simp only [map_sum, eval_monomial, scale, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [show t ^ deg e = ∏ z ∈ e.support, (if z.1 = i then t else 1)^e z by
          dsimp only [deg]
          rw [ ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun z _ => ?_
          by_cases hz : z.1 = i <;> simp [hz]]
    ring
  have bd b : Bad b → eval b g = 0 := by
    rintro ⟨x,hx,hb⟩
    rw [eg, h.root]
    exact ⟨x,hx,fun j => (run_smul (if j = i then t else 1) (row b j) x).trans (by rw [hb j,mul_zero])⟩
  obtain ⟨z,hz⟩ := h.multiple g bd (totalDegree_le_of_support_subset (by
    intro e
    rw [mem_support_iff, mem_support_iff, cg]
    exact right_ne_zero_of_mul))
  have : t ^ deg v = z := mul_right_cancel₀ (mem_support_iff.mp hv)
    ((cg v).symm.trans (by rw [hz,coeff_C_mul]))
  rw [← eg,hz,map_mul,eval_C,this]

private lemma Minimal.rowWeight [Nonempty ι] (hq : 0 < q) (h : Minimal r) :
    ∃ d : ℕ, 0 < d ∧ ∀ i t a, eval (scale i t a) r = t^d * eval a r := by
  let i : ι := Classical.ofNonempty
  obtain ⟨d, hd⟩ := h.single i
  refine ⟨d, ?_, fun j t a => ?_⟩
  · by_contra! hn
    obtain ⟨a,ha⟩ := h.exists_good
    have e := hd 0 a
    rw [show d = 0 by omega, pow_zero, one_mul] at e
    exact ha (e.symm.trans ((h.root _).mpr (bad_of_blank hq _ i (by
      ext; simp [row,scale]))))
  · let e : Idx ι q → Idx ι q := fun z => (Equiv.swap i j z.1,z.2)
    let b := a ∘ e
    have ba : b ∘ e = a := by ext; simp [b,e]
    have sc : scale i t b ∘ e = scale j t a := by
      ext z
      have : (e z).1 = i ↔ z.1 = j := by
        simpa only [e,Equiv.swap_apply_right] using (Equiv.swap i j).injective.eq_iff (a := z.1) (b := j)
      simp only [scale, Function.comp_apply, this]
      rw [show b (e z) = a z from congrFun ba z]
    have br c (hc : Bad c) : eval c (rename e r) = 0 := by
      obtain ⟨x,hx,hr⟩ := hc
      rw [eval_rename, h.root]
      exact ⟨x,hx,fun l => hr (Equiv.swap i j l)⟩
    obtain ⟨z,hz⟩ := h.multiple _ br (totalDegree_rename_le ..)
    rw [← sc, ← eval_rename, ← ba, ← eval_rename, hz, map_mul, map_mul, eval_C, eval_C, hd]
    ring

structure Equation (ι : Type) [Fintype ι] (q : ℕ) (k : Type) [Field k] where
  poly : MvPolynomial (Idx ι q) k
  d : ℕ
  pos : 0 < d
  root (a) : eval a poly = 0 ↔ Bad a
  weight (a : Idx ι q → k) (t : ι → k) :
    eval (fun z => t z.1 * a z) poly = (∏ i, t i)^d * eval a poly
  dvd (g : MvPolynomial (Idx ι q) k) (hg : ∀ a, Bad a → eval a g = 0) : poly ∣ g
  empty : IsEmpty ι → d = 1

theorem exists_equation (ι : Type) [Fintype ι] (hq : 0 < q) (k : Type) [Field k]
    [IsAlgClosed k] : Nonempty (Equation ι q k) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1,1,by decide, fun a => by simp [Bad,Subsingleton.elim (_ : ι → k) 0],
      fun a t => by simp, fun g _ => one_dvd _, fun _ => rfl⟩
  · obtain ⟨r,h⟩ := exists_minimal (ι := ι) (k := k) hq
    obtain ⟨d,p,hd⟩ := h.rowWeight hq
    refine ⟨r,d,p,h.root,fun a t => ?_,h.dvd,
      fun he => (he.false (Classical.ofNonempty : ι)).elim⟩
    let b (s : Finset ι) (z : Idx ι q) := (if z.1 ∈ s then t z.1 else 1) * a z
    have e (s) : eval (b s) r = (∏ i ∈ s, t i)^d * eval a r := by
      induction s using Finset.induction with
      | empty => simp [b]
      | @insert i s hi ih =>
        rw [show b _ = scale i (t i) (b s) from funext fun z => by
              by_cases h : z.1 = i <;> simp [b,scale,h,hi], hd, ih,
          Finset.prod_insert hi, mul_pow, mul_assoc]
    simpa [b] using e .univ

end OAI.Algebra.Langlands.Resultant
