module

public import OAI.Algebra.Langlands.Resultant.Specialize
public import Mathlib.Algebra.MvPolynomial.Variables
import OAI.Algebra.Langlands.Resultant.Projection
import OAI.Algebra.Langlands.Resultant.Roots
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A single equation for the resultant hypersurface
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι : Type} [Finite ι] {q : ℕ}
variable {k : Type} [Field k]
variable [IsAlgClosed k]

lemma bad_of_blank (hq : 0 < q) (a : Idx ι q → k) (j : ι) (hj : row a j = 0) :
    Bad a := by
  have hc : Nat.card {i // i ≠ j} < Nat.card ι := by
    let := Fintype.ofFinite ι
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := j) (by simp)
  obtain ⟨x,hx,h⟩ := fewer_equations hc (fun i => form (row a i.val))
    (fun _ => run_zero _ hq)
  refine ⟨x,hx, fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi, hj]
    simp [run, form]
  · exact h ⟨i,hi⟩

open Classical

omit [IsAlgClosed k] in
lemma good_eye (a : Idx ι q → k) (ha : ∀ i, row a i = Pi.single (eye q i) 1) : ¬ Bad a := by
  rintro ⟨x,hx,h⟩
  refine hx (funext fun i => ?_)
  specialize h i
  rw [ha i, run_single, one_mul] at h
  by_contra hn
  exact pow_ne_zero _ hn h

private lemma correct (hq : 0 < q) (j : ι) (a p : Idx ι q → k)
    (h : ∀ i ≠ j, row p i = row a i) (hj : row p j = Pi.single (eye q j) 1)
    (hg : ¬ Bad p) :
    ∃ b : Idx ι q → k, Bad b ∧ ∀ z ≠ (j,eye q j), a z = b z := by
  let c : Idx ι q → k := fun z => if z.1 = j then 0 else a z
  obtain ⟨x,hx,hc⟩ := bad_of_blank hq c j (by ext; simp [row,c])
  have ha i (hi : i ≠ j) : run (row a i) x = 0 := by
    rw [show row a i = row c i by ext; simp [row,c,hi]]
    exact hc i
  have hn : x j ^ q ≠ 0 := by
    intro he
    refine hg ⟨x,hx,fun i => ?_⟩
    by_cases hi : i = j
    · rw [hi, hj, run_single, one_mul, he]
    · rw [h i hi, ha i hi]
  let r := run (row a j) x / x j ^ q
  let b := a - Pi.single (j,eye q j) r
  have off z (hz : z ≠ (j,eye q j)) : a z = b z := by simp [b,hz]
  refine ⟨b, ⟨x,hx,?_⟩, off⟩
  intro i
  by_cases hi : i = j
  · rw [hi, show row b j = row a j - Pi.single (eye q j) r by
          ext; simp [row,b,Pi.single_apply],
        run_sub, run_single, show r * _ = _ from div_mul_cancel₀ _ hn, sub_self]
  · rw [show row b i = row a i from funext fun e => (off (i,e) (by simp [hi])).symm, ha i hi]

lemma principal_bad [Nonempty ι] (hq : 0 < q) (I : Ideal (MvPolynomial (Idx ι q) k))
    [I.IsPrime] (hI : ∀ a, Bad a ↔ I ≤ RingHom.ker (eval a)) :
    I.IsPrincipal := by
  let j : ι := Classical.ofNonempty
  let d : Idx ι q → k := fun z => (Pi.single (eye q z.1) 1 : Deg ι q → k) z.2
  have hd : ¬ Bad d := good_eye d (fun _ => rfl)
  rw [hI] at hd
  refine principal_projection (j,eye q j) I (fun e => hd (e.trans_le bot_le)) ?_
  obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp hd
  let Cj (z : Idx ι q) : MvPolynomial (Idx ι q) k := if z.1 = j then C (d z) else X z
  have sub a : eval a (aeval Cj g) = eval (fun z => if z.1 = j then d z else a z) g := by
    rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    congr
    ext z
    by_cases h : z.1 = j <;> simp [Cj,h]
  have nz : aeval Cj g ≠ 0 := fun h =>
    hg' (RingHom.mem_ker.mpr (by simpa [h] using (sub d).symm))
  intro f hf he
  apply (mul_eq_zero.mp (show aeval Cj g * f = 0 from ?_)).resolve_left nz
  refine MvPolynomial.funext fun a => ?_
  rw [map_mul, sub, map_zero]
  let p := fun z : Idx ι q => if z.1 = j then d z else a z
  by_cases h : Bad p
  · exact mul_eq_zero_of_left (RingHom.mem_ker.mp ((hI p).mp h hg)) _
  obtain ⟨b,hb,e⟩ := correct hq j a p (by intro i hi; ext; simp [row,p,hi])
    (by ext; simp [row,p,d]) h
  have e' : eval a f = eval b f := eval₂Hom_congr' rfl (fun z hz _ => e z (by
    rintro rfl
    exact mem_vars_iff_degreeOf_ne_zero.mp hz he)) rfl
  rw [e', RingHom.mem_ker.mp ((hI b).mp hb hf), mul_zero]

end OAI.Algebra.Langlands.Resultant
