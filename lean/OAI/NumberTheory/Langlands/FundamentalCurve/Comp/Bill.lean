module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Quote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Billing calculus
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open scoped Ac
variable {R : Arith} {A B : R.Bundle}

def Bill (A : R.Bundle) (x : A.Cut) (r : ℝ) := ((-r : ℝ) : EReal) ≤ A.d x
def Debit (A : R.Bundle) := ∀ x:A.Cut, A.d x ≤ 0

variable {x y : A.Cut} {z : B.Cut} {p q : ℝ} {f : Mor A.gen B.gen}

lemma Bill.weaken (h : Bill A x p) (l : p ≤ q) : Bill A x q :=
  le_trans (EReal.coe_le_coe_iff.mpr (neg_le_neg l)) h

lemma Bill.rat (h : Bill A x p) : A.Rational x :=
  A.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'

lemma bill_iff (h : A.Rational x) : Bill A x p ↔ charge A x ≤ p := by
  unfold Bill charge
  rw [h.d_eq,EReal.coe_le_coe_iff,EReal.toReal_coe,neg_le]

lemma bill (h : A.Rational x) : Bill A x (charge A x) :=
  (bill_iff h).mpr le_rfl

lemma Bill.bound (h : Bill A x p) : charge A x ≤ p :=
  (bill_iff h.rat).mp h

lemma bill_bot (A : R.Bundle) : Bill A ⊥ 0 := by
  unfold Bill
  rw [A.d_bot,neg_zero,EReal.coe_zero]

@[simp] lemma charge_bot (A : R.Bundle) : charge A ⊥ = 0 := by
  rw [charge,A.d_bot,EReal.toReal_zero,neg_zero]

lemma Debit.nn (h : Debit A) (x) : 0 ≤ charge A x :=
  neg_nonneg.mpr (EReal.toReal_nonpos (h _))

lemma debit (h : ∀ x, A.Rational x → 0 ≤ charge A x) : Debit A := by
  intro x
  by_cases r : A.Rational x
  · specialize h x r
    rw [charge,r.d_eq,EReal.toReal_coe,neg_nonneg] at h
    rw [r.d_eq,← EReal.coe_zero,EReal.coe_le_coe_iff]
    exact h
  · rw [A.d_eq_bot.mpr r]
    exact bot_le

lemma int_push (hf : A.Integral B f) (h : A.Rational x) : B.Rational (f.push x) := by
  obtain ⟨f,rfl⟩ := hf
  exact h.push B f

lemma int_pull (hf : A.Integral B f) (h : B.Rational z) : A.Rational (f.pull z) := by
  obtain ⟨f,rfl⟩ := hf
  exact h.pull A f

lemma exchange (hf : A.Integral B f) (h : A.Rational x) (k : B.Rational z) :
    charge B (f.push x ⊔ z) + charge A (x ⊓ f.pull z) ≤ charge A x + charge B z := by
  have e := hf.exchange x z
  simp only [charge,h.d_eq,k.d_eq,(h.inf (int_pull hf k)).d_eq,
    ((int_push hf h).sup k).d_eq,EReal.toReal_coe,← EReal.coe_add,EReal.coe_le_coe_iff] at e ⊢
  linarith only [e]

lemma bill_inf (d : Debit A) (h : Bill A x p) (k : Bill A y q) :
    Bill A (x ⊓ y) (p+q) := (bill (h.rat.inf k.rat)).weaken (by
  linarith only [submod A h.rat k.rat,d.nn (x ⊔ y),h.bound,k.bound])

lemma bill_sup (d : Debit A) (h : Bill A x p) (k : Bill A y q) :
    Bill A (x ⊔ y) (p+q) := (bill (h.rat.sup k.rat)).weaken (by
  linarith only [submod A h.rat k.rat,d.nn (x ⊓ y),h.bound,k.bound])

lemma bill_iSup [Coherent R] {ι : Type*} [Fintype ι] {X : ι → A.Cut} {p : ι → ℝ}
    (d : Debit A) (h : ∀ i, Bill A (X i) (p i)) : Bill A (⨆ i, X i) (∑ i, p i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction Finset.univ (α:=ι) using Finset.induction_on with
  | empty => rw [Finset.sup_empty,Finset.sum_empty]; exact bill_bot A
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact bill_sup d (h i) ih

lemma bill_push_general (hf : A.Integral B f) (h : Bill A x p) :
    Bill B (f.push x) (p-charge A (x ⊓ f.ker)) := by
  have e := exchange hf h.rat B.rational_bot
  rw [charge_bot,add_zero,sup_bot_eq,Mor.pull_bot] at e
  exact (bill (int_push hf h.rat)).weaken (le_sub_iff_add_le.mpr (e.trans h.bound))

lemma bill_push (hf : A.Integral B f) (d : Debit A) (h : Bill A x p) : Bill B (f.push x) p :=
  (bill_push_general hf h).weaken (sub_le_self _ (d.nn _))


lemma Debit.of_mono (hf : A.Integral B f) (hm : f.Monic) (d : Debit B) : Debit A :=
  debit fun x r =>
    have b := bill_push_general hf (bill r)
    have n := (d.nn _).trans b.bound
    by rwa [hm.ker,inf_bot_eq,charge_bot,sub_zero] at n

lemma fst_int (A B : R.Bundle) : (A.bip B).Integral A bip.fst := ⟨_,A.map_fst B⟩
lemma snd_int (A B : R.Bundle) : (A.bip B).Integral B bip.snd := ⟨_,A.map_snd B⟩

lemma Debit.bip (d : Debit A) (e : Debit B) : Debit (A.bip B) := by
  apply debit
  intro x r
  have n := bill_push_general (fst_int A B) (bill r)
  have k := int_pull (fst_int A B) A.rational_bot
  rw [Mor.pull_bot] at k
  have m := bill_push_general (snd_int A B) (bill (r.inf k))
  erw [inf_assoc,← bip.ker_lift,bip.lift_fst_snd,Mor.ker_aid,inf_bot_eq,
    charge_bot,sub_zero] at m
  linarith only [(d.nn _).trans n.bound,(e.nn _).trans m.bound]

lemma bill_pre (hf : A.Integral B f) (d : Debit B) (h : Bill A x p) (k : Bill B z q) :
    Bill A (x ⊓ f.pull z) (p+q) :=
  (bill (h.rat.inf (int_pull hf k.rat))).weaken (by
    linarith only [exchange hf h.rat k.rat,d.nn (f.push x ⊔ z),h.bound,k.bound])


lemma bill_screen [Coherent R] {ι : Type*} [Fintype ι] {z : ι → B.Cut} {q : ι → ℝ}
    {f : ι → Mor A.gen B.gen} (hf : ∀ i, A.Integral B (f i)) (d : Debit B)
    (h : Bill A x p) (k : ∀ i, Bill B (z i) (q i)) :
    Bill A (x ⊓ ⨅ i, (f i).pull (z i)) (p+∑ i, q i) := by
  classical
  rw [← Finset.inf_univ_eq_iInf]
  induction Finset.univ (α:=ι) using Finset.induction_on with
  | empty => rw [Finset.inf_empty,Finset.sum_empty,inf_top_eq,add_zero]; exact h
  | @insert i s hi ih =>
    rw [Finset.inf_insert,Finset.sum_insert hi,inf_comm ((f _).pull _),← inf_assoc,
      add_comm (q i),← add_assoc]
    exact bill_pre (hf _) d ih (k i)

lemma Bill.tensor [Coherent R] (h : Bill A x p) (k : Bill B z q) :
    Bill (A.tensor B) (x.tensor z) (p * rk z + q * rk x) := by
  apply (bill (h.rat.tensor k.rat)).weaken
  rw [Quote.charge_tensor h.rat k.rat]
  exact add_le_add (mul_le_mul_of_nonneg_right h.bound (rk_nonneg _))
    (mul_le_mul_of_nonneg_right k.bound (rk_nonneg _))

lemma closed_bill [Coherent R] (A : R.Bundle) (p : ℝ) : IsClosed {x | Bill A x p} :=
  (Coherent.usc A).isClosed_preimage _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
