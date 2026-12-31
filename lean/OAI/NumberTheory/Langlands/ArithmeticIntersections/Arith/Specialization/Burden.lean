module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Debit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.Prism.LossDiamond
import OAI.NumberTheory.Langlands.Prism.LossCompute
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Debit plus loss

At one place, binary excess is covered by the degree surplus, at all
depths and thus in the limit. Consequently for tuples of rational cuts
the *burden* (debit plus weight × addition loss) has diminishing returns
(on any box with independent upper envelope).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [R.Coherent] {v : R.Place}
    {ι : Type*} [Fintype ι]

def burden (s : Specialization v) (A : R.Bundle) (x : ι → A.Cut) : ℝ :=
  A.debit (⨆ i, x i) + v.weight * s.loss A x

variable [R.Excess] {s : Specialization v} [s.Good] {A : R.Bundle}

namespace PrismModel

variable {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}
    {P : Prism A.Cut o} (h : s.PrismModel v.len A P)

include h

lemma overlap_budget {a b : A.Cut} (ha : A.Rational a) (hb : A.Rational b) (d : PosReal) :
    P.overlap d a b ≤
      (A.debit a + A.debit b - (A.debit (a ⊔ b) + A.debit (a ⊓ b))) / v.weight := by
  have ht := sum_weight_mul_excess_le (v := fun _ : Unit => v)
    (fun _ _ ne => False.elim (ne (Subsingleton.elim _ _)))
    (fun _ => s) {()} (fun _ => 0) (fun _ => d) ha hb
  rw [Finset.sum_singleton, Specialization.excess,
    show width 0 d.val = d.val by simp [width,d.property.le]] at ht
  rw [le_div_iff₀' v.weight_pos, ← h.overlap]
  exact ht.trans (by unfold Bundle.debit; exact le_of_eq (by ring))

lemma acute {a b : A.Cut} (ha : A.Rational a) (hb : A.Rational b) :
    P.Acute a b :=
  Prism.acute_of_bound (h.overlap_budget ha hb)

lemma excess_budget {a b : A.Cut} (ha : A.Rational a) (hb : A.Rational b) :
    v.weight * P.excess a b ≤
      A.debit a + A.debit b - (A.debit (a ⊔ b) + A.debit (a ⊓ b)) :=
  (le_div_iff₀' v.weight_pos).mp (Prism.excess_le (h.overlap_budget ha hb))

lemma finite_rational [RankCC Z] {x : ι → A.Cut} (hx : ∀ i, A.Rational (x i)) :
    P.FiniteLoss x := by
  classical
  suffices ∀ t, P.FiniteLoss (Prism.part x t) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Prism.part_empty]
    exact P.proper_bot.finiteLoss
  | insert i t _ ih =>
    refine ih.next_bump (Prism.part_bump _ _ _) ?_
    rw [Prism.part_mem x (Finset.mem_insert_self i t)]
    refine h.acute (Bundle.rational_iSup_finite fun j => ?_) (hx i)
    unfold Prism.part
    split
    · exact hx _
    · exact A.rational_bot

end PrismModel

namespace Prismatic

open Langlands

variable (hp : s.Prismatic v.len)

include hp

lemma finite_rational {x : ι → A.Cut} (hx : ∀ i, A.Rational (x i)) :
    s.FiniteLoss v.len A x := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hp A
  exact (h.finite _).mpr (h.finite_rational hx)

lemma burden_uncross {x y : ι → A.Cut} (hx : ∀ i, A.Rational (x i))
    (hy : ∀ i, A.Rational (y i)) (hi : iSupIndep (x ⊔ y)) :
    s.burden A (x ⊔ y) + s.burden A (x ⊓ y) ≤ s.burden A x + s.burden A y := by
  obtain ⟨_,_,_,_,_,_,P,h⟩ := hp A
  have hm : P.Proper (x ⊔ y) := ⟨hi,h.finite_rational (fun i => (hx i).sup (hy i))⟩
  have ha i := h.acute (hx i) (hy i)
  have he : P.loss (x ⊔ y) + P.loss (x ⊓ y) - P.loss x - P.loss y ≤
      P.excess (⨆ i, x i) (⨆ i, y i) := by
    rw [(hm.loss_uncross ha).2]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => (ha i).excess_nonneg)
  have hd := (mul_le_mul_of_nonneg_left he v.weight_pos.le).trans
    (h.excess_budget (Bundle.rational_iSup_finite hx) (Bundle.rational_iSup_finite hy))
  rw [hi.meet le_sup_left le_sup_right, ← iSup_sup_eq,
    ← h.loss, ← h.loss, ← h.loss, ← h.loss] at hd
  simp only [s.lossAt_len] at hd
  simp only [burden, Pi.sup_apply, Pi.inf_apply]
  linarith only [hd]

end Prismatic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
