module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill

/-! Staircase billing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Topology.Langlands
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open scoped Ac
variable {R : Arith} {A B : R.Bundle} [Coherent R]


variable {ι : Type*} [LinearOrder ι] {x : ι → A.Cut} {y : ι → B.Cut} {p q : ℝ}
  (mx : Monotone x) (my : Antitone y) (hx : ∀ i, Bill A (x i) p) (hy : ∀ i, Bill B (y i) q)
  (pp : 0 ≤ p)

include mx my hx hy pp

private lemma stairs (s : Finset ι) (z) (l : ∀ i ∈ s, z ≤ y i) :
    let u := s.sup x
    let V := s.sup fun i => (x i).tensor (y i)
    Bill A u p ∧ u.tensor z ≤ V ∧ Bill (A.tensor B) V
      (p*(rk (⊤:B.Cut)-rk z) + charge A u * rk z + q * rk u) := by
  dsimp only
  induction s using Finset.induction_on_max generalizing z with
  | empty =>
    rw [Finset.sup_empty,Finset.sup_empty,Sb.bot_tensor,charge_bot,Sb.rk_bot,
      zero_mul,mul_zero,add_zero,add_zero]
    exact ⟨(bill_bot _).weaken pp,le_rfl,(bill_bot _).weaken
      (mul_nonneg pp (sub_nonneg.mpr (rk_mono le_top)))⟩
  | insert i s hi ih =>
    let V := s.sup fun i => (x i).tensor (y i)
    obtain ⟨a,b,c⟩ := ih (y i) fun j hj => my (hi j hj).le
    have r : s.sup x ≤ x i := Finset.sup_le fun j hj => mx (hi j hj).le
    rw [Finset.sup_insert, sup_eq_left.mpr r, Finset.sup_insert]
    have ly := l i (Finset.mem_insert_self ..)
    refine ⟨hx i,le_sup_of_le_left (Sb.tensor_mono le_rfl ly),?_⟩
    have E : (x i).tensor (y i) ⊓ V = (s.sup x).tensor (y i) := by
      refine le_antisymm ?_ (le_inf (Sb.tensor_mono r le_rfl) b)
      rw [← amb_inf A B,← amb_inf A B]
      refine le_inf (inf_le_right.trans (Finset.sup_le fun j hj => ?_))
        (inf_le_left.trans inf_le_right)
      rw [ambL_eq]
      exact Sb.tensor_mono (Finset.le_sup hj) le_top
    have t := (hx i).rat.tensor (hy i).rat
    apply (bill (t.sup c.rat)).weaken
    have m := submod _ t c.rat
    rw [E,Quote.charge_tensor a.rat (hy i).rat,Quote.charge_tensor (hx i).rat (hy i).rat] at m
    linear_combination m + c.bound
      + mul_le_mul_of_nonneg_right (hy i).bound (sub_nonneg.mpr (rk_mono r))
      + mul_le_mul_of_nonneg_right (hx i).bound (sub_nonneg.mpr (rk_mono ly))

attribute [local instance] RankMetric.supConvergenceClass

lemma bill_stairs (qq : 0 ≤ q) :
    Bill (A.tensor B) (⨆ i, (x i).tensor (y i))
      (p * rk (⊤ : B.Cut) + q * rk (⊤ : A.Cut)) := by
  refine (closed_bill _ _).mem_of_tendsto (tendsto_finset_sup _)
    (.of_forall fun s => ?_)
  obtain ⟨_,_,c⟩ := stairs mx my hx hy pp s ⊥ fun _ _ => bot_le
  rw [Sb.rk_bot, mul_zero, sub_zero, add_zero] at c
  exact c.weaken (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rk_mono le_top) qq))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
