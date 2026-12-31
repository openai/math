module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Search.Ignite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.PrismStrip

/-! # Coprime places collect excess -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Search Place Specialization

variable {R : Arith} [Full R] [LMS.CompletionTheory.{0}]
    {v : R.Place} (s : Specialization v) [s.Good] (A : Row R.B)

private lemma toll (a b : ℝ) (u w : A.bdl.Cut) :
    prismBonus (s.prismSystem A) a b u w ≤ s.excess a b A.bdl u w := by
  unfold prismBonus
  rcases le_total b a with h|h
  · simp_rw [Prism.strip_le_case _ h, inf_idem, sub_self]
    exact s.excess_nonneg ..
  have pt (x : v.Lat A.bdl) : A.dim * rk x.pt = rk x := by
    rw [x.rank_pt, mul_div_cancel₀ _ A.dim_pos.ne']
  apply le_of_eq
  rw [Weight.rk_def, Weight.val_inf, Weight.rk_def, s.strip_prismSystem _ h,
    s.strip_prismSystem _ h, s.strip_prismSystem _ h, ← Lat.pt_inf]
  change A.dim * _ - A.dim * _ = _
  rw [pt, pt]
  rw [strip, strip, strip, ← grow_inf, rank_grow, rank_grow, excess, Good.len_sp']
  ring

open Bundle

public theorem withBonus {J : Type} {p : J → R.Place}
    (h : Pairwise (fun i j => (p i).Coprime (p j)))
    (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good] :
    WithBonus (fun u => -A.bdl.d u) (fun i => (p i).weight)
      (fun i => prismBonus ((s i).prismSystem A)) := by
  apply WithBonus.of_neg A.bdl.d_ne_top
  intro u w S a b
  by_cases hu : A.bdl.d u = ⊥
  · rw [hu, EReal.bot_add, EReal.bot_add]; exact bot_le
  by_cases hw : A.bdl.d w = ⊥
  · rw [hw, EReal.add_bot, EReal.bot_add]; exact bot_le
  rw [← ne_eq, d_ne_bot] at hu hw
  have eq {x} (hx : A.bdl.Rational x) :=
    (EReal.coe_toReal (A.bdl.d_ne_top x) (d_ne_bot.mpr hx)).symm
  rw [eq hu, eq hw, eq (hu.sup hw), eq (hu.inf hw), ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_comm, ← le_sub_iff_add_le, sub_add_eq_sub_sub]
  refine le_trans ?_ (sum_weight_mul_excess_le h s S a b hu hw)
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (toll ..) (p i).weight_pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
