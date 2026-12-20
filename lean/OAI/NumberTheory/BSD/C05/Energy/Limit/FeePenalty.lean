module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-!
# Cut charges and penalties

Bridges Degree.`fee` and Degree.`penalize`.
In one direction, charging cuts is equivalent to penalizing
by `ofFamily` the same cuts and shifting degrees by total weight.
Conversely an arbitrary penalty can be enumerated to express
penalized degrees and pressures in terms of finite families of charges,
with formulas compatible with pushing along a map of target cuts.
-/

set_option autoImplicit false

public section
open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.Degree
open Penalty

variable {L ι α : Type*} [RankLat L] (D : Degree L) {x y : L}

/-! ## Family of cut charges as a penalty -/

section
variable [Fintype ι] (V : ι → L) (a : ι → ℝ)

lemma cost_eq_sub_receipt (x : L) :
    (ofFamily a V).cost x = volumeFee a * len x - receipt V a x := by
  rw [ofFamily_cost, volumeFee, receipt, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gap_eq, mul_sub]

lemma fee_eq_penalize :
    D.fee V a = (D.penalize (ofFamily a V)).shift (volumeFee a) := by
  ext x hx
  · rfl
  rw [D.d_fee_eq _ _ hx, (D.penalize _).d_shift hx, D.d_penalize hx, cost_eq_sub_receipt]
  ring

lemma penalize_ofFamily :
    D.penalize (ofFamily a V) = (D.fee V a).shift (-volumeFee a) := by
  ext x hx
  · rfl
  rw [D.d_penalize hx, (D.fee _ _).d_shift hx, D.d_fee_eq _ _ hx, cost_eq_sub_receipt]
  ring

private lemma between_shift (hx : D.reg x) (hxy : x ≤ y) (s t : ℝ) :
    (D.shift t).callBetween x y s = D.callBetween x y (s-t) := by
  have h := D.pressureBetween_shift hx hxy t (-s) 0
  rw [pressureBetween_zero, pressureBetween_zero, neg_neg, neg_add_rev, neg_neg] at h
  exact h

lemma callBetween_fee_eq_pressure (hx : D.reg x) (hxy : x ≤ y) (s : ℝ) :
    (D.fee V a).callBetween x y s =
      D.pressureBetween x y (volumeFee a - s) (ofFamily a V) := by
  rw [fee_eq_penalize, pressureBetween, (D.penalize _).between_shift hx hxy, neg_sub]

lemma call_fee_eq_pressure (s : ℝ) :
    (D.fee V a).call s = D.pressure (volumeFee a - s) (ofFamily a V) :=
  D.callBetween_fee_eq_pressure _ _ D.reg_bot bot_le _

lemma pressureBetween_ofFamily (hx : D.reg x) (hxy : x ≤ y) (t : ℝ) :
    D.pressureBetween x y t (ofFamily a V) =
      (D.fee V a).callBetween x y (volumeFee a - t) := by
  rw [D.callBetween_fee_eq_pressure _ _ hx hxy, sub_sub_cancel]

lemma pressure_ofFamily (t : ℝ) :
    D.pressure t (ofFamily a V) = (D.fee V a).call (volumeFee a - t) :=
  D.pressureBetween_ofFamily _ _ D.reg_bot bot_le _

end

/-! ## Penalty as a family of cut charges -/

section push
variable (p : Penalty α) (f : α → L)

lemma volumeFee_weight : volumeFee p.weight = p.mass := by
  rw [volumeFee_eq (show 0 ≤ p.weight from p.weight_nonneg), mass, sum_eq_sum_idx]
  simp

lemma penalize_push_eq_ofFamily :
    D.penalize (p.push f) = D.penalize (ofFamily p.weight (f ∘ p.target)) := by
  apply penalize_congr
  intro x _
  rw [push_cost, sum_eq_sum_idx, ofFamily_cost]
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (p.weight_nonneg i)]; rfl

lemma penalize_push_eq_fee :
    D.penalize (p.push f) =
      (D.fee (f ∘ p.target) p.weight).shift (-p.mass) := by
  rw [penalize_push_eq_ofFamily, penalize_ofFamily, volumeFee_weight]

lemma pressureBetween_push_eq_fee (hx : D.reg x) (hxy : x ≤ y) (t : ℝ) :
    D.pressureBetween x y t (p.push f) =
      (D.fee (f ∘ p.target) p.weight).callBetween x y (p.mass - t) := by
  rw [pressureBetween, penalize_push_eq_fee, (D.fee _ _).between_shift hx hxy]
  congr 1
  ring

lemma pressure_push_eq_fee (t : ℝ) :
    D.pressure t (p.push f) =
      (D.fee (f ∘ p.target) p.weight).call (p.mass - t) :=
  D.pressureBetween_push_eq_fee _ _ D.reg_bot bot_le _

end push

variable (p : Penalty L)

lemma penalize_eq_fee :
    D.penalize p = (D.fee p.target p.weight).shift (-p.mass) := by
  simpa using D.penalize_push_eq_fee p id

lemma pressureBetween_eq_fee (hx : D.reg x) (hxy : x ≤ y) (t : ℝ) :
    D.pressureBetween x y t p =
      (D.fee p.target p.weight).callBetween x y (p.mass - t) := by
  simpa using D.pressureBetween_push_eq_fee p id hx hxy t

lemma pressure_eq_fee (t : ℝ) :
    D.pressure t p =
      (D.fee p.target p.weight).call (p.mass - t) :=
  D.pressureBetween_eq_fee _ D.reg_bot bot_le _

end OAI.NumberTheory.BSD.Degree
