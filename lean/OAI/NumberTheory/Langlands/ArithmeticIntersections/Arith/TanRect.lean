module

public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.RankMono.TightGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# More tangent identities on rectangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable {R : Arith} {v : R.Place}
variable (e : v.Eval) (s : Specialization v) [s.Good] (C S : R.Bundle)

namespace Place.Eval

variable [TangentAPI]

theorem tanGap_meets_le {X Y Z W U V} (le : X ≤ Y ⊓ Z) (h : ∀ a b, s.sp a b C W =
    s.sp a b C U ⊓ s.sp a b C V) :
    e.tanGap s C X W ≤ e.tanGap s C Y U + e.tanGap s C Z V := by
  apply le_of_tendsto_of_tendsto (e.tendsto_tanGap ..)
    ((e.tendsto_tanGap ..).add (e.tendsto_tanGap ..))
  filter_upwards [self_mem_nhdsWithin] with d hd
  unfold winGap
  rw [← add_div, h]
  apply div_le_div_of_nonneg_right _ (show 0 < d from hd).le
  let r := e.subrank (v.isLocal_reduce (-d) 0 C.obj)
  exact (r.gap_mono (le_inf (s.sp_mono _ _ _ (le.trans inf_le_left))
    (s.sp_mono _ _ _ (le.trans inf_le_right)))
    le_rfl).trans ((le_add_of_nonneg_left (r.gap_nonneg ..)).trans (r.gap_sup_inf ..))

theorem tanGap_of_sup [EvalRank] {Y Z}
    (h : ∀ a b, s.sp a b C Y ⊔ s.sp a b C Z = s.sp a b C (Y ⊔ Z)) :
    e.tanGap s C Y Z = Langlands.gap Y Z := by
  apply tendsto_nhds_unique_of_eventuallyEq (e.tendsto_tanGap ..) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [winGap,e.gap_eq (v.isLocal_reduce ..), h,e.len_sp,e.len_sp,
    Langlands.gap_eq,← mul_sub]
  simp only [width, zero_sub, neg_neg, max_eq_left hd.le]
  exact mul_div_cancel_left₀ _ hd.ne'

theorem tanGap_of_le' {Y Z} (hle : Y ≤ Z) : e.tanGap s C Y Z = 0 :=
  le_antisymm ((e.tanGap_bound ..).trans (by simp [Langlands.gap, inf_eq_left.mpr hle]))
    (e.tanGap_nonneg ..)

theorem tanGap_clear [EvalRank] {Y Z}
    (hc : C.Neutral) (hy : C.Clear Y) (hz : C.Clear Z) :
    e.tanGap s C Y Z = Langlands.gap Y Z := by
  unfold Bundle.Clear at hy hz
  have y := Bundle.d_ne_bot.mp (hy ▸ (by simp) : C.d Y ≠ ⊥)
  have z := Bundle.d_ne_bot.mp (hz ▸ (by simp) : C.d Z ≠ ⊥)
  have bound (X) : C.rd X ≤ 0 := EReal.toReal_nonpos (hc.nonpos X)
  have sat := y.sat_sup_of_rd_le z (by
    simpa only [Bundle.rd,hy,hz,EReal.toReal_zero] using
      add_le_add (bound (Y ⊔ Z)) (bound (Y ⊓ Z)))
  refine e.tanGap_of_sup s C fun a b => ?_
  rw [s.sp_of_sat _ _ y, s.sp_of_sat _ _ z, s.sp_of_sat _ _ (y.sup z),
    ← (v.reduce_rightExact ..).sub_sup, sat]

end Place.Eval

local notation:max "L" => AF.sub (tRight S.gen)
local notation:max "D" => AF.sub (tLeft C.gen)

theorem Specialization.sp_union (a b : ℝ) (Y : C.Cut) (U : S.Cut) :
    s.sp a b (C.tensor S) (L Y ⊔ D U) =
      v.lft a b C S (s.sp a b C Y) ⊔ v.rgt a b C S (s.sp a b S U) := by
  rw [← s.sp_lft,← s.sp_rgt,Sb.tensor_top,Sb.top_tensor]
  apply (s.spMono ..).sup_of_inf
  change s.sp a b _ _ ⊓ s.sp _ _ _ _ = s.sp _ _ _ _
  rw [← Sb.tensor_eq_inf,s.sp_rect,Sb.tensor_top,Sb.top_tensor]

namespace Place.Eval

variable [SpCylAPI]

theorem tanGap_union (Y Z : C.Cut) (U : S.Cut) :
    e.tanGap s (C.tensor S) (L Y ⊔ D U) (L Z ⊔ D U) =
      (S.rank - rk U) * e.tanGap s C Y Z := by
  refine tendsto_nhds_unique_of_eventuallyEq (e.tendsto_tanGap ..)
    ((e.tendsto_tanGap ..).const_mul _) (Eventually.of_forall fun d => ?_)
  change e.winGap .. = _ * e.winGap ..
  rw [winGap, winGap,s.sp_union,s.sp_union,sup_comm,sup_comm (v.lft _ _ _ _ (s.sp _ _ _ Z)),
    (SpCylAPI.family s _ _ S C).right.gap_sup,mul_div_assoc]

theorem tanGap_tensor (Y Z : C.Cut) (U : S.Cut) :
    e.tanGap s (C.tensor S) (Y.tensor U) (Z.tensor U) = rk U * e.tanGap s C Y Z := by
  refine tendsto_nhds_unique_of_eventuallyEq (e.tendsto_tanGap ..)
    ((e.tendsto_tanGap ..).const_mul _) (Eventually.of_forall fun d => ?_)
  change e.winGap .. = _ * e.winGap ..
  rw [winGap, winGap,s.sp_tensor,s.sp_tensor,inf_comm,inf_comm (v.lft _ _ _ _ (s.sp _ _ _ Z)),
    (SpCylAPI.family s _ _ S C).right.gap_inf,mul_div_assoc]

end Place.Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
