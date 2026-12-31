module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Cross-term cap on windows

Upper bound the residual gap of a row interval when bringing in two column
tests, one even as an intersection with the row. The rate depends on column
suffix colength. Used in thin fusion.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)

namespace Mix

private lemma sub_gap {C W : R.C} [IsBundle C] (hw : v.IsLocal W)
    (H : Sb C) (U : Sb W) :
    e.gap ((tLeft C).sub U) (H.tensor U) = e.len (H.quot ⊗ₒ U.obj) := by
  have hu := hw.of_monic U.incl_monic
  have mo := (R.exact_left C).map_monic U.incl_monic
  rw [← via_sub]
  change e.gap ((tLeft C).map U.incl).range _ = _
  rw [← Mor.push_top, e.gap_monic (hu.tensor_left _) (hw.tensor_left _) mo,
    ← e.subrank_gap (hu.tensor_left _), Subrank.gap, top_inf_eq]

  rw [e.subrank_top, tensor_q e hu H, e.subrank_apply, add_sub_cancel_left]

private lemma cap {C W : R.C} [IsBundle C] [SlopeTensor R] (hw : v.IsLocal W)
    (H I : Sb C) (U V : Sb W) :
    e.gap ((tLeft C).sub V)
        ((tLeft C).sub U ⊔ model H W ⊔ ((tLeft C).sub V ⊓ model I W)) ≤
      e.slope (H ⊔ I).quot 0 * e.gap V U := by
  have hu := hw.of_epic U.proj_epic
  have mb (J : Sb C) : J.tensor V ≤ model J W :=
    (Sb.tensor_mono le_rfl le_top).trans (Sb.tensor_top ..).le
  have le : (H ⊔ I).tensor V ⊔ (tLeft C).sub U ≤
      (tLeft C).sub U ⊔ model H W ⊔ ((tLeft C).sub V ⊓ model I W) := by
    rw [Sb.sup_tensor]
    have mr : I.tensor V ≤ (tLeft C).sub V :=
      (Sb.tensor_mono le_top le_rfl).trans (Sb.top_tensor ..).le
    exact sup_le (sup_le ((mb _).trans (le_sup_right.trans le_sup_left))
      ((le_inf mr (mb _)).trans le_sup_right)) (le_sup_left.trans le_sup_left)
  refine (e.gap_mono (hw.tensor_left _) le_rfl le).trans ?_
  rw [← ker_quot C U, ← Mor.pull_push, ← e.gap_gc (hw.tensor_left _) (hu.tensor_left _),
    ← Sb.top_tensor, rect_push, rect_push, Sb.top_tensor, sub_gap e hu, e.gap_length hw]
  exact e.len_le_slope_mul _ (hu.of_monic (Sb.incl_monic _))

end Mix

variable {a b : ℝ}

local notation:max "row" => v.rgt a b
local notation:max "col" => v.lft a b

private lemma trace_gap_quot [TraceKit R] {C : R.C} (H : Sb C) (a b : ℝ) :
    e.trace H.quot (b-a) = e.gap ⊤ ((v.reduce a b).sub H) := by
  rw [← TraceKit.len_reduce, (v.reduce_rightExact a b).sub_eq_ker_proj, ← Mor.pull_bot,
    ← e.gap_gc (v.isLocal_reduce ..) (v.isLocal_reduce ..), Mor.push_top,
    ((v.reduce_rightExact a b).map_epic H.proj_epic).range,
    ← e.subrank_gap (v.isLocal_reduce ..), Subrank.gap, top_inf_eq,
    e.subrank_bot, sub_zero, e.subrank_top]

private lemma slope_col [SlopeKit R] {C : R.C} {H : Sb C} {r : ℝ}
    (hab : a < b)
    (hr : ∀ c, a ≤ c → c ≤ b →
      e.gap ⊤ ((v.slide a b c b C).push ((v.reduce a b).sub H)) ≤ r * (b-c)) :
    e.slope H.quot 0 ≤ r := by
  refine le_of_tendsto (e.tendsto_trace_div _) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with d hd
  rw [div_le_iff₀ hd.1, ← sub_sub_cancel b d, trace_gap_quot e]
  have k := hr (b-d) (by linarith [hd.2]) (by linarith [hd.1])
  unfold AF.sub at *
  rwa [← Mor.range_seq, Place.slide_nat, (v.slide_suffix_epic (by linarith [hd.2]) _ _).range_seq] at k

/-- Two-test cap on windows. -/
public lemma Place.Eval.window_cap [SlopeTensor R] (C S : R.Bundle)
    (X Y : Sb (v.reduce a b C.obj)) (U V : Sb (v.reduce a b S.obj)) (r : ℝ)
    (hr : ∀ c, a ≤ c → c ≤ b →
      e.gap ⊤ ((v.slide a b c b C.obj).push (X ⊔ Y)) ≤ r * (b-c)) :
    e.gap (row C S V)
      (row C S U ⊔ col C S X ⊔ (row C S V ⊓ col C S Y)) ≤
        r * e.gap V U := by
  obtain ⟨H,rfl⟩ := v.reduce_image a b X
  obtain ⟨I,rfl⟩ := v.reduce_image a b Y
  have loc := v.isLocal_reduce a b S.obj
  rw [Place.via_lft_image, Place.via_lft_image, Sb.tensor_top, Sb.tensor_top]
  unfold Place.rgt
  rw [← (tAssoc ..).inv_monic.push_inf, ← Mor.push_sup, ← Mor.push_sup,
    e.gap_monic (loc.tensor_left _) (v.isLocal_reduce ..) (tAssoc ..).inv_monic]
  refine (Mix.cap e loc H I U V).trans ?_
  rcases lt_or_ge a b with lt|le
  · rw [← (v.reduce_rightExact a b).sub_sup] at hr
    exact mul_le_mul_of_nonneg_right (slope_col e lt hr) (e.gap_nonneg loc ..)
  · have h : V ≤ U := by
      rw [← V.range_incl, (v.reduce_isZero le _).eq_to V.incl, Mor.range_zero]
      exact bot_le
    rw [e.gap_of_le h, mul_zero, mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
