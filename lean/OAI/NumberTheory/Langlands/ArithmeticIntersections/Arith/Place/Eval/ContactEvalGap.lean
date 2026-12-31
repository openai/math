module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI

/-! Connecting overlap with tangent gap. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Filter Topology

variable {R : Arith} {v : Place R} [RankQuotients.{0}]
    (e : v.Eval) (s : Specialization v) (A : R.Bundle)

set_option backward.isDefEq.respectTransparency.types false in
theorem gap_specCut (a b : ℝ) (X Y : A.Cut) :
    Langlands.gap (e.specCut s a b A X) (e.specCut s a b A Y) =
      e.gap (s.sp a b A X) (s.sp a b A Y) := by
  rw [Langlands.gap, RankPP.rk_eq, RankPP.rk_eq, specCut, specCut, atSp, atSp,
    ← RawPP.Hom.app_inf, RankQuot.len_app, RankQuot.len_app, redLen_apply, redLen_apply]
  rfl

variable [TangentAPI] [s.Good]

set_option backward.isDefEq.respectTransparency.types false in
theorem gap_specCut_eq (a b : ℝ) (X Y : A.Cut) :
    Langlands.gap (e.specCut s a b A X) (e.specCut s a b A Y) =
      width a b * e.winGap s A (width a b) X Y := by
  rw [gap_specCut, winGap_duration]

set_option backward.isDefEq.respectTransparency.types false in
theorem dist_specCut_eq (a b : ℝ) (X Y : A.Cut) :
    dist (e.specCut s a b A X) (e.specCut s a b A Y) =
      width a b * e.winDist s A (width a b) X Y := by
  rw [dist_eq_rdist, rdist, gap_specCut_eq, gap_specCut_eq, ← mul_add]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_div [EvalRank] (X Y : A.Cut) {d : ℝ} (hd : 0 < d) :
    e.overlap s d A X Y / d = A.rank - rk Y - e.winGap s A d X Y := by
  rw [overlap_eq, div_eq_iff hd.ne']
  have hw : width (-d) 0 = d := by simp [width, hd.le]
  have h₁ := e.gap_specCut_eq s A (-d) 0 X Y
  have h₂ := e.codim_specCut s (-d) 0 A Y
  rw [hw, gap_eq] at h₁
  rw [hw, Langlands.gap, top_inf_eq] at h₂
  rw [Langlands.gap, top_inf_eq]
  linarith

theorem tendsto_overlap_div [EvalRank] (X Y : A.Cut) :
    Tendsto (fun d => e.overlap s d A X Y / d) (𝓝[>] 0)
      (𝓝 (A.rank - rk Y - e.tanGap s A X Y)) := by
  refine (tendsto_const_nhds.sub (e.tendsto_tanGap s A X Y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (e.overlap_div _ _ _ _ hd).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
