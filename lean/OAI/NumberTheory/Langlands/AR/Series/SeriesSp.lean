module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesLimit
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Specialization in the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

open Filter hiding map_top

variable {I J : Type} {n : I → ℝ} (s : Series n J) [Serre.Available.{0}]
variable (v : I) {X Y : s.rows.cat}

/-- Specialize on representatives. -/
def repSp (x : ∀ i, Sb ((s.R i).gen (s.eval i X))) (a b : ℝ) : Sb (s.win v X a b) :=
  s.w v X a b (fun i => (s.R i).sp v (x i) a b)

theorem rk_repSp (x : ∀ i, Sb ((s.R i).gen (s.eval i X))) (a b : ℝ) :
    rk (s.repSp v x a b) = max (b - a) 0 * rk (s.g X x) := by
  refine tendsto_nhds_unique ((s.w v X a b).tendsto_rk _) ?_
  simp only [rk_sp]
  simp_rw [mul_left_comm (s.k _)]
  exact tendsto_const_nhds.mul ((s.g X).tendsto_rk x)

theorem gap_repSp (x y : ∀ i, Sb ((s.R i).gen (s.eval i X))) (a b : ℝ) :
    gap (s.repSp v x a b) (s.repSp v y a b) ≤
      max (b - a) 0 * gap (s.g X x) (s.g X y) := by
  refine le_of_tendsto_of_tendsto' ((s.w v X a b).tendsto_gap _ _)
    (tendsto_const_nhds.mul ((s.g X).tendsto_gap x y)) (fun i => ?_)
  rw [mul_left_comm _ (s.k i)]
  exact mul_le_mul_of_nonneg_left ((s.R i).gap_sp ..) (s.pos i).le

theorem repSp_le {x y} (h : s.g X x ≤ s.g X y) (a b : ℝ) :
    s.repSp v x a b ≤ s.repSp v y a b := by
  have e := s.gap_repSp v x y a b
  rwa [gap_eq_zero.mpr h, mul_zero, gap_nonpos] at e

def sp (U : Sb (s.gen X)) : ∀ a b, Sb (s.win v X a b) :=
  s.repSp v (s.g_surj X U).choose

theorem sp_g (x) (a b : ℝ) :
    s.sp v (s.g X x) a b = s.w v X a b (fun i => (s.R i).sp v (x i) a b) :=
  le_antisymm (s.repSp_le v (s.g_surj X _).choose_spec.le ..)
    (s.repSp_le v (s.g_surj X _).choose_spec.ge ..)

theorem sp_mono {U V : Sb (s.gen X)} (h : U ≤ V) (a b : ℝ) :
    s.sp v U a b ≤ s.sp v V a b :=
  s.repSp_le v ((s.g_surj X U).choose_spec.le.trans
    (h.trans (s.g_surj X V).choose_spec.ge)) ..

theorem rk_sp (U : Sb (s.gen X)) (a b : ℝ) :
    rk (s.sp v U a b) = max (b - a) 0 * rk U := by
  rw [sp, rk_repSp, (s.g_surj X U).choose_spec]

theorem sp_top (a b : ℝ) : s.sp v (⊤ : Sb (s.gen X)) a b = ⊤ := by
  rw [← map_top (s.g X), sp_g]
  simpa only [Pi.top_apply, AR.sp_top] using! (map_top (s.w v X a b))

theorem sp_natural (f : Mor X Y) {U V} (hf : (s.gen.map f).push U ≤ V) (a b : ℝ) :
    (((s.win v).map f).seg a b).push (s.sp v U a b) ≤ s.sp v V a b := by
  apply le_trans _ (s.sp_mono v hf a b)
  obtain ⟨x, rfl⟩ := s.g_surj X U
  rw [← s.g_push, sp_g, sp_g, ← s.w_push]
  exact (s.w v Y a b).mono (Eventually.of_forall fun i => (s.R i).sp_natural v _ le_rfl a b)

theorem sp_strict (U : Sb (s.gen X)) :
    Win.Strict (s.win v X) (s.sp v U) (rk U) := by
  obtain ⟨x, rfl⟩ := s.g_surj X U
  constructor
  · intro a b c d h k
    rw [sp_g, sp_g, ← s.w_push_ch]
    exact (s.w v X c d).mono (Eventually.of_forall fun i => ((s.R i).sp_strict v _).isSub h k)
  · intro a b c h k
    rw [sp_g, sp_g, ← s.w_pull_ch]
    exact congrArg _ (funext fun i => ((s.R i).sp_strict v _).pull h k)
  · intro a b c h k
    rw [sp_g, sp_g, ← s.w_push_ch]
    exact congrArg _ (funext fun i => ((s.R i).sp_strict v _).push h k)
  · intro a b h
    rw [← Sb.rk_eq, rk_sp, max_eq_left (sub_nonneg.mpr h)]

theorem win_law (X : s.rows.cat) :
    Win.Law (s.win v X) (len _ (s.gen X)) where
  zero h := by
    rw [← (s.locPlan v).map_aid, ← (s.locPlan v).map_zero]
    exact (s.locPlan v).map_congr _ _ fun i => ((s.R i).win_law v _).zero h
  cut h k := by
    rw [win_ch, win_ch]
    exact (s.locPlan v).map_short _ _ _ (Eventually.of_forall fun i =>
      ((s.R i).win_law v _).cut h k)
  len h := by
    rw [← Sb.rk_top, ← sp_top, rk_sp, max_eq_left (sub_nonneg.mpr h), Sb.rk_top]

end OAI.NumberTheory.Langlands.AR.Series
