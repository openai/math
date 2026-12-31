module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesBase
public import OAI.NumberTheory.Langlands.UFrame.ScaleRank

/-!
# Transport of subobjects in a limit series

`s.g X`, `s.w v X a b` are rank limit maps for the generic fiber and
window, respectively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

open Filter

variable {I J : Type} {n : I → ℝ} (s : Series n J) [Serre.Available.{0}]

def g (X : s.rows.cat) : RankLimit s.U
    (fun i => Sb ((s.R i).gen (s.eval i X))) s.k (Sb (s.gen X)) :=
  s.U.scaleRank s.k s.pos _ (s.gen X)

def w (v : I) (X : s.rows.cat) (a b : ℝ) : RankLimit s.U
    (fun i => Sb ((s.R i).win v (s.eval i X) a b)) s.k (Sb (s.win v X a b)) :=
  s.U.scaleRank s.k s.pos _ (s.win v X a b)

theorem g_apply (X x) : s.g X x = s.genPlan.sub (s.gen X) x := rfl

theorem w_apply (v X a b x) :
    s.w v X a b x = (s.locPlan v).sub (s.win v X a b) x := rfl

theorem g_surj (X) : Function.Surjective (s.g X) :=
  s.genPlan.sub_surjective _

theorem w_surj (v X a b) : Function.Surjective (s.w v X a b) :=
  (s.locPlan v).sub_surjective _

variable {X Y : s.rows.cat}

theorem g_push (f : Mor X Y) (x) :
    s.g Y (fun i => ((s.R i).gen.map ((s.eval i).map f)).push (x i)) =
      (s.gen.map f).push (s.g X x) := by
  rw [g_apply, g_apply, gen_map, ← ULPlan.sub_push]

theorem g_pull (f : Mor X Y) (x) :
    s.g X (fun i => ((s.R i).gen.map ((s.eval i).map f)).pull (x i)) =
      (s.gen.map f).pull (s.g Y x) := by
  rw [g_apply, g_apply, gen_map, ← ULPlan.sub_pull]

theorem w_push (v a b) (f : Mor X Y) (x) :
    s.w v Y a b (fun i => ((((s.R i).win v).map ((s.eval i).map f)).seg a b).push (x i)) =
      (((s.win v).map f).seg a b).push (s.w v X a b x) := by
  rw [w_apply, w_apply, win_map, ← ULPlan.sub_push]

theorem w_pull (v a b) (f : Mor X Y) (x) :
    s.w v X a b (fun i => ((((s.R i).win v).map ((s.eval i).map f)).seg a b).pull (x i)) =
      (((s.win v).map f).seg a b).pull (s.w v Y a b x) := by
  rw [w_apply, w_apply, win_map, ← ULPlan.sub_pull]

theorem w_push_ch (v X a b c d) (x) :
    s.w v X c d (fun i => (((s.R i).win v (s.eval i X)).ch a b c d).push (x i)) =
      ((s.win v X).ch a b c d).push (s.w v X a b x) := by
  rw [w_apply, w_apply, win_ch, ← ULPlan.sub_push]

theorem w_pull_ch (v X a b c d) (x) :
    s.w v X a b (fun i => (((s.R i).win v (s.eval i X)).ch a b c d).pull (x i)) =
      ((s.win v X).ch a b c d).pull (s.w v X c d x) := by
  rw [w_apply, w_apply, win_ch, ← ULPlan.sub_pull]

end OAI.NumberTheory.Langlands.AR.Series
