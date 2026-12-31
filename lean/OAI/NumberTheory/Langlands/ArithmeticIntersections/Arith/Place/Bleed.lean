module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel

/-! Full overlap on a sector implies specialization order there. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable [RankQuotients.{0}] [EvalRank] [ChamberGrade]
variable {R : Arith} {u v : R.Place}
variable {A : R.Bundle} {a b : ℝ} {X Y : A.Cut}

namespace Eval
set_option backward.isDefEq.respectTransparency.types false in
private lemma len_of_overlap_full (e : u.Eval) {s : Specialization u} [s.Good]
    (h : e.overlap s (width a b) A X Y = width a b * (A.rank - rk X)) :
    e.len (s.sp a b A X).obj = e.len (s.sp a b A Y ⊔ s.sp a b A X).obj := by
  have E := (e.overlap_full_iff ..).mp h
  have h' := congrArg rk (sup_eq_right.mpr E).symm
  rw [RankPP.rk_eq,RankPP.rk_eq, specCut, specCut, atSp, atSp, ← RawPP.Hom.app_sup,
    RankQuot.len_app, RankQuot.len_app, redLen_apply, redLen_apply] at h'
  exact h'
end Eval

variable [R.GroupingKit] [R.IsDense] [R.Complete] [HaveCanSpec]

theorem SectorOf.bleed (hs : v.SectorOf u)
    (h : ∀ e : u.Eval, e.Picks v →
      e.overlap u.canSpec (width a b) A X Y = width a b * (A.rank - rk X)) :
    v.canSpec.sp a b A Y ≤ v.canSpec.sp a b A X := by
  rw [← hs.canSpec _ _ _ Y, ← hs.canSpec _ _ _ X, ← sup_eq_right]
  symm
  apply Mix.eq_local (v.isLocal_reduce ..) le_sup_right
  intro e
  rw [← Mor.push_sup, hs.len_expand_partOut, hs.len_expand_partOut]
  exact Eval.len_of_overlap_full _ (h _ ((GroupingEval.evalSector hs).picks_expand e))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
