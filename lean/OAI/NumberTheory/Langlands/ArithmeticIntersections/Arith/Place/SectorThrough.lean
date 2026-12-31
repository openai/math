module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail

/-!
# Through a sector window

Sector version of testing a shift containment via evaluations.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u v : R.Place}
variable {X : R.C} {a b : ℝ}

private theorem cut_push (v : R.Place) (d : ℝ) (U : Sb X) :
    (v.cutTail d X).push U = (v.reduce (-d) 0).sub U := by
  conv_lhs => rw [← U.range_incl]
  rw [← Mor.range_seq, v.cutTail_nat, (v.cutTail_epic _ _).range_seq]
  rfl

public theorem reduce_le_iff (v : R.Place) (A : R.Bundle) {d : ℝ} (hd : 0 ≤ d)
    (U V : Sb A.obj) :
    (v.reduce (-d) 0).sub U ≤ (v.reduce (-d) 0).sub V ↔
      U ≤ V ⊔ A.shadow (v.path (-d) +ᵥ A.form) := by
  rw [← cut_push, ← cut_push, Mor.push_le_iff, Mor.pull_push]
  rw [← (v.cutTail_exact hd _).range, v.range_lower (neg_nonpos.mpr hd)]
  rfl

namespace SectorOf
variable [Grouping R]

private theorem push_reduce (hp : v.SectorOf u) (U : Sb X) :
    (u.partOut v a b X).push ((u.reduce a b).sub U) = (v.reduce a b).sub U := by
  change (u.partOut v a b X).push ((u.reduce _ _).map U.incl).range = _
  rw [← Mor.range_seq, u.partOut_natural, (hp.partOut_epic _ _ _).range_seq]
  rfl

variable [GroupingEval R]

private theorem push_le (hp : v.SectorOf u)
    {U V : Sb (u.reduce a b X)} (h : ∀ e : v.Eval,
      (e.expand u).len (U ⊔ V).obj = (e.expand u).len V.obj) :
    (u.partOut v a b X).push U ≤ (u.partOut v a b X).push V := by
  rw [← sup_eq_right]
  symm
  apply Mix.eq_local (v.isLocal_reduce ..) le_sup_right
  intro e
  rw [← Mor.push_sup, hp.len_expand_partOut, hp.len_expand_partOut, h]

public theorem through [RankQuotients.{0}] (hp : v.SectorOf u)
    (A : R.B) {d : ℝ} (hd : 0 ≤ d)
    (U V : Sb A.obj)
    (h : ∀ e : v.Eval,
      (e.expand u).Q (-d) 0 (X := A) ((u.reduce (-d) 0).sub U) ≤
      (e.expand u).Q (-d) 0 (X := A) ((u.reduce (-d) 0).sub V)) :
    U ≤ V ⊔ A.shadow (v.path (-d) +ᵥ A.form) := by
  rw [← v.reduce_le_iff A hd, ← hp.push_reduce, ← hp.push_reduce]
  apply hp.push_le
  intro e
  have hg := ((e.expand u).Q _ _).le_iff.mp (h e)
  rw [RawPP.Length.gap_eq, sub_eq_zero] at hg
  exact hg

end SectorOf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
