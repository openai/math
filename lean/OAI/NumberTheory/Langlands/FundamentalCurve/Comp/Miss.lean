module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
import OAI.NumberTheory.Langlands.RankSubScore
public import OAI.NumberTheory.Langlands.ClearRank
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-! Miss estimates and clear corollaries. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Combinatorics.Langlands
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {A D : B.R.Bundle}


lemma miss (a : A.Neutral) (d : D.Neutral) {x y c e} (i : Bill A x c) (j : Bill D y e)
    (f : Mor A.obj D.obj) (s : Span B) (z : s.cuts A) :
    gap z (s.sp A (x ⊓ (A.map D f).pull y)) ≤ gap z (s.sp A x)
      + gap ((s.red.map f).push z) (s.sp D y) + (c+e) := by
  let t : Till A := ⟨D,f,y⟩
  rw [B.R.gap_gc]
  have da : Debit A := a.nonpos
  have dd : Debit t.D := d.nonpos
  apply (gap_triangle z (s.sp A x ⊓ t.toll s) _).trans
  apply add_le_add (gap_inf₂_right ..)
  change gap _ (s.sp A (t.next x)) ≤ _
  rw [gap, inf_eq_right.mpr (t.next_le s x)]
  apply (t.claim_one i.rat j.rat s).trans
  have j' : charge t.D t.y ≤ e := j.bound
  unfold Till.cash
  linarith only [i.bound,j',da.nn (t.next x),dd.nn (t.out x)]

lemma miss_meet (a : A.Neutral) {x y c e} (i : Bill A x c) (j : Bill A y e)
    (s : Span B) (z : s.cuts A) :
    gap z (s.sp A (x ⊓ y)) ≤ gap z (s.sp A x) + gap z (s.sp A y) + (c+e) := by
  simpa only [Bundle.map_aid,Mor.aid_pull,AF.map_aid,Mor.aid_push] using
    miss a a i j (aid _) s z

omit [Venue B] in
lemma clear_iff (a : A.Neutral) (x) : A.Clear x ↔ Bill A x 0 := by
  rw [Bundle.Clear,Bill,neg_zero,EReal.coe_zero]
  exact ⟨fun h => h.ge,fun h => le_antisymm (a.nonpos _) h⟩

lemma bill_top_zero (a : A.Neutral) : Bill A ⊤ 0 :=
  (clear_iff a _).mp a.isRankSub_clear.top_mem

lemma bill_pull (a : A.Neutral) (d : D.Neutral) {y c} (i : Bill D y c) (f : Mor A.obj D.obj) :
    Bill A ((A.map D f).pull y) c := by
  simpa only [zero_add,top_inf_eq] using bill_pre (A.integral_map D f) d.nonpos (bill_top_zero a) i

lemma miss_pull (a : A.Neutral) (d : D.Neutral) {y c} (i : Bill D y c) (f : Mor A.obj D.obj)
    (s : Span B) (z : s.cuts A) :
    gap z (s.sp A ((A.map D f).pull y)) ≤ gap ((s.red.map f).push z) (s.sp D y) + c := by
  simpa only [top_inf_eq,s.top,gap_eq_zero.mpr (le_top (a:=z)),zero_add] using
    miss a d (bill_top_zero a) i f s z

lemma pull_clear (a : A.Neutral) (d : D.Neutral) {y} (i : D.Clear y) (f : Mor A.obj D.obj) :
    A.Clear ((A.map D f).pull y) :=
  (clear_iff a _).mpr (bill_pull a d ((clear_iff d _).mp i) f)

omit [Venue B] in
lemma push_clear (a : A.Neutral) (d : D.Neutral) {x} (i : A.Clear x) (f : Mor A.obj D.obj) :
    D.Clear ((A.map D f).push x) :=
  (clear_iff d _).mpr (bill_push (A.integral_map D f) a.nonpos ((clear_iff a _).mp i))

lemma Span.funnel (s : Span B) (a : A.Neutral) (d : D.Neutral) {y z f} (i : D.Clear y)
    (h : (s.red.map f).push z ≤ s.sp D y) :
    z ≤ s.sp A ((A.map D f).pull y) := by
  have r := miss_pull a d ((clear_iff d _).mp i) f s z
  rw [gap_eq_zero.mpr h,add_zero] at r
  exact gap_eq_zero.mp (le_antisymm r (gap_nonneg ..))

lemma clear_iSup (a : A.Neutral) {ι : Sort*} {x : ι → A.Cut} (h : ∀ i, A.Clear (x i)) :
    A.Clear (⨆ i, x i) := a.isRankSub_clear.iSup_mem h
lemma clear_iInf (a : A.Neutral) {ι : Sort*} {x : ι → A.Cut} (h : ∀ i, A.Clear (x i)) :
    A.Clear (⨅ i, x i) := a.isRankSub_clear.iInf_mem h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
