module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Mechanism
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
public import OAI.NumberTheory.Langlands.Shutter.RedEye

/-! Crossing and shutter transfer through reversal. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo

open CategoryTheory.Langlands
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {E B : Base} {L : ℝ} (y : Duo E B L)

open Reversal.Reflects

lemma transfer [IsDense E.R]
    {p j I K a b c d} (ad : a + d = 0) (bc : b + c = 0)
    (h : Cross p j I K c d) (w)
    (X : (y.e.S I w).Cut) (Y : (y.e.S K w).Cut) :
    (y.t.cross p I K w c d).push
        (B.P.sp p c d _ (y.r.cut X)) ≤ B.P.sp p c d _ (y.r.cut Y) ↔
    (y.e.cross p I K w a b).push (E.P.sp p a b _ Y) ≤ E.P.sp p a b _ X := by
  have : (E.P.spec p).Good := y.places.spec trivial
  have : (B.P.spec p).Good := y.primal.spec trivial
  have hr : y.r.Reflects (E.P.place p) (B.P.place p) := y.dual.prime p
  have e (D : E.R.Bundle) (U : D.Cut) :
      B.P.sp p c d (y.r.bundle D) (y.r.cut U) =
        hr.windowCut ad bc D (E.P.sp p a b D U) :=
    (hr.windowCut_sp_visible _ _ ad bc (IsDense.dense D U)).symm
  have v : y.e.Valid := y.valid _
  erw [e,e,v.reverse_cross hr ad bc h, windowMap_push, windowCut_le_windowCut,
    Mor.push_le_iff]

lemma flip_cross {p j I K a b c d} (ad : a + d = 0) (bc : b + c = 0)
    (h : Cross (L := L) p j I K c d) : Cross p j I K a b := by
  exact ETape.reflect_cross ad bc h

variable [Coherent E.R] (I : Box L) (w : ℝ) (z : Hit)

def lid : Shutter (y.t.S I w).gen where
  lit := y.r.cut (y.shut I w z).dim
  dim := y.r.cut (y.shut I w z).lit
  split := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ←Reversal.cut_inf, ←Reversal.cut_sup]
    rw [(y.shut I w z).split.symm.sup_eq_top,(y.shut I w z).split.symm.inf_eq_bot]
    exact ⟨y.r.cut_top,y.r.cut_bot⟩

lemma lid_iris : (y.lid I w z).iris = y.iris I w z := by
  unfold iris
  apply identify
  · rw [←Contra.map_seq,twice]
  · rw [←Reversal.cut_ker,ker_iris]
    rfl
  · rw [←Reversal.cut_range,range_iris]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
