module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Further emitter tape structure theorems

Theorem interfaces. Part of P1 `toric:tape`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t : ETape P L)

structure DepthLaws : Prop where
  capture (p B) {u w} (h : u ≤ w) :
    (P.place p).CapturesLoss (t.radS p B u w) (B.upperDepth p (w-u))
  /-- Bounds on the cost slope of a rational subquotient. -/
  bounds {B} {c d : t.CutFam B} (ic : c.Invariant) (rc : c.Rational)
      (id : d.Invariant) (rd : d.Rational) (h : c 0 ≤ d 0) :
    (R.rank (d 0).obj - R.rank (c 0).obj) * B.band.lower ≤ d.rate - c.rate ∧
    d.rate - c.rate ≤ (R.rank (d 0).obj - R.rank (c 0).obj) * B.band.upper
  /-- Bounds on the cost slope of a rational cut. -/
  bounds_cut {B} {c : t.CutFam B} (hc : c.Invariant) (hr : c.Rational) :
    R.rank (c 0).obj * B.band.lower ≤ c.rate ∧ c.rate ≤ R.rank (c 0).obj * B.band.upper
  /-- Crude bound on arbitrary cuts. -/
  d_le (p B w) (X : (t.S B w).Cut) :
    (t.S B w).d X ≤ ((R.rank X.obj * B.upperDepth p (max (B.mass - w) 0) : ℝ) : EReal)

structure RankLaws : Prop where
  /-- Generic rank of joint evaluation on disjoint bands. -/
  eval_rank (s : Finset (Box L)) (hd : (s : Set (Box L)).PairwiseDisjoint (·.band.region))
      {w} (hw : 0 ≤ w) :
    R.rank (s.sup (fun B ↦ (t.evG B w).range)).obj = t.mult * min w (∑ B ∈ s, B.mass)
  eval_indep (s : Finset (Box L)) (hd : (s : Set (Box L)).PairwiseDisjoint (·.band.region))
      {w} (hw : ∑ B ∈ s, B.mass ≤ w) :
    s.SupIndep (fun B ↦ (t.evG B w).range)
  eval_monic {B : Box L} {w} (hw : B.mass ≤ w) :
    (t.evG B w).Monic
  eval_epic {B : Box L} {w} (hw : 0 ≤ w) (h : w ≤ B.mass) :
    (t.evG B w).Epic

class DepthAPI : Prop where
  depthLaws {R : Arith} [Full R] {P : PrimePlaces R} {L : ℝ} {t : ETape P L} :
    t.Valid → t.DepthLaws

class RankAPI : Prop where
  rankLaws {R : Arith} [Full R] {P : PrimePlaces R} {L : ℝ} {t : ETape P L} :
    t.Valid → t.RankLaws

namespace Valid

export DepthAPI (depthLaws)
export RankAPI (rankLaws)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
