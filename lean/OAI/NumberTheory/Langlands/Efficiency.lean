module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Fixed (generic) cuts and crossing efficiency (API)

A *fixed* cut is stable under comparing radices. One slot at one width suffices.
For such a cut we have the crossing efficiency of M-stable, in fact pointwise at
evaluations. No band-splitting hypothesis; and we will also see (under density)
that band splitting is automatic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.Tape

open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable (t : Tape P L) (X : Box L) (w : ℝ)

/-- Invariant under comparing radices. -/
def Fixed (U : (t.S X w).Cut) : Prop :=
  ∀ ⦃p q⦄, p ∈ t.uses → q ∈ t.uses → ∀ ⦃v⦄, w ≤ v →
    (t.radSG p X w v).push U = (t.radSG q X w v).push U


/-- Crossed image of a cut. -/
abbrev crossed (p : Nat.Primes) (X Y : Box L) (w a b : ℝ)
    (U : (t.S X w).Cut) : Sb (P.reduce p a b (t.S Y w).obj) :=
  (t.cross p X Y w a b).push (P.sp p a b (t.S X w) U)

end ArithmeticIntersections.Tape

namespace FundamentalCurve.Fuse

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

structure CrossingBound (t : Tape P L) (p : Nat.Primes) (X Y : Box L) (a b z : ℝ) : Prop where
  eval (w : ℝ) (e : (P.place p).Eval) {U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) :
    e.gap (t.crossed p X Y w a b U) (t.crossed p X Y w a b V) ≤
      z * X.band.upper * gap U V
  len (w : ℝ) {U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) :
    (P.place p).len (t.crossed p X Y w a b U).obj -
    (P.place p).len (t.crossed p X Y w a b U ⊓ t.crossed p X Y w a b V).obj ≤
      z * X.band.upper * gap U V

structure FixedLaws (t : Tape P L) : Prop where
  bot (X w) : t.Fixed X w ⊥
  top (X w) : t.Fixed X w ⊤
  inf {X w U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) : t.Fixed X w (U ⊓ V)
  sup {X w U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) : t.Fixed X w (U ⊔ V)
  radix {p} (hp : p ∈ t.uses) (X) {w v} (hw : w ≤ v) (U) :
    t.Fixed X v ((t.radSG p X w v).push U) ↔ t.Fixed X w U
  res_push {X Y} (hy : Y ≤ X) {w U} (h : t.Fixed X w U) :
    t.Fixed Y w ((t.resG X Y w).push U)
  res_pull {X Y} (hy : Y ≤ X) {w V} (h : t.Fixed Y w V) :
    t.Fixed X w ((t.resG X Y w).pull V)
  bound {p j X Y a b} (hp : p ∈ t.uses) (h : Cross p j X Y a b)
      {z : ℝ} (hz : 0 ≤ z) (hb : b - a ≤ Y.lowerDepth p z) :
    CrossingBound t p X Y a b z

class EfficiencyAPI : Prop where
  fixed {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ}
    {t : Tape P L} : t.Valid → FixedLaws t

/-- Automatic independence on two nonoverlapping band restrictions (possibly
shrinking ages as well). -/
class SplitAPI : Prop extends EfficiencyAPI where
  split {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L : ℝ}
      {t : Tape P L} (ht : t.Valid) {X Y Z} (hY : Y ≤ X) (hZ : Z ≤ X)
      (hle : Y.band.hi ≤ Z.band.lo) {w U} (h : t.Fixed X w U) :
    (t.resG X Y w).push (U ⊓ (t.resG X Z w).ker) = (t.resG X Y w).push U

end FundamentalCurve.Fuse
end OAI.NumberTheory.Langlands
