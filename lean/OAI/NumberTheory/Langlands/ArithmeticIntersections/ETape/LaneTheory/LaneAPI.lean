module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ColorLane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws

/-!
# Emitter tape lanes theorem interface

Tape slots and cells as good lanes. See also `Lane.LaneBasic` (theorems
on arbitrary lanes).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac

class LaneTheory : Prop where
  good {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L} {q v}
    (ht : t.Laws) (hv : (P.place q).Coprime v) (B) :
    (t.lane B).Good v t.radT q
  cell_good {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L} {F : GField}
    {c : t.Color F} {q v} (ht : t.Laws) (hc : c.Valid)
    (hv : (P.place q).Coprime v) (B s) :
    (c.lane B s).Good v t.radT q
  cell_rad_incl {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L} {F : GField}
    {c : t.Color F} (hc : c.Valid)
    (p B s) {u w} (h : u ≤ w) :
    (c.lane B s).rad p u w ≫ₐ (c.sat B u s).incl =
      (c.sat B w s).incl ≫ₐ t.radS p B u w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
