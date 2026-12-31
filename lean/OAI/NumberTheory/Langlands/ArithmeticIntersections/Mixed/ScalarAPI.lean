module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Complete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# Scalar offset completion, theorem interface

Proof target `ScalarOffset`. Produces a valid emitter tape (valid places and all
the laws); specifies generic image of evaluation on nonnegative widths and
slot degree on all widths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith} {s : Spindle R} {P : PrimePlaces R} {r : ℝ}

/-- Scalar offset completion theorem. -/
class ScalarOffset : Prop where
  good : ∀ {R : Arith} {s : Spindle R} {P : PrimePlaces R} {r : ℝ},
    s.BoxValid P r → P.Valid → (s.parts P r).Good P r

namespace Spindle.BoxValid

variable [ScalarOffset]

theorem complete_laws (h : s.BoxValid P r) (hp : P.Valid) : (s.complete P r).Laws :=
  (ScalarOffset.good h hp).laws

theorem complete_ev (h : s.BoxValid P r) (hp : P.Valid) (B) {w} (hw : 0 ≤ w) :
    ((s.complete P r).evG B w).range = s.box w B :=
  (ScalarOffset.good h hp).ev B hw

theorem complete_deg (h : s.BoxValid P r) (hp : P.Valid) (B w) {v} (hv : B.mass < v) :
    ((s.complete P r).S B w).deg =
      ((s.X v).d (s.box v B)).toReal - r * B.moment * (w-v) :=
  (ScalarOffset.good h hp).deg B w hv

end Spindle.BoxValid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
