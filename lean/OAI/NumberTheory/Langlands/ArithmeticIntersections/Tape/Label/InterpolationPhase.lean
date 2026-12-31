module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal

/-!
# Phase systems

Paper 1, `transfer:phase`. As for tapes, fullness is a separate predicate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (l : t.Label G) (m : PrimeMotion P G)

/-- Phase system *before* the horizon condition. -/
structure PrePhase : Prop where
  tape : t.Valid
  motion : m.Valid
  label : l.Valid
  separation : l.Separation
  subset : m.retained ⊆ t.uses
  localAt {p} : p ∈ m.retained → l.LocalAt p (m.h p)

/-- Phase system. Fullness `t.Full` is a separate assumption. -/
structure Phase : Prop extends l.PrePhase m where
  horizon : m.Horizon

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
