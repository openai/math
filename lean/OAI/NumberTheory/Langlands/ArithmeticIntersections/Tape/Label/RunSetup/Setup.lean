module

public import OAI.NumberTheory.Langlands.Pennant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Setting for vertical renewal

Lie phase of multiplier one, in a full trimmed arithmetic complete for
forms. We don't require additional number-field realizations or EC here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]

/-- Standing hypotheses for renewal. -/
structure RunSetup (l : t.Label G) (m : PrimeMotion P G) : Prop extends l.UnitPhase m where
  arith : Arith.Full R
  trimmed : R.Trimmed
  form : R.FormComplete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
