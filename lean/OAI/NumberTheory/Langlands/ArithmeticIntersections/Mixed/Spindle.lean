module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Node
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# Slots and assembled carriers

Basic data for Paper 1 mixed:diagram, active tapes, and mix of the two
described in the strategy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

/-- Slots for all profiles on each label field. -/
abbrev Spool (X : R.Bundle) := (F : GField) → Profile F.G → X.Cut

/-- Assembled scalar carriers with their slots. -/
structure Spindle (R : Arith) extends Shaft R where
  slot (w : ℝ) : Spool (toShaft.X w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
