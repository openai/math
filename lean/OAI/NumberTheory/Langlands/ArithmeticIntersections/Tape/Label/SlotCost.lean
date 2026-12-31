module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient

/-!
# Reading energy from slot degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G)

/-- Regular lower semicontinuous profile. -/
def RegularLSC (f : Profile G) : Prop :=
  l.Regular f ∧ LowerSemicontinuous f.toFun

/-- The cost read at a broad width, extrapolated to critical width.
Used on regular lower semicontinuous profiles. -/
def slotCost (f : Profile G) : ℝ :=
  (l.slots.slot (f.mass+1) f).deg / t.mult - f.moment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
