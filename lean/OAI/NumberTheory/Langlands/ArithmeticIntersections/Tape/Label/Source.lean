module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-! A labeled tape as an abstract kernel source. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

abbrev source (l : t.Label G) : KernelSource R G where
  toTapeSource := t.toTapeSource
  ker := l.kernel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
