module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-! The interpolation property. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G)

/-- Full codimension at a specified width and profile. -/
def Interp (w : ℝ) (f : Profile G) : Prop :=
  rk (⊤ : (t.T w).Cut) - rk (l.kernel w f) = t.mult * f.mass

/-- Sharp interpolation, including the vanishing criterion. -/
def Interpolates : Prop :=
  ∀ ⦃w : ℝ⦄, 0 ≤ w → ∀ f, rk (l.kernel w f) = t.mult * max (w - f.mass) 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
