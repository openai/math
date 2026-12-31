module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-!
# Regular separation

Paper 1, `transfer:phase`; Paper 2, `fc:lev:separation`. Width-zero quotient
formulation. The two inequalities on the profile are read pointwise with open
bands.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G)

/-- A regular separator on a given box, with cost parameter `c`. -/
structure IsSeparator (B : Box L) (K U : Set G) (c : ℝ) (f : Profile G) : Prop where
  regular : l.Regular f
  lsc : LowerSemicontinuous f.toFun
  le : B.interiorBar K ≤ f.toFun
  upper : f.toFun ≤ B.interiorBar U
  cost : l.qdeg B 0 f ≤ B.band.lower * B.age * c

/-- Regular separation, uniform in the position of the box. -/
def Separation : Prop :=
  ∀ (K U : Set G), IsCompact K → IsOpen U → K ⊆ U →
    ∃ δ > 0, ∀ x, 0 < x → x ≤ δ →
      ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
        ∀ B : Box L, B.band.len = x →
          ∃ f, l.IsSeparator B K U (c B.age) f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
