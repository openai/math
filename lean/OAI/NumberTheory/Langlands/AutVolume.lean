module

public import OAI.NumberTheory.Langlands.MGL.Quot

/-!
# Interface: finite volume of automorphic quotients

This file only formulates the result. Where needed, use
`[HasFiniteVolume]` (a global assumption, no parameters) or just
`[IsFiniteMeasure (autoMeasure n F)]` (the individual instance).
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory MGL

/-- The centered automorphic quotients have finite volume. -/
class HasFiniteVolume : Prop where
  finite (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] :
    IsFiniteMeasure (autoMeasure n F)

attribute [instance] HasFiniteVolume.finite

namespace MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

instance [IsFiniteMeasure (autoMeasure n F)] :
    IsFiniteMeasure (spaceMeasure n F) := by
  unfold spaceMeasure
  infer_instance

end MGL

end OAI.NumberTheory.Langlands
