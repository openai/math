module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PositivityCriterion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingPrimitiveKernel

/-!
# ParabolicPairing

Positive signature, strictness, and polynomial kernel conclusions of
FiberVariation.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology
open ParabolicPairing

theorem pos : Pos := by
  intro n Y _ _ _ C h
  exact {
    strict := strict h (bounds h)
    signature := signature h (bounds h)
    kernel := fun clean ha => kernel h clean ha
  }
