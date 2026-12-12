module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- The monodromy matrices span the matrix algebra. -/
def Rich (V : ArithmeticSystem 2 S n) : Prop :=
  Submodule.span ℂ {M | ∃ s t e, (V.shift s t e).val.map (algebraMap ℚ ℂ) = M} = ⊤
