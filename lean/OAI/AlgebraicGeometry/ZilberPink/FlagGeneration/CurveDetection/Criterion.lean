module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors

/-!
# Criterion for curve detection

Combines the geometric detectors.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

/-- Target as proposition. -/
class CurveCriterion [Tangent.Current] : Prop where
  detectorFamily {S : Hall} {k : Type} [DecidableEq k] [Fintype k] {V : Panel 2 S k} :
    Anchor V → ∃ d : S.A, d ≠ 0 ∧
      ∀ (S' : Hall) (f : Pass S' S), IsUnit (f.ψ d) → GeometricDetection.DetectorFamily (V.pull f)
