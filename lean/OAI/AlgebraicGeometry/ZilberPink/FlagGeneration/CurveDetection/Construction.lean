module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsConstruction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistConstruction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitConstruction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.Extension
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Construction

/-!
# Curve detection by middle convolution
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

theorem curveCriterion [Tangent.Current] [HodgeMetric.Rules] [LineCohomology.Rules]
    (hc : Coefficients.CleanExistence) (ha : Coefficients.LegendreExistence) : CurveCriterion := by
  have := CocycleAction.cocycleExtension
  have := LogLattice.kitProof
  exact criterion_of_stages (coefficientStep hc ha) twistStep limitStep
