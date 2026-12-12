module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeRealization
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.BoundaryConditions
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PureDescent
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Induction
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Generation
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Existence
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Conclusion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Reduction

/-!
# Atomic systems
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open Pink

/-- Given generation for anchored systems, and toolkit including
boundary geometry and pure descent, we can supply atomic systems. -/
public theorem atoms [DomainLaws] [HodgeRealization] [PureDomainLaws] [PurePeriod.PureDescent] [Tangent.Current] [Coefficients.EtaleInduction]
    (Q : DegreeEstimates.Qualification) (gen : FlagGeneration.CurveDetection.GenerationCriterion Q) (boundary : Boundary.Supply) :
    Atoms Q :=
  letI := inductionAvailable
  letI := growthCriterion
  letI := finish
  lab Q gen boundary

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
