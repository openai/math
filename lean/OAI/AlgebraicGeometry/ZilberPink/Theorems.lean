module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.NumberFields
public import OAI.AlgebraicGeometry.ZilberPink.Assembly.Interpretation
public import OAI.AlgebraicGeometry.ZilberPink.DegreeBound
public import OAI.AlgebraicGeometry.ZilberPink.OptimalListing
import OAI.AlgebraicGeometry.ZilberPink.Assembly.Reduction
import OAI.AlgebraicGeometry.ZilberPink.AG.Degree
import OAI.AlgebraicGeometry.ZilberPink.Pink.Transfer
import OAI.AlgebraicGeometry.ZilberPink.Listing.Extraction
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.Availability.Theorem
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneEstimate
import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizedGrids
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Criterion
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Existence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Construction
import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLawsProof
import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainProof
import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeRealizationProof
import OAI.AlgebraicGeometry.ZilberPink.Pink.BoundaryLaws
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Descent
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Existence
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Main
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Estimates
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Existence
import OAI.AlgebraicGeometry.ZilberPink.Jet.Main
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Estimates


namespace OAI.AlgebraicGeometry.ZilberPink
open Assembly
open FlagGeneration DegreeEstimates

private theorem bound_and_listing : DegreeBound ∧ OptimalListing := by
  refine from_correspondences Pink.transfer_theorem ?_ Listing.joint_construction
  have : Tangent.Current := Tangent.Edge.current
  have : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨certifyArcs, service⟩ :=
    Availability.arithmeticAvailability HodgeMetric.settled Transport.synchronizedGrids
  obtain ⟨R, stable, build, criterion⟩ := FlagRealization.exists_stable_realization certifyArcs
  refine ⟨Native R, stable.pairs, ?_, ?_⟩
  · have : Coefficients.EtaleInduction := Coefficients.inducing
    have : LineCohomology.Rules := LineCohomology.rules
    have : CurveDetection.CurveCriterion :=
      CurveDetection.curveCriterion Coefficients.exists_clean Coefficients.exists_legendre
    have : Pink.DomainLaws := Pink.domainLaws
    have : Pink.PureDomainLaws := Pink.pureDomainLaws
    have : Pink.HodgeRealization := Pink.hodgeRealization
    have : Boundary.Needs := Pink.needsProof
    have : PurePeriod.PureDescent := PurePeriod.pureDescent
    exact Jacobi.atoms (Native R) (GeometricDetection.generationCriterion R criterion) Boundary.supply
  · have low : ReturnEstimates.Bridges := ReturnEstimates.bridges
    have estimates : PeriodEstimates :=
      DegreeEstimates.periodEstimates service low Grid.BandRules.event Jet.task
        (MumfordTate.finish ReturnEstimates.opposite)
    exact estimates R stable build

/-- Theorem 1.1 of the Zilber–Pink manuscript. See `DegreeBound` for the statement. -/
public theorem computable_degree_bound : DegreeBound := bound_and_listing.1

/-- Theorem 1.2 of the Zilber–Pink manuscript. See `OptimalListing` for the statement. -/
public theorem computable_optimal_listing : OptimalListing := bound_and_listing.2

end OAI.AlgebraicGeometry.ZilberPink
