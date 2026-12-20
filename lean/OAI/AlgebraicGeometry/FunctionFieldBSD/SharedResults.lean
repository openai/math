module

public import OAI.NumberTheory.Transcendence.Curves.Connectivity
public import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
public import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
public import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
public import OAI.NumberTheory.Transcendence.Curves.Paths.KillOne
public import OAI.NumberTheory.Transcendence.Curves.Shrink
public import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
public import OAI.NumberTheory.Transcendence.Deep.Artin.Curve
public import OAI.NumberTheory.Transcendence.Deep.Artin.Full
public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
public import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
public import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
public import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ChartFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.HeightFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hyperplane
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothGeneric
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Symbol
public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeResolve
public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QE
public import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
public import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePurity
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
public import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
public import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.FixedPoints
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ProjectiveTrace
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Positivity
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ScalarExtension
public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Intersection
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Splitting
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdicPurity
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleComparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleProjective
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Purity
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.PrimeClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.EvenPencils
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Projective
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Thom
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Henselian
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.AffineVanishing
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Rigidity
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Neighborhoods
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.ProperKunneth

public section

namespace OAI.NumberTheory.Transcendence

theorem Spread.BasicFacts.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

theorem SiteTower.Continuity.functionBSD.{«u», «v», «w», «a», «b»} :
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @OAI.NumberTheory.Transcendence.SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

theorem StrictIntegral.functionBSD :
    OAI.NumberTheory.Transcendence.StrictIntegral :=
  @OAI.NumberTheory.Transcendence.StrictIntegral.assemblyStep

theorem EtaleAnFacts.functionBSD :
    OAI.NumberTheory.Transcendence.EtaleAnFacts :=
  @OAI.NumberTheory.Transcendence.EtaleAnFacts.assemblyStep

theorem Effective.EffQE.functionBSD :
    OAI.NumberTheory.Transcendence.Effective.EffQE :=
  @OAI.NumberTheory.Transcendence.Effective.EffQE.assemblyStep

theorem Betti.Purity.functionBSD :
    OAI.NumberTheory.Transcendence.Betti.Purity :=
  @OAI.NumberTheory.Transcendence.Betti.Purity.assemblyStep

theorem Betti.ThetaPurity.functionBSD :
    OAI.NumberTheory.Transcendence.Betti.ThetaPurity :=
  @OAI.NumberTheory.Transcendence.Betti.ThetaPurity.assemblyStep

theorem Resolution.functionBSD :
    OAI.NumberTheory.Transcendence.Resolution :=
  @OAI.NumberTheory.Transcendence.Resolution.assemblyStep

theorem SchFTInduction.ChartFacts.functionBSD :
    OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assemblyStep

theorem ResolutionInduction.HeightFacts.functionBSD :
    OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assemblyStep

theorem TopSite.LocalSlice.functionBSD.{«a», «b»} :
    OAI.NumberTheory.Transcendence.TopSite.LocalSlice.{«a», «b»} :=
  @OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assemblyStep.{«a», «b»}

theorem Analytic.Connectivity.functionBSD :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

theorem Curves.Shrinking.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem Curves.CurveCoord.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

theorem Curves.FreeLine.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

theorem Curves.Kernel.SeparatorClaim.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem PeriodRelations.FinitePlaces.EtaleRealization.BettiVanishing.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.BettiVanishing :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse.assemblyStepBettiVanishing

theorem PeriodRelations.FinitePlaces.Tubes.HenFacts.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.HenFacts :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Hen.assemblyStep_henFacts

theorem Deep.Weil.Pencil.NodeResolution.functionBSD :
    OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.NodeResolution :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.NodeResolution.assemblyStep

theorem PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.assemblyStep.{«u»}

theorem PeriodRelations.CycleClass.CompareChern.functionBSD.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CompareChern.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CompareChern.assemblyStep.{«u», «v»}

theorem PeriodRelations.CycleClass.Cutting.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting.assemblyStep

theorem PeriodRelations.CycleClass.ProjectiveBundles.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ProjectiveBundles :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ProjectiveBundles.assemblyStep

theorem PeriodRelations.CycleClass.CycleIntersection.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.assemblyStep

theorem PeriodRelations.CycleClass.TraceThm.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.TraceThm.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.TraceThm.assemblyStep.{«u»}

theorem PeriodRelations.CycleClass.Transverse.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse.assemblyStep

theorem EtCoherence.functionBSD :
    OAI.NumberTheory.Transcendence.EtCoherence :=
  @OAI.NumberTheory.Transcendence.EtCoherence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.functionBSD.{0})

theorem Geo.SA.QE.functionBSD :
    OAI.NumberTheory.Transcendence.Geo.SA.QE :=
  @OAI.NumberTheory.Transcendence.Effective.DNF.assemblyStepQE
    (@OAI.NumberTheory.Transcendence.Effective.EffQE.functionBSD)

theorem ResolutionInduction.functionBSD :
    OAI.NumberTheory.Transcendence.ResolutionInduction :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.Resolution.functionBSD)

theorem Curves.CurveTopo.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.functionBSD)

theorem Curves.Cover.RET.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.functionBSD)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.functionBSD.{0})

theorem PeriodRelations.EffectivePlaces.Purity.Geometry.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Geometry :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Geometry.assemblyStep
    (@OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.NodeResolution.functionBSD)

theorem PeriodRelations.CycleClass.ScalarThm.functionBSD.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarThm.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarThm.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CompareChern.functionBSD.{«u», «v»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«v»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.TraceThm.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.TraceThm.functionBSD.{«v»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ProjectiveBundles.functionBSD)

theorem PeriodRelations.CycleClass.FixedPointThm.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPointThm.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPointThm.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.functionBSD)

theorem PeriodRelations.CycleClass.CycleThm.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ProjectiveBundles.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.TraceThm.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse.functionBSD)

theorem PeriodRelations.CycleClass.CutThm.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CutThm.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CutThm.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Transverse.functionBSD)

theorem EtLocalBC.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.EtLocalBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtLocalBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCoherence.functionBSD)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, «u», «u»})

theorem Geo.SATopology.functionBSD :
    OAI.NumberTheory.Transcendence.Geo.SATopology :=
  @OAI.NumberTheory.Transcendence.Geo.SATopology.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SA.QE.functionBSD)

theorem SchFTInduction.functionBSD :
    OAI.NumberTheory.Transcendence.SchFTInduction :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.Resolution.functionBSD)
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.functionBSD)

theorem Curves.CurveVanish.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.CurveVanish :=
  @OAI.NumberTheory.Transcendence.Curves.CurveVanish.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.functionBSD)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.functionBSD)

theorem EtIntegralBC.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.EtIntegralBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtIntegralBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{(max (0+1) «u»)})

theorem EtRpushContinuous.functionBSD.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtRpushContinuous.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtRpushContinuous.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), «v», «u», «u»})

theorem Betti.AnRegular.functionBSD :
    OAI.NumberTheory.Transcendence.Betti.AnRegular :=
  @OAI.NumberTheory.Transcendence.Betti.AnRegular.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SATopology.functionBSD)

theorem EtCompareDevissage.functionBSD.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareDevissage.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareDevissage.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.functionBSD.{(max (0+1) «u»), (max (0+1) «u»)})

theorem EtCompareChow.functionBSD.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareChow.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareChow.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.functionBSD.{(max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(max (0+1) «u»)})

theorem ZigComparison.functionBSD :
    OAI.NumberTheory.Transcendence.ZigComparison :=
  @OAI.NumberTheory.Transcendence.ZigComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)

theorem PeriodRelations.Picard.ChernThom.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernThom :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernThom.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.Betti.ThetaPurity.functionBSD)

theorem PeriodRelations.Picard.ChernLaws.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)

theorem BettiExcision.functionBSD :
    OAI.NumberTheory.Transcendence.BettiExcision :=
  @OAI.NumberTheory.Transcendence.BettiExcision.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.functionBSD.{0, 0})

theorem Cell.HBFinite.functionBSD :
    OAI.NumberTheory.Transcendence.Cell.HBFinite :=
  @OAI.NumberTheory.Transcendence.Cell.HBFinite.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)

theorem Deep.PBC.LineSpecialization.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.StrictIntegral.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtCoherence.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.functionBSD.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

theorem PeriodRelations.FinitePlaces.Tubes.RigidityTorsion.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.RigidityTorsion.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.RigidityTorsion.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.HenFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtCoherence.functionBSD)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.functionBSD.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, «u», «u»})

theorem EtBettiOneExists.functionBSD :
    OAI.NumberTheory.Transcendence.EtBettiOneExists :=
  @OAI.NumberTheory.Transcendence.EtBettiOneExists.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.ZigComparison.functionBSD)

theorem PeriodRelations.CycleClass.betti.BundleFormula.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.betti.BundleFormula :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Projective.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.Betti.Purity.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernThom.functionBSD)

theorem Curves.CurveKillOne.functionBSD :
    OAI.NumberTheory.Transcendence.Curves.CurveKillOne :=
  @OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.functionBSD)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.functionBSD)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.functionBSD)

theorem EtProperBaseChange.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.EtProperBaseChange.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.assemblyStepPBC.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.functionBSD.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.functionBSD.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.functionBSD.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

theorem EtHasLineSymbol.functionBSD :
    OAI.NumberTheory.Transcendence.EtHasLineSymbol :=
  @OAI.NumberTheory.Transcendence.EtHasLineSymbol.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtBettiOneExists.functionBSD)

theorem ArtinCurve.functionBSD :
    OAI.NumberTheory.Transcendence.ArtinCurve :=
  @OAI.NumberTheory.Transcendence.ArtinCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.functionBSD)
    (@OAI.NumberTheory.Transcendence.Curves.CurveKillOne.functionBSD)
    (@OAI.NumberTheory.Transcendence.Curves.CurveVanish.functionBSD)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.functionBSD.{0, 0})

theorem EtExcision.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.EtExcision.{«u»} :=
  @OAI.NumberTheory.Transcendence.Et.assemblyStepExcision.{«u»}
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{«u»})

theorem PeriodRelations.CompactSupports.EtSetup.functionBSD.{«l»} :
    OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.EtSetup.{«l»} :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.EtSetup.assemblyStep.{«l»}
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{«l»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{«l»})

theorem ArtinProper.functionBSD.{«u»} :
    OAI.NumberTheory.Transcendence.ArtinProper.{«u»} :=
  @OAI.NumberTheory.Transcendence.ArtinProper.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.ArtinCurve.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{«u»})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.functionBSD.{(max (0+1) «u»), 0})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.functionBSD.{«u», 0})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.functionBSD.{«u», 0})

theorem EtHasLineGenerator.functionBSD :
    OAI.NumberTheory.Transcendence.EtHasLineGenerator :=
  @OAI.NumberTheory.Transcendence.EtHasLineGenerator.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtExcision.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineSymbol.functionBSD)

theorem EtLineLocalSurj.functionBSD :
    OAI.NumberTheory.Transcendence.EtLineLocalSurj :=
  @OAI.NumberTheory.Transcendence.EtLineLocalSurj.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineGenerator.functionBSD)

theorem EtHomotopy.functionBSD :
    OAI.NumberTheory.Transcendence.EtHomotopy :=
  @OAI.NumberTheory.Transcendence.EtHomotopy.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineGenerator.functionBSD)

theorem PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.AffineDuality.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.AffineDuality :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.AffineDuality.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtHasLineGenerator.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), (0+1), (0+1), (0+1)})

theorem SmoothGeneric.functionBSD :
    OAI.NumberTheory.Transcendence.SmoothGeneric :=
  @OAI.NumberTheory.Transcendence.SmoothGeneric.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtLineLocalSurj.functionBSD)

theorem ArtinComparison.functionBSD :
    OAI.NumberTheory.Transcendence.ArtinComparison :=
  @OAI.NumberTheory.Transcendence.ArtinComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtExcision.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.BettiExcision.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.ArtinProper.functionBSD.{0})

theorem PeriodRelations.FinitePlaces.Tubes.Rigidity.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Rigidity :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Rigidity.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.RigidityTorsion.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.SmoothGeneric.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtCoherence.functionBSD)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, 0, 0})

theorem PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.functionBSD)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.functionBSD)
    (@OAI.NumberTheory.Transcendence.ZigComparison.functionBSD)
    (@OAI.NumberTheory.Transcendence.ArtinComparison.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.betti.BundleFormula.functionBSD)
    (@OAI.NumberTheory.Transcendence.SmoothGeneric.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})

theorem PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Rigidity.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtCoherence.functionBSD)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.ArtinComparison.functionBSD)
    (@OAI.NumberTheory.Transcendence.ZigComparison.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.BettiVanishing.functionBSD)

theorem PeriodRelations.FinitePlaces.EtaleRealization.Purity.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Purity :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Purity.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})

theorem PeriodRelations.CycleClass.LocalEtaleClass.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalEtaleClass :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalEtaleClass.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})

theorem PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.AffineDuality.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Purity.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.EtSetup.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.functionBSD)

theorem PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.AffineDuality.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Purity.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.EtSetup.functionBSD.{0})

theorem PeriodRelations.FinitePlaces.EtaleRealization.Kunneth.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Kunneth :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Kunneth.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD)

theorem PeriodRelations.CycleClass.EtaleOrientation.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.assemblyStep
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalEtaleClass.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Kunneth.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})

theorem PeriodRelations.CycleClass.RationalEtaleClasses.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalEtaleClasses :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalEtaleClasses.of_hypotheses
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalEtaleClass.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CutThm.functionBSD.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleIntersection.functionBSD)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernIdentities.functionBSD.{(0+1)})

end OAI.NumberTheory.Transcendence
