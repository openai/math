module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SharedResults
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Main
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Spectral
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Numerical
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Law
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilateProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.RationalProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.GenericProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.TwistedVectorBundles
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Gap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.ExpansionProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.PrincipalProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurvesProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.DescentProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FinishSurfaceProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.HOneProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PurityProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceStrongProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Bertini
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.Existence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.GraphRelations
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.RankOneProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.TransportProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.UniformBound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.PushLawProof


public section

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.instAvailable

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.functionBSD.{u} :
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.{u} :=
  @OAI.NumberTheory.Transcendence.Deep.CD.Sharp.assembly.{u}
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, max 1 u, max 1 u}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{max 1 u}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{max 1 u}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{u} :
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.{u} :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.HS.assembled.{u}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{u}
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.functionBSD.{u}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Purity.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Purity :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instPurity
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarThm.functionBSD.{1, 1}
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.functionBSD.{1}
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPointThm.functionBSD.{1}
    OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Geometry.functionBSD
    OAI.NumberTheory.Transcendence.EtExcision.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Bertini.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Bertini :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.bertini

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Curves.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Curves :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instCurves
    OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0}
    OAI.NumberTheory.Transcendence.SmoothGeneric.functionBSD
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.functionBSD.{0}
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Purity.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Prices.Existence.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Prices.Existence :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Prices.instExistence

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Theorem.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Theorem :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.obstruction
    OAI.AlgebraicGeometry.FunctionFieldBSD.Prices.Existence.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Slab.RankOne.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Slab.RankOne :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Slab.instRankOne

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.ExpansionLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.ExpansionLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.expansionLaw

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.PrincipalLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.PrincipalLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.principalLaw

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.RecoveryLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.RecoveryLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.recoveryLaw
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.PrincipalLaw.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.DetectionLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.DetectionLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.law

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Board.GeometricGapLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Board.GeometricGapLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Board.instGeometricGapLawOfExpansionLawOfPrincipalLawOfRecoveryLawOfDetectionLaw
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.ExpansionLaw.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.PrincipalLaw.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.RecoveryLaw.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.DetectionLaw.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Board.MasterGap.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Board.MasterGap :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Board.master_gap
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Slab.RankOne.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Board.GeometricGapLaw.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Extraction.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Extraction :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.instExtraction

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.PushGood.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.PushGood :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.instPushGood

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.DilateVanish.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.DilateVanish :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.instDilateVanish

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Available.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Available :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.instAvailableOfEtIntegralBC
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber.inst
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Compression.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Compression :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.compression
    OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Extraction.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.PushGood.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.DilateVanish.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.transportInstance
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz.functionBSD
    OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0}
    OAI.NumberTheory.Transcendence.SmoothGeneric.functionBSD
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD
    OAI.NumberTheory.Transcendence.EtExcision.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Spectral.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Spectral :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.instSpectral

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Generic.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Generic :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.instGeneric
    OAI.NumberTheory.Transcendence.EtCoherence.functionBSD
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, 0, 0}
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD
    OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Hermitian.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Hermitian :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.instHermitianOfSpectralOfGenericOfEtHomotopyOfFiniteness
    OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Spectral.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Generic.functionBSD
    OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.GeometricDeformation.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.GeometricDeformation :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.deformation
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Spectral.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Hermitian.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Bertini.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis.PushLaw.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis.PushLaw :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis.instPushLawOfEtIntegralBC
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Exclusion.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Exclusion :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis.exclusion
    OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.ExpansionLaw.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis.PushLaw.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Coding.Theorem.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Board.MasterGap.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Generic.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Compression.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.GeometricDeformation.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Numerical.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Numerical :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.numericalProof
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Bertini.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceStrong.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceStrong :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instSurfaceStrong
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Purity.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Curves.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Numerical.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalEtaleClass.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalEtaleClasses.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.functionBSD.{1}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Exclusion.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Generic.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.HOne.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.HOne :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instHOneOfPurity
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Purity.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Descent.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Descent :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instDescent

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.FinishSurface.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.FinishSurface :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instFinishSurface
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceStrong.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.HOne.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Descent.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
