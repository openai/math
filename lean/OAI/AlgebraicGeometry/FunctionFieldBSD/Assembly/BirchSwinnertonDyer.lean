module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.TateSurface
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Project
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.FrobAdj
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Lower
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Spread
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.VerschDegree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.PulseProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.RestrictedProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Trace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TheoryProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WeakUniversalityProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.SelmerFiltrations
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BridgeTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CoinvTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Concentration
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.TameTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.TopProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WeakMW
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QCProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.CrystalInstance
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Degree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Instance
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.SequenceProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.KatoTrihan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Duality
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Tools
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.CalibrationProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Rational
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ModelProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVBCProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.BirchSwinnertonDyer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Sign
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.WeilProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.ConnectedComponents.Identity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Existence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.InertiaInvariants
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.VolumeProof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.MordellWeil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Transfer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Proof
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.PrimaryFiniteness
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Open
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Cartier
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Comparison
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.ExactResolution


public section

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.FPQC.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.FPQC :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.FPQC.proof

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.WeilTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeilTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instWeilTheory

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Picard.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Picard :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.picard
    OAI.AlgebraicGeometry.FunctionFieldBSD.FPQC.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeilTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.RigidTheory :=
  @OAI.NumberTheory.Transcendence.AGp.instRigidTheory

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Tangent.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Tangent :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.instTangent

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVUpper.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVUpper :=
  @OAI.NumberTheory.Transcendence.AGp.instAVUpper
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.DualTheory :=
  @OAI.NumberTheory.Transcendence.AGp.instDualTheoryOfRigidTheoryOfPicardOfTangentOfAVUpper
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Picard.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Tangent.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVUpper.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.IsogenyTheory.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.IsogenyTheory :=
  @OAI.NumberTheory.Transcendence.AGp.instIsogenyTheory

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instWeil
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.functionBSD.{1}
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPointThm.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Purity.functionBSD
    OAI.NumberTheory.Transcendence.EtProperBaseChange.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.existence
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin.Available.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin.Available :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin.assembly
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleBundleFormula.functionBSD
    OAI.NumberTheory.Transcendence.EtHomotopy.functionBSD
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Determinant.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Determinant :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.instDeterminant
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.CycleThm.functionBSD.{1}
    OAI.NumberTheory.Transcendence.EtLineLocalSurj.functionBSD
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.instAvailable
    OAI.NumberTheory.Transcendence.EtLineLocalSurj.functionBSD
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Determinant.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instNeronIdentityOfNeron
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CompactBridge.instBridgeTheory
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{1}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instBoundsTheoryOfBridgeTheoryOfFinitenessOfAffineVanishingOfEtLocalBC
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.functionBSD
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instTameTheory

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.WeakMW.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeakMW :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instWeakMWOfHSOfBoundsTheoryOfTameTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.BaseTools.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.BaseTools :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instBaseTools

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.MWPackage.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.MWPackage :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instMWPackage
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeilTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeakMW.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.BaseTools.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.ShaOpen.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.ShaOpen :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instShaOpenOfAvailableOfBasicFactsOfEtCoherenceOfContinuityOfEtLocalBCOfEtIntegralBCOfRationalEt
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtCoherence.functionBSD
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, 0, 0}
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, 1, 1}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{1}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.functionBSD.{0}

theorem OAI.NumberTheory.Transcendence.AGp.FVAdjunction.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.FVAdjunction :=
  @OAI.NumberTheory.Transcendence.AGp.instFVAdjunctionOfRigidTheory
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.VerschDegree.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.VerschDegree :=
  @OAI.NumberTheory.Transcendence.AGp.instVerschDegreeOfRigidTheoryOfDualTheoryOfFVAdjunction
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.FVAdjunction.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.instASOfVerschDegree
    OAI.NumberTheory.Transcendence.AGp.VerschDegree.functionBSD

theorem OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.PulseTheory.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.PulseTheory :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.pulseTheory
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.FVAdjunction.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVBC.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVBC :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.instUVBC

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVLower.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVLower :=
  @OAI.NumberTheory.Transcendence.AGp.instAVLowerOfTangentOfDualTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Tangent.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.instUVExistsOfUVBCOfRigidTheoryOfAVLower
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVBC.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVLower.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.RestrictedV.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.RestrictedV :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.instRestrictedVOfDualTheoryOfRigidTheoryOfUVExistsOfPulseTheory
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.PulseTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Cartier.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Cartier :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.instCartier

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.QCEt.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.QCEt :=
  @OAI.NumberTheory.Transcendence.EtO.proof
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CoinvTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CoinvTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instCoinvTheoryOfHSOfEtLocalBCOfBoundsTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TopTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TopTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instTopTheoryOfCoinvTheoryOfHSOfBoundsTheoryOfBridgeTheoryOfCurvesOfTameTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CoinvTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Curves.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.ExtensionCriteria.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.ExtensionCriteria :=
  @OAI.NumberTheory.Transcendence.AGp.instExtensionCriteriaOfDualTheory
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Theory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Theory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.theory
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.FVAdjunction.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.PulseTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RestrictedV.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Cartier.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.QCEt.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TopTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.IsogenyTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.ExtensionCriteria.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.functionBSD.{0}

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.HeightCalibration.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.HeightCalibration :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.heightCalibration
    OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Arithmetic.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Arithmetic :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.instArithmeticOfHeightCalibrationOfShaOpenOfHSOfRigidTheoryOfTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.HeightCalibration.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.ShaOpen.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Theory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.SkeletonTrace.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.SkeletonTrace :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instSkeletonTrace
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BoundsTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CellTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CellTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.instCellTheoryOfBridgeTheoryOfFinitenessOfAffineVanishingOfEtLocalBCOfSkeletonTrace
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.BridgeTheory.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.functionBSD
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.SkeletonTrace.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TwistTheory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TwistTheory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell.instTwistTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CellTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.Hilbert.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.Hilbert :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.instHilbert

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.ModelExists.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.ModelExists :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.instModelExists
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.AVLower.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.Hilbert.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVBC.functionBSD

theorem OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakUniversality.functionBSD :
    OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakUniversality :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.weakUniversality

@[implicit_reducible]
noncomputable def OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Theory.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Theory :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.theoryInst
    OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakUniversality.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Comparison.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Comparison :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.instComparisonOfCartierOfASOfRestrictedVOfEtIntegralBCOfQCEt
    OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Cartier.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS.functionBSD
    OAI.NumberTheory.Transcendence.AGp.RestrictedV.functionBSD
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.QCEt.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.TailPackage.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.TailPackage :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture.instTailPackage

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.CrystalTrace.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.CrystalTrace :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.instCrystalTrace
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Determinant.functionBSD
    OAI.NumberTheory.Transcendence.AGp.IsogenyTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.AS.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.ModelExists.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Package.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Package :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.instPackageOfNeron
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.PicVar.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.PicVar :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.picVar
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Picard.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.GmSign.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmSign :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instGmSignOfWeilOfAvailableOfPicVarOfFinitenessOfAvailable
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Weil.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.PicVar.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.GmRational.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmRational :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell.instGmRational
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TameTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.CellTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.GmKT.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmKT :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Index.instGmKTOfTheoryOfModelExistsOfUVExistsOfTailPackageOfCrystalTraceOfComparisonOfArithmeticOfPackageOfTwistTheoryOfShaOpenOfGmSignOfGmRational
    OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Theory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.ModelExists.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.UVExists.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.TailPackage.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.CrystalTrace.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Comparison.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Arithmetic.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Package.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TwistTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.ShaOpen.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmSign.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmRational.functionBSD

theorem OAI.NumberTheory.Transcendence.AGp.PairSpreadTheory.functionBSD :
    OAI.NumberTheory.Transcendence.AGp.PairSpreadTheory :=
  @OAI.NumberTheory.Transcendence.AGp.instPairSpreadTheoryOfRigidTheoryOfDualTheory
    OAI.NumberTheory.Transcendence.AGp.RigidTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.VolumeTransfer.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.VolumeTransfer :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instVolumeTransfer

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.SpreadKT.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.SpreadKT :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Res.instSpreadKTOfGmKTOfAvailableOfPairSpreadTheoryOfWeilTheoryOfDualTheoryOfNeronOfNeronIdentityOfBaseToolsOfVolumeTransferOfShaOpen
    OAI.AlgebraicGeometry.FunctionFieldBSD.GmKT.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD
    OAI.NumberTheory.Transcendence.AGp.PairSpreadTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.WeilTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.BaseTools.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.VolumeTransfer.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.ShaOpen.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.LocalFactors.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.LocalFactors :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly.instLocalFactors
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.KatoTrihan.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.KatoTrihan :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.BSD.instKatoTrihanOfDualTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.LocalFactors.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Available.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.MWPackage.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.SpreadKT.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceBr.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceBr :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.instSurfaceBr
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceStrong.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.HOne.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.HS.functionBSD.{0}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Descent.functionBSD
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.JacobianRetract.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.JacobianRetract :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.jacobianRetract
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.Picard.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD
    OAI.NumberTheory.Transcendence.AGp.IsogenyTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.MinSha.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.MinSha :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instMinShaOfJacobianRetract
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Available.functionBSD
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtCoherence.functionBSD
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, 0, 0}
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.functionBSD.{1, 1, 0, 1, 1}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{0}
    OAI.NumberTheory.Transcendence.EtLocalBC.functionBSD.{1}
    OAI.NumberTheory.Transcendence.EtIntegralBC.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.RationalEt.functionBSD.{1}
    OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.SurfaceBr.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.JacobianRetract.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.TheoremA.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.TheoremA :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.BSD.theoremA
    OAI.AlgebraicGeometry.FunctionFieldBSD.KatoTrihan.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.MinSha.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.ProperHeights.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.ProperHeights :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.instProperHeightsOfNeronOfNeronIdentityOfDualTheory
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.functionBSD
    OAI.AlgebraicGeometry.FunctionFieldBSD.NeronIdentity.functionBSD
    OAI.NumberTheory.Transcendence.AGp.DualTheory.functionBSD

theorem OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LocalSetup.functionBSD :
    OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LocalSetup :=
  @OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.instLocalSetup
