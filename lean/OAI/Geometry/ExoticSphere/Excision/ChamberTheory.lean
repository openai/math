import OAI.CategoryTheory.DG.BimoduleCospan
import OAI.CategoryTheory.DG.MoritaDescent
import OAI.Geometry.ExoticSphere.Excision.MarkedDiskTheory
import OAI.Geometry.Skein.Collar.ModelOfSpatialTheory
import OAI.Geometry.Skein.CouponArray.FreeCoupons
import OAI.Geometry.Skein.CouponArray.TraceRectification
import OAI.Geometry.Skein.CupCap.Adjunction
import OAI.Geometry.Skein.CylinderMovie.ExtensionOfEvaluation
import OAI.Geometry.Skein.DecorationDescent.TraceDescent
import OAI.Geometry.Skein.DiskEnhancement.Reversal
import OAI.Geometry.Skein.FramedDisk.GermExtension
import OAI.Geometry.Skein.FramedDisk.RadialContraction
import OAI.Geometry.Skein.PhaseExtension.PhaseForgetting
import OAI.Geometry.Skein.SpatialAlgebra.CalibratedModel
import OAI.Geometry.Skein.SpatialAlgebra.ChangeOfDecoration
import OAI.Geometry.Skein.SpatialAlgebra.CoveringPlacements
import OAI.Geometry.Skein.SpatialAlgebra.ExtensionLaws
import OAI.Geometry.Skein.SpatialAlgebra.PairedCalibration
import OAI.Geometry.Skein.SpatialAlgebra.ReflectedLift
import OAI.Geometry.Skein.SpatialAlgebra.ReflectedStacking

/-!
Disk reflections and compatible placement actions extend the marked theory from disks to chambers.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.DiskReflection

attribute [local instance] Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderMovie.hasMovieOperations Skein.CylinderReparam.intervalActions

/-- Reflection at the point cells. -/
def pointReflection :
    Skein.DiskEnhancement.ReversalLift (Skein.SignedDisk.Cylinder.movieRealization.reflection .bare)
      DiskAction.stablePointLift.lift :=
  Skein.DiskEnhancement.reversalLift Skein.CupCap.adjunctionLaws
    Skein.SignedDisk.Cylinder.movieRealization DiskAction.stablePointLift.lift
    DiskAction.stablePointLift.associative DiskAction.stablePointLift.unital

end Excision.DiskReflection

end

end OAI.Geometry.ExoticSphere

/-! ## Oriented world construction -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.Chamber.Extension

open OAI.CategoryTheory.DG Skein.SpatialAlgebra Skein.CylinderMovie Skein.DiskEnhancement
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder Skein.CylinderReparam
  Skein.TangleCategory Skein Skein.SignedDisk

attribute [local instance] DGCat.relativeDK flatIndex diskLifting extensionLaws

/-- Framing comparison. -/
def diskPlacementCover : FramedDisk.FramingComparison :=
  FramedDisk.extend_germs.framingComparison FramedDisk.hasShrinkFamilies

lemma orientedExtension [IntervalOperations]
    {C : CylinderAlgebra .bare} {o : SpatialAlgebra.PrismExtension C} {A : (point C).Lift}
      {atom : CouponArray.Atom}
    (m : Model CouponArray.Diagram.gridOperations o A atom)
    (meter : MarkedLiftContractibility)
    (couponCriterionHyp : ∀ H, CouponArray.MarkedArrays.CouponCriterion CouponArray.Diagram.gridOperations H)
    (vanishing : ∀ H, CouponArray.MarkedArrays.Vanishing CouponArray.Diagram.gridOperations H
        atom) :
    DiagramConnected (modelTraceCondition m).Solutions :=
  DecorationDescent.descend (CouponArray.traceCriterion stackGenerator m.chart)
    diskPlacementCover.canonicalFraming diskPlacementCover.extensionProperty (fun ι =>
    connected_power diskPlacementCover _
      (CouponArray.contractibleLifts meter couponCriterionHyp vanishing
        (CouponArray.Diagram.flatten_env CouponArray.Diagram.hasConfigTransport CouponArray.Diagram.hasTangleFamilies) m.recognizable m.strength)
      ι)

lemma balanced [IntervalOperations] : ReflectedStack.HalfBalanced :=
  fun _ _ _ a b => CupCap.mirror_halves a b rfl

lemma stack_compatibility [IntervalOperations] (T : TangleOperations) : PreservesPaths T :=
  fun s x y z => (pair_halfComposition T s x y z).symm

variable [HasMovieOperations] [BallGerm.IsotopyAndCompression]
variable {K : BallOperations} (k : CylinderModels K)

lemma extends_marking (h : PhaseMode) : SatisfiesExtension (k.obj h) where
  uniqueExtension f := existsUnique_extension (PhaseExtension.diskCylinder_focus h) (k.skeinPresentation h) f
  extensionUniqueAfterForgetting f g d e l _ b := by
    refine CohomologyCat.ext (fun _ => rfl) (fun _ _ a => ?_)
    exact congrArg ArrowMonoid.tag
      (f.forgetPhaseMovie_natural (k.skeinPresentation h) (PhaseExtension.diskCylinder_focus h).centers d e g
        (by
          rintro _ b rfl _ _ a
          exact ArrowMonoid.tag_inj (congrArg (fun z => ArrowMonoid.tag (z.map a)) (l b).symm))
        a).symm

lemma fullyFaithful_forget : FullyFaithfulForgetting (k.phaseForgetful .lifted) :=
  fun _ x y => k.phaseForgetful_ff PhaseExtension.diskCylinder_inside x y

variable [IntervalOperations] {films : FilmComposition K} {P : Placements K} {k}
  {c : BareComparison k films P}
variable {D : Sector} {V : TangleAction K P.toTangleOperations D} {M : TangleComparison films P V}
variable {o : SpatialAlgebra.PrismExtension (k.obj .bare)} {atom : CouponArray.Atom}

theorem extendDisk
    (a : RigidEnhancement c M) (m : Model CouponArray.Diagram.gridOperations o a.lift atom)
    (meter : MarkedLiftContractibility)
    (couponCriterionHyp : ∀ H, CouponArray.MarkedArrays.CouponCriterion CouponArray.Diagram.gridOperations H)
    (vanishing : ∀ H, CouponArray.MarkedArrays.Vanishing CouponArray.Diagram.gridOperations H atom)
    (w : ReversalLift (k.reflection .bare) a.lift) :
    Nonempty (CalibratedModel a m) := by
  obtain ⟨r⟩ :=
    celebrates m (extends_marking k _).uniqueExtension stableUnderReflection (isInvolutive k _) w balanced
      (densityExtension _).some (zigzagEquivalence_restrictToDisk _)
      (orientedExtension m meter couponCriterionHyp vanishing) hasReflectedLift
  obtain ⟨i⟩ :=
    compatibleCalibrations k r.reflectionData r.etch (extends_marking k _) r.diskGenerated (fullyFaithful_forget k) r.mirror
  exact ⟨⟨r.phasePair, r.reflectionData, i.calibration, r.diskHistory, r.diskComparison,
        r.diskGenerated, r.diskGenerated.covered, stack_compatibility _⟩⟩

end Excision.Chamber.Extension

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions

namespace Chamber

def chamberExtension :
    Skein.SpatialAlgebra.CalibratedModel DiskAction.stablePointLift DiskAction.diskModel :=
  Classical.choice
    (Extension.extendDisk DiskAction.stablePointLift DiskAction.diskModel
        CategoryTheory.DG.connectedIntervalLifts
      Skein.CouponArray.FreeCoupon.extension_of_marking Skein.CouponArray.FreeCoupon.atomic_vanishing DiskReflection.pointReflection)

abbrev chamberPair := chamberExtension.phasePair

abbrev reflection := chamberExtension.reflectionData

abbrev cylinderEvaluation := chamberExtension.calibration

end Chamber

def chamberTheory : DiskExtension markedDiskTheory.base :=
  Chamber.chamberExtension.space

end Excision

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.Chamber

def enhancedModel : Skein.Collar.EquivariantModel reflection :=
  Classical.choice (Skein.Collar.exists_equivariantModel _)

end Excision.Chamber

end

end OAI.Geometry.ExoticSphere
