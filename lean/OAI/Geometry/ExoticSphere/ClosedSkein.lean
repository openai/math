import OAI.Geometry.ExoticSphere.Aperture
import OAI.Geometry.ExoticSphere.ApertureAlgebra.CoreReversal
import OAI.Geometry.ExoticSphere.CapEvaluation
import OAI.Geometry.ExoticSphere.MarkedPair
import OAI.Geometry.Skein.EvaluationTransport

/-!
Local coordinates send the empty diagram and the marked pair of tori to the two standard basis
vectors. Closing these diagrams gives the vacuum and the marked class in the skein module of the
four-manifold.
-/

namespace OAI.Geometry.ExoticSphere

open scoped Cap
open Skein Skein.SeparatingCut
open ApertureAlgebra
open Skein.AnnularTrace
open Aperture.PairEvaluation

noncomputable section
namespace ClosedSkein

abbrev SkeinModule :=
  LasagnaModule.ModuleOf (MarkedPair.cut Khovanov.SignedOperations.operations).orientation
    (MarkedPair.cut Khovanov.SignedOperations.operations).ballData

abbrev vacuum : SkeinModule := ApertureAlgebra.vacuum Khovanov.SignedOperations.operations

abbrev marked : SkeinModule :=
  LasagnaModule.mk (MarkedPair.tubeFilling Khovanov.SignedOperations.operations)

/-- Coordinates in which the two actual local markings are the standard basis. -/
def shear : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  ((LinearMap.fst ℂ ℂ ℂ) - (4 : ℂ) • LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.snd ℂ ℂ ℂ)

def coordinates : MarkedModule Khovanov.SignedOperations.operations →ₗ[ℂ] ℂ × ℂ :=
  shear.comp (phasedEval Khovanov.SignedOperations.movieData)

lemma coordinates_empty :
    coordinates (emptyClass Khovanov.SignedOperations.movieData) = (1, 0) := by
  rw [coordinates, LinearMap.comp_apply, phasedEval_empty]
  norm_num [shear]

lemma coordinates_pair : coordinates (pairClass Khovanov.SignedOperations.movieData) = (0, 1) := by
  rw [coordinates, LinearMap.comp_apply, phasedEval_pair]
  norm_num [shear]

abbrev close := Closure.close Khovanov.SignedOperations.operations

lemma close_empty : close (emptyClass Khovanov.SignedOperations.movieData) = vacuum :=
  (Closure.vacuum_eq_close_one Khovanov.SignedOperations.operations).symm

lemma close_pair : close (pairClass Khovanov.SignedOperations.movieData) = marked :=
  (Closure.capPair_eq_close Khovanov.SignedOperations.operations
      WesternCollar.MarkedTube.centralParameter MarkedPair.depths MarkedPair.depths_ne).symm.trans
    (MarkedPair.cap_class_eq_tube Khovanov.SignedOperations.operations)

end ClosedSkein

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Cap
open ParallelCore Skein.Sector
open Skein Skein.SeparatingCut
open CapEvaluation WesternCollar
open Skein.AnnularTrace ApertureAlgebra
open Aperture Aperture.PairEvaluation

noncomputable section
namespace ClosedSkein

abbrev region :=
  SlotFraming.PieceInclusion.cut (preservesIdentity Khovanov.SignedOperations.operations)

abbrev band_fits :=
  SlotFraming.MarkedTube.region_subset_band (preservesIdentity Khovanov.SignedOperations.operations)

abbrev CapModule := CapEvaluation.CapModule (S := region) InsetTube.markedTube

abbrev includeCap : ClosedSkein.CapModule →ₗ[ℂ] MarkedModule Khovanov.SignedOperations.operations :=
  (MarkedTube.inclusion (preservesIdentity Khovanov.SignedOperations.operations)).includePhased

abbrev capCoordinates : ClosedSkein.CapModule →ₗ[ℂ] ℂ × ℂ := ClosedSkein.coordinates.comp includeCap

abbrev closeCap : ClosedSkein.CapModule →ₗ[ℂ] SkeinModule :=
  CapEvaluation.close (S := region) InsetTube.markedTube InsetTube.band band_fits

theorem closeCap_eq_close (x : ClosedSkein.CapModule) :
    closeCap x = ClosedSkein.close (includeCap x) := by
  have nest :=
    SlotFraming.PieceInclusion.Inclusion.includePhased_comp (MarkedTube.inclusion
        (preservesIdentity Khovanov.SignedOperations.operations))
    (SlotFraming.PieceInclusion.slotInclusion (preservesIdentity Khovanov.SignedOperations.operations) 8) x
  exact congrArg (fun y => SectorClosure.CapBoundary.close (S := region) InsetTube.band
      ((SlotFraming.PieceInclusion.outerBand
          (preservesIdentity Khovanov.SignedOperations.operations)).enter y)) nest.symm

theorem includeCap_empty :
    includeCap (CapEvaluation.emptyClass (S := region) InsetTube.markedTube) =
      PairEvaluation.emptyClass Khovanov.SignedOperations.movieData := by
  unfold CapEvaluation.emptyClass; erw [Meridian.PhasedBoundaryLink.empty_closure]
  exact Region.includeFilling_vacuum _ _ (SlotChart.knotRegion Orientation.induced
      (preservesIdentity Khovanov.SignedOperations.operations))

theorem includeCap_pair :
    includeCap (pairedClass (S := region) InsetTube.markedTube) = pairClass Khovanov.SignedOperations.movieData :=
  (MarkedSlab.paired_cls Khovanov.SignedOperations.operations).symm

theorem capCoordinates_empty_pair :
    capCoordinates (CapEvaluation.emptyClass (S := region) InsetTube.markedTube) = (1, 0) ∧
    capCoordinates (pairedClass (S := region) InsetTube.markedTube) = (0, 1) := by
  change ClosedSkein.coordinates (includeCap _) = _ ∧ ClosedSkein.coordinates (includeCap _) = _
  rw [includeCap_empty, includeCap_pair, coordinates_empty, coordinates_pair]
  exact ⟨rfl, rfl⟩

theorem closeCap_empty_pair :
    closeCap (CapEvaluation.emptyClass (S := region) InsetTube.markedTube) = ClosedSkein.vacuum ∧
    closeCap (pairedClass (S := region) InsetTube.markedTube) = marked :=
  ⟨(closeCap_eq_close _).trans ((congrArg ClosedSkein.close includeCap_empty).trans close_empty),
   (closeCap_eq_close _).trans ((congrArg ClosedSkein.close includeCap_pair).trans close_pair)⟩

end ClosedSkein

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold ContDiff _root_.Topology Function Cap
open Set Skein Skein.SeparatingCut Skein.CoreLoop Skein.CoreLoop.ClosedEvaluation
open ParallelCore Skein.Sector
open CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open WesternCollar
open ApertureAlgebra
open Skein.AnnularTrace

noncomputable section
namespace ClosedSkein.Torus
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev cut (P : Meridian.PhasedBoundaryLink Tube.tubeRadius) :
    EvaluationBall (S := region) InsetTube.markedTube InsetTube.band band_fits P := by
  letI : SimplyConnectedSpace region.X := simplyConnected_cappedManifold
  exact Classical.choice (exists_evaluationBall (S := region) InsetTube.markedTube InsetTube.band
      band_fits P)

abbrev markedCut := Torus.cut pairedProfile

end ClosedSkein.Torus

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology Function Cap
open Filter Set Skein Skein.SeparatingCut ParallelCore Skein.Sector Skein.Sector.Region
open Cap CapEvaluation CapEvaluation.DegreeZero
open SectorClosure (emptyProfile pairedProfile semicircle)
open ApertureAlgebra Skein.AnnularTrace WesternCollar
open Aperture

noncomputable section
namespace ClosedSkein.Sectors
set_option maxHeartbeats 1200000

private lemma radius_pos : 0 < Tube.tubeRadius :=
  lt_trans (b := OppositeFramings.outRadius) (by norm_num [OppositeFramings.outRadius])
    Tube.outerRadius_lt_tubeRadius

abbrev complementaryArc :=
  Tube.AuxiliaryTorus.complementarySector (S := region) InsetTube.markedTube
    Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one

abbrev markedArc :=
  Tube.AuxiliaryTorus.mainSector (S := region) InsetTube.markedTube Tube.outerRadius_lt_tubeRadius
    Tube.tubeRadius_lt_one

def markedLift : SectorDrawing (S := region) InsetTube.markedTube pairedProfile semicircle := by
  let d :=
    pairedProfile.sectorId (S := region) InsetTube.markedTube Tube.tubeRadius_lt_one semicircle
  refine ⟨markedArc, d.phaseFn, ?_, d.boundary_eq⟩
  have frames : Set.EqOn d.underlying.frame markedArc.frame d.underlying.puncturedRegion := by
    intro x h
    have w :=
      (Meridian.Arc.mem_closedSector (S := region) InsetTube.markedTube Tube.tubeRadius_lt_one
          semicircle).mp h.1
    exact (Tube.AuxiliaryTorus.frame_eventually_pair (S := region) InsetTube.markedTube
        Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one w.1
      (TubeEvaluation.halfArc_subset_straightArc w.2)).self_of_nhds.symm
  exact (PhaseLift.phaseOn_iff (F := d.underlying) (G := markedArc) frames).mp d.phase

@[simp] theorem markedLift_draw : markedLift.underlying = markedArc := rfl

theorem glue_lifted_coupon (f : SectorDrawing (S := region) InsetTube.markedTube pairedProfile
      semicircle.complement)
    (g : SectorDrawing (S := region) InsetTube.markedTube pairedProfile semicircle)
      (hf : f.underlying = complementaryArc) (hg : g.underlying = markedArc) :
    let v := composeSectors (S := region) InsetTube.markedTube pairedProfile f.cls g.cls
    totalDegree (S := region) (P := pairedProfile) InsetTube.markedTube f g = 0 ∧ v =
      (2 : ℂ) • emptyClass (S := region) InsetTube.markedTube ∧
      capCoordinates v = (2, 0) ∧ closeCap v = (2 : ℂ) • vacuum := by
  intro v
  have cost : totalDegree (S := region) (P := pairedProfile) InsetTube.markedTube f g = 0 := by
    unfold totalDegree
    rw [hf, hg]
    exact Tube.AuxiliaryTorus.add_sector_degrees (S := region) InsetTube.markedTube
      Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one
  have eqn : v = (2 : ℂ) • emptyClass (S := region) InsetTube.markedTube := by
    apply Region.PhaseLift.forget_injective (PhaseLift.hasLogarithms
        (preservesIdentity Khovanov.SignedOperations.operations))
      (BallSplitting.TubeBoundary.isPreconnected_edge (S := region) InsetTube.markedTube radius_pos Tube.tubeRadius_lt_one)
    change Region.PhasedModule.forget _ (composeSectors (S := region) InsetTube.markedTube
        pairedProfile f.cls g.cls) = Region.PhasedModule.forget _ ((2 : ℂ) • _)
    rw [map_smul]
    unfold composeSectors emptyClass
    rw [Gluing.sew_cls, Region.PhasedModule.forget_cls, Region.PhasedModule.forget_cls]
    change ((semicircle.completes_complement.phasedGluing (S := region) InsetTube.markedTube
          Tube.tubeRadius_lt_one pairedProfile pairedProfile).glueFilling f.underlying
        g.underlying).cls = _
    rw [hf, hg]
    exact Tube.ConnectedTrace.auxiliary_eq_two_vacuum (S := region) InsetTube.markedTube
      Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one
      (PairEvaluation.ballData Khovanov.SignedOperations.movieData)
      (Khovanov.DiagramOperations.splitFillingsSpan Khovanov.SignedOperations.movieData) (Tube.ConnectedTrace.hasConnectedTrace_labels Khovanov.SignedOperations.diagrams Khovanov.SignedOperations.operations)
  refine ⟨cost, eqn, ?_, ?_⟩
  · rw [eqn, map_smul, capCoordinates_empty_pair.1]
    ext <;> norm_num
  · rw [eqn, map_smul, closeCap_empty_pair.1]

end ClosedSkein.Sectors

end

end OAI.Geometry.ExoticSphere
