import OAI.Geometry.ExoticSphere.ApertureAlgebra.Stacking
import OAI.Geometry.Skein.AuxiliaryTorus
import OAI.Geometry.Skein.NestedTubes

/-!
Inclusion from an inset tube induces skein and phased equivalences used to evaluate the empty
filling and the parallel pair.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap unitInterval
open TopologicalSpace Set Filter Function
open Skein Skein.SeparatingCut ParallelCore Skein.Sector Skein.Sector.Region
open Skein.AnnularTrace SlotFraming.Collar
open WesternCollar
open SlotChart.End
open ApertureAlgebra

noncomputable section
namespace Aperture.PhaseLift

variable {W : Ambient} {A : Region W} (n : A.TrivialBoundary) (x : ThomCollapse.NullSurface W.X)
    (v : x.nullHomotopy.support ⊆ A.freeRegion)

variable {B : BallOperations} (e : Reparametrization.PreservesIdentity B)
  (k : SlotFraming.Incidence.Corridor)
local notation "W•" => SlotFraming.PieceInclusion.cut e
abbrev slot (k : SlotFraming.Incidence.Corridor) := SlotChart.emptyPiece Orientation.induced e k
local notation "X•" => slot e k
lemma isPreconnected_edge : IsPreconnected (slot e k).edge :=
   NestedTubes.Boundary.isPreconnected_tube (S := W•) (SlotChart.chart k)
     SlotChart.timeLane.toHomeomorph (0 : ℝ) (1/2) (-(7/4)) (7/4)
     (by norm_num) (by norm_num) (by
       intro p v
       exact SlotChart.closedRect_subset_source k v)

lemma hasLogarithms : Phases.HasCircleLogs (univ : Set (W•).X) := by
  let p : ClosedFilling W• := record (emptyFilling W•)
  have t : Phases.HasCircleLogs p.puncturedSlab := (uses_sphere Orientation.induced e).logs p
  rwa [show p.puncturedSlab = univ from ?_] at t
  simp only [p]; erw [RelativeFilling.puncturedSlab, emptyFilling_eq, exterior, Ambient.lo_time, Ambient.hi_time, Ambient.slab_all, vacuum_slots, holes_nil, sdiff_empty]

theorem forget_injective : Injective (Region.PhasedModule.forget X•) :=
  Region.PhaseLift.forget_injective (hasLogarithms e) (isPreconnected_edge e k)

lemma include_pair :
    (SlotFraming.PieceInclusion.Inclusion.of_interior (A := Tube.zone (W := W•)
          (SlotFraming.Shear.tube 8 target)) TrivialBoundary.idle
        (SlotChart.emptyPiece_nil Orientation.induced e 8)
        (SlotFraming.Shear.region_subset_slot Orientation.induced e 8 target)).includePhased
    ((Meridian.PhasedBoundaryLink.cores Tube.outerRadius_lt_radius).closure (S := W•)
        (SlotFraming.Shear.tube 8 target) Tube.radius_lt_one).cls =
      (MarkedTube.inclusion e).includePhased MarkedTube.pairClass := by
  apply forget_injective e 8
  erw [SlotFraming.PieceInclusion.Inclusion.forget_includePhased,
      SlotFraming.PieceInclusion.Inclusion.forget_includePhased, Tube.forgetPhase_closure,
      MarkedTube.pairClass, Tube.forgetPhase_closure]
  exact MarkedTube.target_cls_eq_marked Orientation.induced e

end Aperture.PhaseLift

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Skein Skein.SeparatingCut WesternCollar
open SlotChart
open OAI.Algebra.BigradedComplex
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.AnnularTrace
open ApertureAlgebra
open Skein.Sector.Meridian.Transport

noncomputable section
namespace Aperture.Inset

variable {D : BallOperations} (e : Reparametrization.PreservesIdentity D)
variable (k : SlotFraming.Incidence.Corridor) (b : End)
local notation "W•" => SlotFraming.PieceInclusion.cut e
abbrev slot := emptyPiece Orientation.induced e k

abbrev tube := Tube.zone (W := W•) (SlotFraming.Shear.tube k b)

theorem inclusion : SlotFraming.PieceInclusion.Inclusion (Inset.tube e k b) (slot e k) :=
 .of_interior TrivialBoundary.idle (emptyPiece_nil Orientation.induced e k)
   (SlotFraming.Shear.region_subset_slot ..)

-- Coordinate inclusions. Angular leg is affine inside the closed rectangle in common coordinates.
private def closedDisk := nearLeg b '' Metric.closedBall 0 Tube.radius

private def openDisk := nearLeg b '' Metric.ball 0 Tube.radius
local notation "o" => nearLeg b 0
private lemma closedDisk_subset : Inset.closedDisk b ⊆ openRect := by
  rintro x ⟨u, p, rfl⟩; exact nearLeg_mem_openRect b u (le_trans (mem_closedBall_zero_iff.mp p) Tube.radius_lt_one.le)

private lemma center_mem_openDisk : o ∈ openDisk b := mem_image_of_mem _ (Metric.mem_ball_self
  (by norm_num [Tube.radius] : 0 < OAI.Geometry.Skein.AnnularTrace.Tube.radius))

private lemma convex_image (X : Set (Euclidean 2)) (h : Convex ℝ X) :
    Convex ℝ (nearLeg b '' X) := by
  have p := (h.linear_image ((shrink b).toLinearEquiv.toLinearMap)).translate (endCenter b)
  rw [image_image] at p; exact p

private lemma chart_image (X : Set (Euclidean 2)) :
    (legTube k b).chart '' (univ ×ˢ X) = chart k '' (univ ×ˢ (nearLeg b '' X)) := by
  ext i; constructor
  · rintro ⟨⟨p, v⟩, d, rfl⟩
    exact ⟨((endAction k b).act p, nearLeg b v), ⟨trivial, mem_image_of_mem _ d.2⟩, rfl⟩
  rintro ⟨⟨p, w⟩, ⟨-, v, d, rfl⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (endAction k b).diffeomorph.surjective p
  exact ⟨(q, v), ⟨trivial, d⟩, rfl⟩

private def tubeFibers :
    NestedTubes.ConvexTube.Fibers (S := W•) (chart k) o (Inset.tube e k b) where
  inner := openDisk b
  outer := Inset.closedDisk b
  isOpen_inner := (affineDiffeomorph (endCenter b) (shrink b)).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  isCompact_outer := (isCompact_closedBall ..).image (near_smooth b).continuous
  center_mem := center_mem_openDisk b
  inner_subset_outer := image_mono Metric.ball_subset_closedBall
  convex_inner := convex_image _ _ (convex_ball ..)
  convex_outer := convex_image _ _ (convex_closedBall ..)
  carrier_eq := (SlotFraming.Shear.region_reparametrize (U := W•) _ _).trans (chart_image k b _)
  free_eq := (SlotFraming.Shear.free_reparametrize (U := W•) _ _).trans (chart_image k b _)

private def slotFibers : NestedTubes.ConvexTube.Fibers (S := W•) (chart k) o (slot e k) where
  inner := openRect
  outer := closedRect
  inner_subset_outer := openRect_subset
  carrier_eq := rfl
  free_eq := rfl
  isOpen_inner := isOpen_rect
  isCompact_outer := isCompact_rect
  center_mem := closedDisk_subset b ((tubeFibers e k b).inner_subset_outer (center_mem_openDisk b))
  convex_inner := convex_openRect
  convex_outer := ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage timeLane.toLinearMap

def inverses : NestedTubes.Compression.Inverses (Inset.inclusion e k b) :=
  Classical.choice (NestedTubes.ConvexTube.nonempty_inverses (U := grid) (c := chart k)
   (((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_preimage timeLane.toLinearMap)
   grid_open (closedRect_subset_grid (openRect_subset (closedDisk_subset b
           ((tubeFibers e k b).inner_subset_outer (center_mem_openDisk b)))))
   (fun _ h => h) (Inset.inclusion e k b) (tubeFibers e k b) (slotFibers e k b) ((closedDisk_subset b).trans openRect_subset) closedRect_subset_grid)

abbrev skeinEquiv : Filling.SkeinModule (Inset.tube e k b) ≃ₗ[ℂ] Filling.SkeinModule (slot e k) :=
  (inverses e k b).skeinEquiv

abbrev phasedEquiv : Region.PhasedModule (Inset.tube e k b) ≃ₗ[ℂ] Region.PhasedModule (slot e k) :=
  (inverses e k b).phasedEquiv

lemma skeinEquiv_apply (x) :
    skeinEquiv e k b x = SlotFraming.includeSlotTube (H := D) e k b x := rfl

lemma forget_phasedEquiv (x) :
    Region.PhasedModule.forget (slot e k) (phasedEquiv e k b x) = skeinEquiv e k b
      (Region.PhasedModule.forget (Inset.tube e k b) x) :=
  (Inset.inclusion e k b).forget_includePhased x

end Aperture.Inset

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology Function Cap Matrix Kronecker DirectSum
open Skein Skein.SeparatingCut Cap
open WesternCollar SlotChart
open OAI.Algebra.BigradedComplex Skein.AnnularTrace Skein.AnnularTrace.GL2Word
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
  Skein.Sector.Region.Filling
open ApertureAlgebra
open SectorClosure (semicircle_endpoints semicircle zeroCut)

noncomputable section
namespace Aperture.TubeEvaluation

variable {S : Ambient} (T : FramedTube S.X)

local notation "ω" => Tube.radius_lt_one
local notation "τ" => Tube.outerRadius_lt_radius
local notation "Ξ" => semicircle
local notation "a●" => (corePair Tube.outerRadius_lt_radius)
variable (κ : Tube.LabelData.Data S.ballData)

lemma halfArc_subset_straightArc : (Ξ).closedArc ⊆ Tube.AuxiliaryTorus.straightArc := by
  rintro x ⟨t, w, rfl⟩; apply mem_image_of_mem; let i := Tube.AuxiliaryTorus.DepthProfile.center_lt_core
  change t ∈ Icc (Ξ).lo (Ξ).hi at w
  rw [semicircle_endpoints.1, semicircle_endpoints.2] at w
  exact ⟨by linarith [w.1], by unfold Tube.AuxiliaryTorus.DepthProfile.center at *; linarith [w.2]⟩

set_option quotPrecheck false
local notation "M●" => (κ.slim τ (Snow.till (S:=S) T))

abbrev emptyCylinder := Tube.cylinder (W := S) T Tube.empty

abbrev emptyFilling : Region.PhasedFilling (Tube.zone (W := S) T) :=
  TrivialBoundary.empty TrivialBoundary.idle

lemma emptyCylinder_eq : (emptyCylinder T) = (TubeEvaluation.emptyFilling T).underlying :=
  congrArg (fun x : Region.PhasedFilling (Tube.zone (W := S) T) => x.underlying)
    (PhasedBoundaryLink.empty_closure T ω)

def eval : SkeinModule (Tube.zone (W := S) T) →ₗ[ℂ] (ℂ × ℂ) := Tube.Filling.tubeEvaluation T τ ω κ

lemma eval_empty : eval T κ (emptyCylinder T).cls = (1, 0) :=
  Tube.Filling.tubeEvaluation_vacuum _ _ _ _

lemma eval_pair : eval T κ (Tube.cylinder (W := S) T a●).cls = (4, 1) :=
  Tube.Filling.tubeEvaluation_pair _ _ _ _

end Aperture.TubeEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap Matrix Kronecker DirectSum
open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG
open WesternCollar SlotChart
open OAI.Algebra.BigradedComplex Skein.AnnularTrace Skein.AnnularTrace.GL2Word
open ParallelCore Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.Sector.Meridian.Transport
  Skein.Sector.Region.Filling
open ApertureAlgebra
open SectorClosure (semicircle_endpoints semicircle zeroCut)
open SlotChart.End
open Cap

noncomputable section
namespace Aperture.PairEvaluation
variable (m : Khovanov.DiagramOperations.MovieData)

local notation "G" => Khovanov.DiagramOperations.reconstruct m
local notation "w" => preservesIdentity (Khovanov.DiagramOperations.reconstruct m)
local notation "W•" => SlotFraming.PieceInclusion.cut (preservesIdentity (Khovanov.DiagramOperations.reconstruct m))
local notation "T" => SlotFraming.Shear.tube 8 End.target

local notation "ω" => Tube.radius_lt_one

local notation "Ψ" => (Inset.skeinEquiv (preservesIdentity (Khovanov.DiagramOperations.reconstruct m)) 8 End.target)
local notation "η" => (Inset.phasedEquiv (preservesIdentity (Khovanov.DiagramOperations.reconstruct m)) 8 End.target)

open TubeEvaluation

abbrev ballData : Tube.LabelData.Data (Khovanov.DiagramOperations.ballOperations m) :=
  Tube.LabelData.fromDiagram Khovanov.Diagram.chooseDiagram
    (Khovanov.DiagramOperations.reconstruct m) (Khovanov.DiagramOperations.disk_compatible m)
    (Khovanov.DiagramOperations.splitFillingsSpan m)
local notation "κ" => ballData m

abbrev insetPair :
    Region.PhasedFilling (Inset.tube (preservesIdentity (Khovanov.DiagramOperations.reconstruct m))
        8 End.target) :=
    (PhasedBoundaryLink.cores Tube.outerRadius_lt_radius).closure (S := W•) T ω

lemma phasedEquiv_pair : η (insetPair m).cls = (MarkedSlab.paired G).cls :=
    (PhaseLift.include_pair (w)).trans (MarkedSlab.paired_cls _).symm

lemma phasedEquiv_empty :
    η (TubeEvaluation.emptyFilling (S := W•) T).cls = (MarkedSlab.empty G).cls :=
    ((Inset.inclusion w 8 End.target).includePhased_class _).trans (Extension.glue_empty_cls
        (Inset.inclusion w 8 End.target).gluing
      _ TrivialBoundary.idle (emptyPiece_nil Orientation.induced _ _))

def skeinEval : Filling.SkeinModule (markedRegion G) →ₗ[ℂ] (ℂ × ℂ) :=
  (eval (S := W•) T κ).comp (Ψ).symm.toLinearMap

def phasedEval : MarkedModule (Khovanov.DiagramOperations.reconstruct m) →ₗ[ℂ] (ℂ × ℂ) :=
  (skeinEval m).comp (Region.PhasedModule.forget (Inset.slot w 8))

lemma skeinEval_inclusion (x : Filling.SkeinModule (Inset.tube w 8 target)) :
    skeinEval m (SlotFraming.includeSlotTube w 8 target x) = (TubeEvaluation.eval (S := W•) T κ)
      x :=
    congrArg (eval (S := W•) T κ) ((Ψ).symm_apply_apply x)

abbrev emptyClass : MarkedModule G := (MarkedSlab.empty G).cls

abbrev pairClass : MarkedModule G := (MarkedSlab.paired G).cls

lemma phasedEval_empty : phasedEval m (emptyClass m) = (1, 0) := by
  unfold emptyClass; rw [← phasedEquiv_empty m]
  unfold phasedEval; rw [LinearMap.comp_apply, Inset.forget_phasedEquiv, Inset.skeinEquiv_apply, skeinEval_inclusion, Region.PhasedModule.forget_cls]
  exact (congrArg (eval (S := W•) T κ) (congrArg Filling.cls (TubeEvaluation.emptyCylinder_eq
          (S := W•) T))).symm.trans
    (TubeEvaluation.eval_empty (S := W•) T κ)

lemma phasedEval_pair : phasedEval m (pairClass m) = (4, 1) := by
  unfold pairClass; rw [← phasedEquiv_pair m, phasedEval, LinearMap.comp_apply, Inset.forget_phasedEquiv, Inset.skeinEquiv_apply, skeinEval_inclusion, Region.PhasedModule.forget_cls]
  exact eval_pair (S := W•) T κ

end Aperture.PairEvaluation

end

end OAI.Geometry.ExoticSphere
