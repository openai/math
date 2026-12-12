import OAI.Geometry.ExoticSphere.EasternCut
import OAI.Geometry.Manifold.Gluing.PrismRotation

/-!
A smooth rotation of the corner prism identifies the capped manifold with the gluing obtained by
joining the bars and caps before attaching the western piece.
-/

namespace OAI.Geometry.ExoticSphere.PrismRotation

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold
open Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Manifold.TorusGluing BoundaryFraming
  BoundaryFraming.BoundaryCycles Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Bars.Exterior (Boundary attachment)
open Manifold.Gluing.TripleGluing
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

abbrev barBody := manifold Bars.gluing

abbrev capCorner :=
  attachment.decomposition.splitCorner Rounding.standard EasternCut.framedCaps
    attachment.compatibleAtlas

def capPresentation :
    CollarGluing attachment.gluedManifold.collar EasternCut.framedCaps.collar CappedManifold where
 i := capGluing.i
 j := capGluing.j
 pushout := {
   closed_left := capGluing.pushout.closed_left
   closed_right := capGluing.pushout.closed_right
   onto := capGluing.pushout.onto
   eq_iff := by
     intro x y
     have h (k) :
         (CapGluing.framedExterior attachment).collar.boundary
           ((boundaryFraming attachment).symm k) = attachment.boundary.boundary k :=
       (CapGluing.framedExterior_collar attachment ((boundaryFraming attachment).symm k) 0).trans (congrArg (fun k => attachment.collarMap (k, 0)) ((boundaryFraming attachment).apply_symm_apply k))
     refine (capGluing.pushout.eq_iff x y).trans ?_; constructor
     · rintro ⟨w, j, k⟩; exact ⟨boundaryFraming attachment w, ((h (boundaryFraming attachment w)).symm.trans (congrArg (CapGluing.framedExterior attachment).collar.boundary (Diffeomorph.symm_apply_apply (boundaryFraming attachment) w))).trans j,
             ((EasternCut.framedCaps_boundary _).trans (congrArg _ (Diffeomorph.symm_apply_apply (boundaryFraming attachment) w)) ).trans k⟩
     rintro ⟨w, j, k⟩; exact ⟨(boundaryFraming attachment).symm w, (h w).trans j, (EasternCut.framedCaps_boundary w).symm.trans k⟩ }

def cappedPrism :
    Prism West.corner Bars.corner capCorner Bars.Exterior.Space Boundary CappedManifold where
 firstGluing := attachment
 boundaryAtlas := attachment.boundaryAtlas
 smooth_boundary := attachment.compatibleAtlas
 cap := EasternCut.framedCaps
 cap_corner := rfl
 capGluing := capPresentation

set_option maxHeartbeats 2200000 in
lemma isLocalDiffeomorph_atlas : cappedPrism.atlas.LocalDiffeo capGluing.atlas id := by
 intro x
 rcases (CollaredManifold.seamAtlas cappedPrism.sewnManifold EasternCut.framedCaps capPresentation.pushout).covers x with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
 · exact SmoothStructure.LocalDiffeoAt.cancel_right (cappedPrism.smooth_capGluing.red u)
     (capGluing.compatible_atlas.red u)
 · exact SmoothStructure.LocalDiffeoAt.cancel_right (cappedPrism.smooth_capGluing.blue u)
     (capGluing.compatible_atlas.blue u)
 apply SmoothStructure.LocalDiffeoAt.cancel_right (cappedPrism.smooth_capGluing.tube_local u)
 erw [show id ∘ capPresentation.tube = capGluing.tube ∘ Prod.map (boundaryFraming attachment).symm
     id by
   funext p
   rcases p with ⟨k, t⟩
   rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
   · change capPresentation.tube (k, Band.pos t) = capGluing.tube (_, Band.pos t)
     rw [capPresentation.tube_pos, capGluing.tube_pos]; rfl
   change capPresentation.tube (k, Band.neg t) = capGluing.tube (_, Band.neg t)
   rw [capPresentation.tube_neg, capGluing.tube_neg]; apply congrArg capGluing.i
   erw [CapGluing.framedExterior_collar, Diffeomorph.apply_symm_apply]; rfl]
 exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
     (boundaryFraming attachment).symm.isLocalDiffeomorph bandAtlas.id_local)
   capGluing.compatible_atlas.tube_local _

abbrev EasternPiece := (Bars.corner.blue.span capCorner.blue).Pushout

def easternGluing :
    CornerGluing Bars.corner.swap.toCornerCollars capCorner.swap.toCornerCollars EasternPiece
      West.Boundary := {
 i := (Bars.corner.blue.span capCorner.blue).inl
 j := (Bars.corner.blue.span capCorner.blue).inr
 pushout := (Bars.corner.blue.span capCorner.blue).isPushout
 p := (WestCorner.split West.attachment).i
 q := (WestCorner.split West.attachment).j
 boundaryPushout := (WestCorner.split West.attachment).pushout }

abbrev RotatedManifold := (easternGluing.boundary.span West.attachment.body.collar).Pushout

def rotatedPrism :
    Prism Bars.corner.swap capCorner.swap West.corner EasternPiece West.Boundary
      RotatedManifold where
 firstGluing := easternGluing
 boundaryAtlas := West.attachment.boundaryAtlas
 smooth_boundary := WestCorner.compatibleAtlas West.attachment
 cap := West.attachment.body
 cap_corner := rfl
 capGluing := ⟨(easternGluing.gluedManifold.collar.span West.attachment.body.collar).inl, (easternGluing.gluedManifold.collar.span West.attachment.body.collar).inr, (easternGluing.gluedManifold.collar.span West.attachment.body.collar).isPushout⟩

abbrev seamPoint : AttachingRegions.boundary.X := AttachingRegions.charts.chart (port2 1) (1, 1)

open WesternInset

variable (u : ℝ) (hu : 0 < u) (e : cappedPrism.normalTube u ⊆
    (WesternInset.core CollarSlice.target)ᶜ)

def rotationEquiv : capGluing.atlas.Diffeo rotatedPrism.atlas :=
  ((show cappedPrism.atlas.Diffeo capGluing.atlas from
     IsLocalDiffeomorph.diffeomorphOfBijective isLocalDiffeomorph_atlas bijective_id).symm.trans (cappedPrism.rotationDiffeo rotatedPrism seamPoint u hu))

end

end OAI.Geometry.ExoticSphere.PrismRotation

namespace OAI.Geometry.ExoticSphere.PrismRotation

open Set Function _root_.Topology Metric TopologicalSpace _root_.Manifold Filter
open Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Manifold.TorusGluing BoundaryFraming
  BoundaryFraming.BoundaryCycles Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Bars.Exterior (Boundary attachment)
open Manifold.Gluing.TripleGluing
open WesternInset
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
namespace CollarTransport

abbrev insetDepth : OpenUnit := ⟨1/4, by norm_num, by norm_num⟩

def AvoidsWesternCore (u : ℝ) := cappedPrism.normalTube u ⊆ (core insetDepth)ᶜ

variable (u : ℝ) (h : 0 < u)
include h
-- Ensure `RotatedManifold` compact.
instance : CompactSpace EasternPiece := by infer_instance

instance : T2Space RotatedManifold := by infer_instance

instance : CompactSpace RotatedManifold := by infer_instance

variable (e : AvoidsWesternCore u)
include e

omit e
variable (r : OpenUnit)
local instance : CompactSpace ((OpenManifold.mk _ West.attachment.boundaryAtlas).X) := inferInstanceAs (CompactSpace West.Boundary)

end CollarTransport
end

end OAI.Geometry.ExoticSphere.PrismRotation
