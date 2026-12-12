import OAI.Geometry.Manifold.Gluing.CollarSlice

/-!
The collars of the bars and the caps give smooth cut presentations along the eastern boundary.
-/

namespace OAI.Geometry.ExoticSphere.EasternCut

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold
open Manifold.Gluing Manifold.Gluing.AdjoinClosed Manifold.Gluing.CollarSlice
open BoundaryFraming BoundaryFraming.BoundaryCycles _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
  Lattice.AttachingRegions
open Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Bars.Exterior (Boundary Space attachment)
open CapGluing (CapSpace caps)
open WesternInset
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

def layerCorner :=
  CollarSlice.splitSlice West.attachment.boundaryAtlas (WestCorner.split West.attachment)
 West.attachment.body (WestCorner.compatibleAtlas West.attachment) Rounding.standard

def OuterBoundary := Boundary ⊕ West.Boundary

instance : TopologicalSpace OuterBoundary :=
  inferInstanceAs (TopologicalSpace (Boundary ⊕ West.Boundary))

end

end OAI.Geometry.ExoticSphere.EasternCut

namespace OAI.Geometry.ExoticSphere.EasternCut

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold
open Manifold.Gluing Manifold.Gluing.AdjoinClosed Manifold.Gluing.CollarSlice
open BoundaryFraming BoundaryFraming.BoundaryCycles _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
  Lattice.AttachingRegions
open Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Bars.Exterior (Boundary Space attachment)
open CapGluing (CapSpace caps)
open WesternInset
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

local instance : T2Space OuterBoundary := inferInstanceAs (T2Space (Boundary⊕West.Boundary))
local instance : CompactSpace OuterBoundary := inferInstanceAs (CompactSpace (Boundary⊕West.Boundary))
local instance : T2Space (EasternExterior CollarSlice.target) := inferInstanceAs (T2Space ↥(easternExterior CollarSlice.target))
local instance : CompactSpace ((OpenManifold.empty 2).X) := inferInstanceAs (CompactSpace Empty)

local instance : CompactSpace Boundary := inferInstanceAs (CompactSpace Exterior.Boundary)

def framedCaps : CollaredManifold CapSpace (OpenManifold.mk Boundary attachment.boundaryAtlas) :=
  caps.transfer (boundaryFraming attachment) (Homeomorph.refl _)

lemma framedCaps_boundary (k : Boundary) :
    framedCaps.collar.boundary k = caps.collar.boundary ((boundaryFraming attachment).symm k) := rfl

local instance : CompactSpace Empty := by infer_instance

end

end OAI.Geometry.ExoticSphere.EasternCut

namespace OAI.Geometry.ExoticSphere.EasternCut

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold
open Manifold.Gluing Manifold.Gluing.AdjoinClosed Manifold.Gluing.CollarSlice
open BoundaryFraming BoundaryFraming.BoundaryCycles _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
  Lattice.AttachingRegions
open Bars Bars.Attachment Manifold.Gluing.PairedCylinder
open Bars.Exterior (Boundary Space attachment)
open CapGluing (CapSpace caps)
open WesternInset
open Manifold.Cutting
open Sum (inl inr)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

lemma cut_glue_equiv {M' X' V' Z' : Type} [TopologicalSpace M'] [TopologicalSpace V']
    [TopologicalSpace X'] [TopologicalSpace Z']
 {K' : OpenManifold 2} {A' : CollaredManifold X' K'} {B' : CollaredManifold V' K'}
   [CompactSpace K'.X] [T2Space X'] [T2Space V']
 (S : CollarGluing A'.collar B'.collar Z') {Zbk : SmoothStructure Z' 3}
 (D' : S.Smooth Zbk)
 (b : Rounding.CornerMap) (O : CollaredManifold M' (OpenManifold.mk Z' Zbk)) :
    (S.roundCorner b (S.splitCorner b O D') Zbk D').PreservesCollar O (Diffeomorph.refl ..)
      (Homeomorph.refl _) := by
   constructor
   · intro w t
     rcases S.tiles_cover b (w,t) with ⟨x,H⟩|⟨y,J⟩
     · change S.rounding b (S.splitCorner b O D') (w, t) = O.collar.map _
       change S.rounding b (S.splitCorner b O D') (w, t) = O.collar.map (w, t)
       rw [← H, S.rounding_red]; rfl
     change S.rounding b (S.splitCorner b O D') (w, t) = O.collar.map (w, t)
     rw [← J, S.rounding_blue]; rfl
   exact ⟨Diffeomorph.refl .., fun x => rfl⟩

local instance : T2Space OuterBoundary := inferInstanceAs (T2Space (Boundary⊕West.Boundary))
local instance : T2Space (EasternExterior CollarSlice.target) := inferInstanceAs (T2Space ↥(easternExterior CollarSlice.target))
local instance : CompactSpace (Empty : Type) := by infer_instance
local instance : CompactSpace ((OpenManifold.empty 2).X) := inferInstanceAs (CompactSpace Empty)

lemma secondCountable_of_isClosedEmbedding {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [SecondCountableTopology Q] {f : P → Q} (e : IsClosedEmbedding f) :
    SecondCountableTopology P :=
 e.isEmbedding.isInducing.secondCountableTopology
local instance : SecondCountableTopology Exterior.Space := secondCountable_of_isClosedEmbedding capGluing.pushout.closed_left
local instance : SecondCountableTopology CapSpace := secondCountable_of_isClosedEmbedding capGluing.pushout.closed_right
local instance : SecondCountableTopology Boundary := secondCountable_of_isClosedEmbedding attachment.boundary.isClosedEmbedding_boundary
local instance : SecondCountableTopology Bars.Space := secondCountable_of_isClosedEmbedding attachment.pushout.closed_right
local instance : SecondCountableTopology West.Space := secondCountable_of_isClosedEmbedding attachment.pushout.closed_left
local instance : SecondCountableTopology West.Boundary := secondCountable_of_isClosedEmbedding West.attachment.body.collar.isClosedEmbedding_boundary
local instance : SecondCountableTopology Unfilled.FilledSpace := secondCountable_of_isClosedEmbedding West.corner.red.isClosedEmbedding_boundary
local instance : SecondCountableTopology (Cylinder.Space (tori Slot)) := secondCountable_of_isClosedEmbedding attachment.boundaryPushout.closed_left
local instance : SecondCountableTopology (Cylinder.Space Bars.boundary) := secondCountable_of_isClosedEmbedding attachment.boundaryPushout.closed_right

def frontPiece : RegionOver AttachingRegions.boundary := { X := Unfilled.FilledSpace, manifold := body }

def layerBoundary : RegionOver AttachingRegions.boundary := { X := Cylinder.Space (tori Slot) ⊕ West.Boundary, manifold := AdjoinClosed.manifold corridors West.attachment.boundaryAtlas }

def barPiece : RegionOver AttachingRegions.boundary := { X := Cylinder.Space Bars.boundary, manifold := PairedCylinder.manifold Bars.gluing }

abbrev doubledBoundary :=
  OpenManifold.mk (West.Boundary ⊕ West.Boundary) (West.attachment.boundaryAtlas.sum
      West.attachment.boundaryAtlas)
local instance t2Space_layer : T2Space (Layer CollarSlice.target) := inferInstanceAs (T2Space ↥(layer CollarSlice.target))
local instance secondCountable_layer : SecondCountableTopology (Layer CollarSlice.target) := inferInstanceAs (SecondCountableTopology ↥(layer CollarSlice.target))
def layerPiece : RegionOver doubledBoundary :=
 { X := Layer CollarSlice.target, hausdorff := t2Space_layer, secondCountable := secondCountable_layer, manifold := sliceManifold West.attachment.body }

abbrev layerRegion : Region 3 := ⟨doubledBoundary, layerPiece⟩

def layerSite : RoundedCorner layerRegion frontPiece layerBoundary where
 M := Layer CollarSlice.target
 hausdorff := t2Space_layer
 secondCountable := secondCountable_layer
 corner := layerCorner
 boundary := doubledBoundary
 gluing := AdjoinClosed.gluing West.attachment.boundaryAtlas (WestCorner.split West.attachment)
 smooth := AdjoinClosed.smooth West.attachment.boundaryAtlas (WestCorner.split West.attachment) (WestCorner.compatibleAtlas West.attachment)
 rounding := Rounding.standard
 roundedEquiv := ⟨Homeomorph.refl _, Diffeomorph.refl .., (cut_glue_equiv _ (AdjoinClosed.smooth West.attachment.boundaryAtlas (WestCorner.split West.attachment) (WestCorner.compatibleAtlas West.attachment)) Rounding.standard (sliceManifold West.attachment.body)).preservesGerm⟩

def stripGluing := CollarGluing.canonical body (PairedCylinder.manifold Bars.gluing)

def barRegion : Region 3 := ⟨(OpenManifold.mk _ (body.gluedAtlas (PairedCylinder.manifold Bars.gluing) EasternCut.stripGluing.pushout)), { X := Bars.Space, manifold := EasternCut.stripGluing.roundCorner Rounding.standard Bars.corner _ EasternCut.stripGluing.smooth_gluedAtlas }⟩

def barSite : RoundedCorner barRegion frontPiece barPiece where
 M := Bars.Space; corner := Bars.corner
 boundary := OpenManifold.mk _ (body.gluedAtlas (PairedCylinder.manifold Bars.gluing) EasternCut.stripGluing.pushout)
 gluing := EasternCut.stripGluing
 smooth := EasternCut.stripGluing.smooth_gluedAtlas
 rounding := Rounding.standard
 roundedEquiv := CollaredEquiv.refl barRegion.overBoundary

abbrev boundaryRegion := Region.ofClosed attachment.boundaryAtlas

local instance : CompactSpace boundaryRegion.boundary.X := inferInstanceAs (CompactSpace Empty)
abbrev exteriorBoundary := OpenManifold.mk Boundary attachment.boundaryAtlas

abbrev capRegion : Region 3 := ⟨exteriorBoundary, { X := CapSpace, manifold := framedCaps }⟩

end

end OAI.Geometry.ExoticSphere.EasternCut
