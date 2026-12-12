import OAI.Geometry.Manifold.Gluing.RoundingSymmetry

/-!
The bar and the rounded cap share a face. Gluing along this face leaves the seam and slot faces on
the boundary.
-/

namespace OAI.Geometry.ExoticSphere.CapCut

open CapGluing ExoticSphere WesternInset
open Manifold.Gluing Bars Manifold.Surface Bars.Attachment Manifold.Gluing.PairedCylinder
open EasternCut
open _root_.OAI.Geometry.ExoticSphere.Bars.Exterior (Boundary attachment)
open PrismRotation
open PrismRotation.CollarTransport
open BoundaryFraming BoundaryFraming.BoundaryCycles _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.TorusGluing
open Manifold.Gluing.TripleGluing
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 12288

local instance sewn_secondCountable : SecondCountableTopology Bars.Exterior.Space := secondCountable_of_isClosedEmbedding capGluing.pushout.closed_left
local instance : SecondCountableTopology Bars.Space := secondCountable_of_isClosedEmbedding attachment.pushout.closed_right
local instance : T2Space PrismRotation.EasternPiece := inferInstance
local instance boundary_secondCountable : SecondCountableTopology Bars.Exterior.Boundary := secondCountable_of_isClosedEmbedding attachment.boundary.isClosedEmbedding_boundary
local instance : SecondCountableTopology CapSpace := secondCountable_of_isClosedEmbedding capGluing.pushout.closed_right
local instance closed_secondCountable : SecondCountableTopology RotatedManifold := rotatedPrism.atlas.secondCountable
local instance : SecondCountableTopology PrismRotation.EasternPiece := secondCountable_of_isClosedEmbedding rotatedPrism.capGluing.pushout.closed_left

abbrev rightBlue : Manifold.Cutting.RegionOver AttachingRegions.boundary where
 X := Cylinder.Space (tori Slot)
 hausdorff := by infer_instance
 secondCountable := secondCountable_of_isClosedEmbedding attachment.boundaryPushout.closed_left
 manifold := corridors

def barCut : Manifold.Cutting.RoundedCorner barRegion barPiece frontPiece where
 M := Bars.Space
 corner := Bars.corner.swap
 boundary := barSite.boundary
 gluing := barSite.gluing.swap
 smooth := barSite.smooth.flip
 rounding := barSite.rounding.flip
 roundedEquiv :=
    ⟨ Homeomorph.refl _, Diffeomorph.refl ..,
      (CollarGluing.swap_preservesCollar barSite.gluing Bars.corner barSite.rounding barSite.smooth).preservesGerm ⟩

def crownCut : Manifold.Cutting.RoundedCorner capRegion barPiece rightBlue where
 M := CapSpace
 corner := capCorner.swap
 boundary := OpenManifold.mk Bars.Exterior.Boundary attachment.boundaryAtlas
 gluing := attachment.decomposition.swap
 smooth := attachment.compatibleAtlas.flip
 rounding := Rounding.standard.flip
 roundedEquiv :=
    ⟨ Homeomorph.refl _, Diffeomorph.refl ..,
      ((CollarGluing.swap_preservesCollar attachment.decomposition capCorner Rounding.standard attachment.compatibleAtlas).trans (cut_glue_equiv attachment.decomposition attachment.compatibleAtlas Rounding.standard framedCaps)).preservesGerm ⟩

abbrev sewnRegion : Manifold.Cutting.Region 3 := ⟨OpenManifold.mk Lattice.West.Boundary rotatedPrism.boundaryAtlas, {X := PrismRotation.EasternPiece, manifold := rotatedPrism.sewnManifold}⟩

def boundaryDiffeo : easternGluing.boundaryManifold.atlas.Diffeo rotatedPrism.boundaryAtlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective
  (TripleGluing.boundary_id_local (P := rotatedPrism.seam) rotatedPrism.seam.smooth_gluedAtlas
      rotatedPrism.smooth_boundary) bijective_id

end

end OAI.Geometry.ExoticSphere.CapCut
