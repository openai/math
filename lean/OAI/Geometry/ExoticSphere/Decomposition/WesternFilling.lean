import OAI.Geometry.ExoticSphere.Lattice.CutPullback
import OAI.Geometry.Manifold.Collars.CornerSplitting

/-!
A cut of the unfilled western piece extends over the solid torus when its boundary coordinates agree
with the surgery band.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

namespace Move
variable {r : ℕ} {X Y W Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace Z] {K : OpenManifold r} {a : CollaredManifold X K}
    {b : CollaredManifold Y K}
  {A : SmoothStructure W (r+1)} {B : SmoothStructure Z (r+1)}
  (s : CollarGluing a.collar b.collar W) (e : A.Diffeo B)

def slit : CollarGluing a.collar b.collar Z where
  i := e ∘ s.i
  j := e ∘ s.j
  pushout := by
    refine ⟨e.toHomeomorph.isClosedEmbedding.comp s.pushout.closed_left,
      e.toHomeomorph.isClosedEmbedding.comp s.pushout.closed_right,
      fun x y => e.injective.eq_iff.trans (s.pushout.eq_iff x y), ?_⟩
    intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rcases s.pushout.onto x with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

lemma run : (slit s e).tube = e ∘ s.tube := by
  funext ⟨x, t⟩
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [CollarGluing.tube_pos, comp_apply, CollarGluing.tube_pos]; rfl
  · rw [CollarGluing.tube_neg, comp_apply, CollarGluing.tube_neg]; rfl

lemma smoothCut (d : s.Smooth A) : (slit s e).Smooth B :=
  ⟨d.red.comp e.isLocalDiffeomorph, d.blue.comp e.isLocalDiffeomorph,
    by rw [run]; exact d.tube_local.comp e.isLocalDiffeomorph⟩

end Move

abbrev lattice := WestCut.region (roundedBody West.atlasCompatible)

abbrev west := WestCut.region West.attachment.body

instance : CompactSpace lattice.X := inferInstanceAs (CompactSpace Exterior)

instance : CompactSpace lattice.boundary.X :=
  Manifold.Collars.CompactPiece.boundaryCompact lattice.overBoundary inferInstance

abbrev boundaryCut := (cutDecomposition West.atlasCompatible).swap

lemma boundaryCut_smooth : boundaryCut.Smooth lattice.boundary.atlas :=
  (cutAtlas West.atlasCompatible).flip

abbrev surgeryRegion := range boundaryCut.i ∪ range boundaryCut.tube

variable {A B : Region 3} {N : Region 2} [CompactSpace N.boundary.X]
variable (j : Manifold.Collars.CornerSplitting lattice A B N)

def inducedCut := Move.slit boundaryCut j.cut.gluedEquiv.boundaryMap.symm

structure SeparatesFilling : Prop where
  held : ∀ y ∈ surgeryRegion, lattice.manifold.collar.boundary y ∈ range j.L.inclusion
  away : ∀ y ∈ surgeryRegion, ∀ z t, j.L.seamCollar z t ≠ lattice.manifold.collar.boundary y

lemma inducedCut_i (x) : j.cut.gluedEquiv.boundaryMap ((inducedCut j).i x) = boundaryCut.i x :=
  j.cut.gluedEquiv.boundaryMap.apply_symm_apply _

lemma inducedCut_run (x) :
    j.cut.gluedEquiv.boundaryMap ((inducedCut j).tube x) = boundaryCut.tube x := by
  rw [inducedCut, Move.run, comp_apply]
  exact j.cut.gluedEquiv.boundaryMap.apply_symm_apply _

variable (h : SeparatesFilling j)

include h in
lemma contained_in_exterior : j.cut.gluedEquiv.boundaryMap ⁻¹' surgeryRegion ⊆
    range (j.cut.gluing.p ∘ j.leftExterior.manifold.inner.f) := by
  intro y hy
  obtain ⟨x, hx⟩ := h.held _ hy
  have e : j.L.site.roundedEquiv.homeomorph.symm x ∈ range j.L.site.corner.blue.boundary := by
    rw [← j.L.preimage_boundary]; exact ⟨_, hx.symm⟩
  obtain ⟨z, hz⟩ := e
  have e : A.manifold.collar.boundary (j.L.outerInBoundary z) = x := by
    rw [j.L.boundary_outerInBoundary, hz, Homeomorph.apply_symm_apply]
  obtain ⟨z', _, g⟩ := j.L.strict (j.L.outerInBoundary z) _ (e.symm ▸ hx)
    (by rintro ⟨w, b⟩; exact h.away _ hy w 0 b)
  exact ⟨z', j.cut.gluedEquiv.boundaryMap.injective g⟩

include h in
lemma far : Disjoint (j.cut.gluedEquiv.boundaryMap ⁻¹' surgeryRegion)
    (j.cut.gluing.p '' range j.leftExterior.manifold.collar.map) := by
  apply disjoint_left.mpr
  rintro _ hy ⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩
  exact h.away _ hy _ _ (j.L.outerInBoundary_cornerCoords x t).symm

include h in
lemma inside : Contained (J := j.cut.gluing) (inducedCut j) := by
  have i : range (inducedCut j).i ⊆ j.cut.gluedEquiv.boundaryMap ⁻¹' surgeryRegion := by
    rintro _ ⟨x, rfl⟩
    rw [mem_preimage, inducedCut_i]
    exact Or.inl (mem_range_self _)
  have r : range (inducedCut j).tube ⊆ j.cut.gluedEquiv.boundaryMap ⁻¹' surgeryRegion := by
    rintro _ ⟨x, rfl⟩
    rw [mem_preimage, inducedCut_run]
    exact Or.inr (mem_range_self _)
  exact ⟨i.trans (contained_in_exterior j h), r.trans (contained_in_exterior j h),
    (far j h).mono_left i, (far j h).mono_left r⟩

include h in
def inducedBoundaryData : MarkedCylinder j.cut.left.corner j.cut.right.corner j.cut.gluing where
  boundaryEquiv := j.cut.gluedEquiv.boundaryMap
  homeomorph := j.cut.gluedEquiv.homeomorph
  germ := j.cut.gluedEquiv.preservesGerm
  decomposition := inducedCut j
  cylinder_eq := inducedCut_i j
  collar_eq x t := inducedCut_run j (x, t)
  compatibleAtlas := Move.smoothCut boundaryCut j.cut.gluedEquiv.boundaryMap.symm boundaryCut_smooth
  inside := inside j h

abbrev boundaryComparison :=
  commonChart j.cut.left.gluing j.cut.left.smooth (inducedBoundaryData j h).decomposition
  (inducedBoundaryData j h).inside

lemma detect (z v)
    (g : j.L.inclusion (A.manifold.collar.boundary (j.cut.left.roundedEquiv.boundaryMap z)) =
      lattice.manifold.collar.boundary (j.L.edge v)) :
    z = j.cut.left.gluing.j v :=
  j.cut.left.roundedEquiv.boundaryMap.injective
    (A.manifold.collar.isClosedEmbedding_boundary.injective
    (j.L.inclusion_closedEmbedding.injective (g.trans (j.L.edge_outerInBoundary v).symm)))

lemma orbit (z x)
    (g : j.L.inclusion (A.manifold.collar.boundary (j.cut.left.roundedEquiv.boundaryMap z)) =
      lattice.manifold.collar.boundary (boundaryCut.i x)) :
    z = j.cut.left.gluing.j
      (j.leftExterior.manifold.inner.f ((boundaryComparison j h).liftPiece x)) := by
  apply detect j
  have e :=
    (congrArg j.cut.gluedEquiv.boundaryMap ((boundaryComparison j h).map_liftPiece x)).trans
      (inducedCut_i j x)
  exact g.trans (congrArg lattice.manifold.collar.boundary e.symm)

lemma boundary_compatibility (z x)
    (g : j.L.inclusion (A.manifold.collar.boundary (j.cut.left.roundedEquiv.boundaryMap z)) =
      lattice.manifold.collar.boundary (boundaryCut.tube x)) :
    z = j.cut.left.gluing.j
      (j.leftExterior.manifold.inner.f ((boundaryComparison j h).liftTube x)) := by
  apply detect j
  have e :=
    (congrArg j.cut.gluedEquiv.boundaryMap ((boundaryComparison j h).map_liftTube x)).trans
      (inducedCut_run j x)
  exact g.trans (congrArg lattice.manifold.collar.boundary e.symm)

scoped instance cut_compact : CompactSpace j.cut.M :=
  j.cut.gluedEquiv.homeomorph.symm.compactSpace

scoped instance edge_compact : CompactSpace j.cut.Z :=
  j.cut.gluedEquiv.boundaryMap.toHomeomorph.symm.compactSpace

scoped instance edge_t2 : T2Space j.cut.Z :=
  j.cut.gluedEquiv.boundaryMap.toHomeomorph.isEmbedding.t2Space

scoped instance compact_leftExterior : CompactSpace j.leftExterior.X := j.cut.gluing.boundaryPushout.closed_left.compactSpace
scoped instance compact_rightExterior : CompactSpace j.rightExterior.X := j.cut.gluing.boundaryPushout.closed_right.compactSpace

scoped instance cornerL_compact : CompactSpace j.cut.left.M :=
  j.cut.sides.pushout.closed_left.compactSpace

scoped instance cornerR_compact : CompactSpace j.cut.right.M :=
  j.cut.sides.pushout.closed_right.compactSpace

abbrev roundedLeft :=
  j.cut.left.gluing.roundCorner Rounding.standard j.cut.left.corner _ j.cut.left.smooth

scoped instance boundary_compact : CompactSpace j.cut.left.boundary.X :=
  (roundedLeft j).collar.isClosedEmbedding_boundary.compactSpace

scoped instance boundary_t2 : T2Space j.cut.left.boundary.X :=
  (roundedLeft j).collar.isClosedEmbedding_boundary.isEmbedding.t2Space

include j in
lemma N_compact : CompactSpace N.X :=
  j.cut.left.corner.red.isClosedEmbedding_boundary.compactSpace

def leftIdentification : CollaredEquiv { X := j.cut.left.M, manifold := roundedLeft j } A.overBoundary where
  homeomorph := j.cut.left.roundedEquiv.homeomorph
  boundaryMap := j.cut.left.roundedEquiv.boundaryMap
  preservesGerm := by
    unfold roundedLeft
    rw [← j.left_pattern]
    exact j.cut.left.roundedEquiv.preservesGerm

abbrev FootChart :=
  ProductIdentification.ProductGerm j.cut.left.corner j.cut.right.corner
    j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

abbrev oppositePrism := WestCut.region Reattachment.productB

abbrev filledPrism := WestCut.region (IdentifyC.ProductFilling.filledDecomposition.standardRounding
  (CollaredCylinder.corner IdentifyC.filledBody))

open Lattice.WestDecomposition.WestCut.Reattachment.Decomposition
variable {A : Region 3} {N : Region 2} [CompactSpace N.boundary.X]
  (j : Manifold.Collars.CornerSplitting lattice A oppositePrism N) (h : SeparatesFilling j)
    (φ : FootChart j h)

def oppositeCorner_compatible :
    Reattachment.ProductIdentificationB j.cut.right.corner j.cut.right.gluing j.cut.right.smooth :=
  ⟨(leftIdentification j.swap).homeomorph, (leftIdentification j.swap).boundaryMap,
      (leftIdentification j.swap).preservesGerm⟩

variable [CompactSpace N.overBoundary.X]

abbrev pullbackCorner := compactBody (complementBody j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h))

abbrev pullbackAttachment := attachment j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

abbrev pullbackData := restrictedCorner j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

abbrev gluingData := CutPullback.boundaryData j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

abbrev surgeryOrigin := CutPullback.decomposition j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

abbrev originalIdentification := identification j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h)

abbrev alignedData :=
  ProductIdentification.cylinderIdentification j.cut.left.corner j.cut.right.corner
  j.cut.left.gluing j.cut.left.smooth j.cut.gluing (inducedBoundaryData j h) φ

omit [CompactSpace N.overBoundary.X] in
lemma originalIdentification_map (x) :
    (originalIdentification j h).homeomorph x = j.cut.gluedEquiv.homeomorph x := by
  let c := inducedBoundaryData j h
  let V :=
    gluedHomeomorph j.cut.left.gluing j.cut.left.smooth c.decomposition c.compatibleAtlas c.inside
      Rounding.standard
  have b : V x = x := gluedHomeomorph_apply ..
  change j.cut.gluedEquiv.homeomorph (V.symm x) = _
  exact congrArg _ (V.injective ((V.apply_symm_apply x).trans b.symm))

def fill (r : OpenUnit) : Manifold.Collars.CornerSplitting west filledPrism oppositePrism N where
  leftExterior := Reattachment.Decomposition.interfaceBody (Q := pullbackCorner j h)
  rightExterior := j.rightExterior
  cut := Reattachment.Decomposition.cut
    (Q := pullbackCorner j h) (pullbackAttachment j h) j.cut.right.corner (pullbackData j h)
    (gluingData j h) (surgeryOrigin j h) j.cut.right.gluing j.cut.right.smooth
    (alignedData j h φ) (originalIdentification j h) (oppositeCorner_compatible j) r
  left_pattern := rfl
  right_pattern := rfl

variable (r : OpenUnit)

omit [CompactSpace N.overBoundary.X] in
lemma fill_R (x) :
    (fill j h φ r).R.i x = West.attachment.i (j.R.i x) := by
  exact (cut_B
    (Q := pullbackCorner j h) (pullbackAttachment j h) j.cut.right.corner (pullbackData j h)
    (gluingData j h) (surgeryOrigin j h) j.cut.right.gluing j.cut.right.smooth
    (alignedData j h φ) (originalIdentification j h) (oppositeCorner_compatible j) r x).trans
    (congrArg West.attachment.i (originalIdentification_map j h _))

omit [CompactSpace N.overBoundary.X] in
lemma fill_R_sew (x : oppositePrism.X) :
    (fill j h φ r).R.inclusion x = West.attachment.i (j.R.inclusion x) :=
  fill_R j h φ r _

omit [CompactSpace N.overBoundary.X] in
lemma fill_right_seamCollar (x t) :
    (fill j h φ r).R.seamCollar x t = West.attachment.i (j.R.seamCollar x t) :=
  fill_R j h φ r _

abbrev cornerGluing :=
  Reattachment.handleAttachment (Q := pullbackCorner j h) (pullbackAttachment j h)
    (pullbackData j h) (gluingData j h)

omit [CompactSpace N.overBoundary.X] in
lemma fill_L (x) :
    (fill j h φ r).L.i ((cornerGluing j h).i x) = West.attachment.i (j.L.i x) :=
  (cut_C
    (Q := pullbackCorner j h) (pullbackAttachment j h) j.cut.right.corner (pullbackData j h)
    (gluingData j h) (surgeryOrigin j h) j.cut.right.gluing j.cut.right.smooth
    (alignedData j h φ) (originalIdentification j h) (oppositeCorner_compatible j) r x).trans
    (congrArg West.attachment.i (originalIdentification_map j h _))

omit [CompactSpace N.overBoundary.X] in
lemma fill_slab (x) :
    (fill j h φ r).L.i ((cornerGluing j h).j x) = West.attachment.j x :=
  cut_handle
    (Q := pullbackCorner j h) (pullbackAttachment j h) j.cut.right.corner (pullbackData j h)
    (gluingData j h) (surgeryOrigin j h) j.cut.right.gluing j.cut.right.smooth
    (alignedData j h φ) (originalIdentification j h) (oppositeCorner_compatible j) r x

open Manifold.Gluing.Corner.SuccessiveGluing

omit [CompactSpace N.overBoundary.X] in
lemma left_seamCollar_eq (x t) :
    (fill j h φ r).L.site.corner.red.map (x, t) =
      (cornerGluing j h).i (j.cut.left.corner.red.map (x, t)) := by
  exact (secondCorner_red (swapCorner (pullbackAttachment j h))
    (swappedCut (pullbackData j h) (gluingData j h))
    (swappedCut_smooth (pullbackData j h) (gluingData j h))
    Rounding.standard (cornerGluing j h) x t).trans
      (congrArg (cornerGluing j h).i
        (split_red j.cut.left.gluing j.cut.left.smooth (inducedBoundaryData j h).decomposition
          (inducedBoundaryData j h).compatibleAtlas (inducedBoundaryData j h).inside Rounding.standard x t))

omit [CompactSpace N.overBoundary.X] in
lemma fill_left_seamCollar (x t) :
    (fill j h φ r).L.seamCollar x t = West.attachment.i (j.L.seamCollar x t) :=
  (congrArg (fill j h φ r).L.i (left_seamCollar_eq j h φ r x t)).trans
    (fill_L j h φ r _)

open Manifold.Gluing.CylinderContraction

abbrev shrinkCuff (r : OpenUnit) :=
  (isotopy ProductComparison.cutDecomposition ProductComparison.compatibleAtlas).homeomorph r
    ProductComparison.productBody

omit [CompactSpace N.overBoundary.X] in
lemma left_unfilled (x) :
    (fill j h φ r).L.site.roundedEquiv.homeomorph.symm (IdentifyC.ProductFilling.attachment.j x) =
      (cornerGluing j h).i (φ.homeomorph (shrinkCuff r x)) :=
  ProductComparison.homeomorph_right (Reattachment.cylinderDecomposition (Q := pullbackCorner j h)
      (pullbackData j h) (gluingData j h))
    (Corner.PartialGluing.remainingCut_smooth ..)
    (Reattachment.roundedBody (Q := pullbackCorner j h) (pullbackAttachment j h) (pullbackData j h)
        (gluingData j h))
    (alignedData j h φ) (cornerGluing j h).swap r x

omit [CompactSpace N.overBoundary.X] in
lemma left_solid (x) :
    (fill j h φ r).L.site.roundedEquiv.homeomorph.symm (IdentifyC.ProductFilling.attachment.i x) =
      (cornerGluing j h).j (ProductComparison.reflectHandle x) :=
  ProductComparison.homeomorph_left (Reattachment.cylinderDecomposition (Q := pullbackCorner j h)
      (pullbackData j h) (gluingData j h))
    (Corner.PartialGluing.remainingCut_smooth ..)
    (Reattachment.roundedBody (Q := pullbackCorner j h) (pullbackAttachment j h) (pullbackData j h)
        (gluingData j h))
    (alignedData j h φ) (cornerGluing j h).swap r x

omit [CompactSpace N.overBoundary.X] in
lemma fill_unfilled (x) :
    (fill j h φ r).L.inclusion (IdentifyC.ProductFilling.attachment.j x) =
      West.attachment.i (j.L.i (φ.homeomorph (shrinkCuff r x))) :=
  (congrArg (fill j h φ r).L.i (left_unfilled j h φ r x)).trans
    (fill_L j h φ r _)

omit [CompactSpace N.overBoundary.X] in
lemma fill_solid (x) :
    (fill j h φ r).L.inclusion (IdentifyC.ProductFilling.attachment.i x) =
      West.attachment.j (ProductComparison.reflectHandle x) :=
  (congrArg (fill j h φ r).L.i (left_solid j h φ r x)).trans
    (fill_slab j h φ r _)

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

/-! ## Matching q band and ends is sufficient -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

abbrev originalPrism := WestCut.region ProductComparison.productBody

open Lattice.WestDecomposition.ProductComparison Manifold.Gluing.CylinderContraction
  Manifold.Gluing.CollarShift

def cuffChange (r : OpenUnit) :
    CollaredEquiv originalPrism.overBoundary originalPrism.overBoundary where
  homeomorph := shrinkCuff r
  boundaryMap := ambientDiffeo ProductComparison.cutDecomposition compatibleAtlas 0
  preservesGerm := isotopy_preservesGerm ProductComparison.cutDecomposition compatibleAtlas ProductComparison.productBody r

lemma cuffChange_arc (r x v) :
    (cuffChange r).boundaryMap (ProductComparison.cutDecomposition.i (x, v)) =
      ProductComparison.cutDecomposition.tube (inl x, rescale (ClosedBand.neg v)) :=
  ambientDiffeo_zero ProductComparison.cutDecomposition compatibleAtlas x v

lemma cuffChange_left (r) :
    ∀ᶠ t in 𝓝 (0 : Band), ∀ x,
      (cuffChange r).boundaryMap (ProductComparison.cutDecomposition.tube (inl x, t)) =
        ProductComparison.cutDecomposition.tube (inl x, rightShift t) := by
  filter_upwards [reparam_west] with t h x
  rw [← tube_west]
  exact (extend_on_tube ProductComparison.cutDecomposition 0 x _).trans (by rw [h, tube_west])

lemma cuffChange_right (r) :
    ∀ᶠ t in 𝓝 (0 : Band), ∀ x,
      (cuffChange r).boundaryMap (ProductComparison.cutDecomposition.tube (inr x, t)) =
        ProductComparison.cutDecomposition.tube (inl x, leftShift (Band.reflect t)) := by
  filter_upwards [reparam_east] with t h x
  rw [← tube_east]
  exact (extend_on_tube ProductComparison.cutDecomposition 0 x _).trans (by rw [h, tube_west])

variable {A : Region 3} {N : Region 2} [CompactSpace N.boundary.X]
  (j : Manifold.Collars.CornerSplitting lattice A oppositePrism N)
    (g : CollaredEquiv originalPrism.overBoundary A.overBoundary)

def boundaryInLattice (x) :=
  j.L.inclusion (g.homeomorph (originalPrism.manifold.collar.boundary x))

structure MatchesCuff : Prop extends SeparatesFilling j where
  cuff : ∀ x v, boundaryInLattice j g (ProductComparison.cutDecomposition.i (x, v)) =
    lattice.manifold.collar.boundary (boundaryCut.i (fillingShear.act x, ClosedBand.neg v))
  start_germ : ∀ᶠ t in 𝓝 (0 : Band), ∀ x, boundaryInLattice j g (ProductComparison.cutDecomposition.tube (inl x, t)) =
    lattice.manifold.collar.boundary (boundaryCut.tube (inr (fillingShear.act x), t))
  end_germ : ∀ᶠ t in 𝓝 (0 : Band), ∀ x, boundaryInLattice j g (ProductComparison.cutDecomposition.tube (inr x, t)) =
    lattice.manifold.collar.boundary (boundaryCut.tube (inl (fillingShear.act x), t))

def restoreChart (r : OpenUnit) :=
  ((cuffChange r).symm.trans g).trans (leftIdentification j).symm

lemma filledBoundary_eq (r x) :
    j.L.inclusion (A.manifold.collar.boundary (j.cut.left.roundedEquiv.boundaryMap
      ((restoreChart j g r).boundaryMap ((cuffChange r).boundaryMap x)))) =
        boundaryInLattice j g x := by
  let f := j.cut.left.roundedEquiv.boundaryMap
  let e := (cuffChange r).boundaryMap
  change j.L.inclusion (A.manifold.collar.boundary (f (f.symm (g.boundaryMap (e.symm (e x)))))) =
    j.L.inclusion (g.homeomorph (originalPrism.manifold.collar.boundary x))
  rw [f.apply_symm_apply, e.symm_apply_apply, g.map_boundary]

namespace MatchesCuff
variable {j g} (m : MatchesCuff j g) (r : OpenUnit)

def footChart (r : OpenUnit) : FootChart j m.toSeparatesFilling where
  boundaryEquiv := (restoreChart j g r).boundaryMap
  homeomorph := (restoreChart j g r).homeomorph
  germ := (restoreChart j g r).preservesGerm
  cylinder_eq x v := by
    rw [← cuffChange_arc r x v]
    exact orbit j m.toSeparatesFilling _ _
      ((filledBoundary_eq j g r _).trans (m.cuff x v))
  right_germ := by
    filter_upwards [cuffChange_left r, m.start_germ] with t e f x
    rw [← e x]
    exact boundary_compatibility j m.toSeparatesFilling _ _
      ((filledBoundary_eq j g r _).trans (f x))
  left_germ := by
    filter_upwards [cuffChange_right r, m.end_germ] with t e f x
    rw [← e x]
    exact boundary_compatibility j m.toSeparatesFilling _ _
      ((filledBoundary_eq j g r _).trans (f x))

lemma cancel (x) :
    j.L.i ((m.footChart r).homeomorph (shrinkCuff r x)) = j.L.inclusion (g.homeomorph x) :=
  congrArg (j.L.inclusion ∘ g.homeomorph) ((cuffChange r).homeomorph.symm_apply_apply x)

end MatchesCuff

structure AgreesOnPieces (k : Manifold.Collars.CornerSplitting Filling.west filledPrism
      oppositePrism N) :
    Prop where
  unfilled (x) :
    k.L.inclusion (IdentifyC.ProductFilling.attachment.j x) =
      West.attachment.i (j.L.inclusion (g.homeomorph x))
  solid (x) :
    k.L.inclusion (IdentifyC.ProductFilling.attachment.i x) =
      West.attachment.j (ProductComparison.reflectHandle x)
  still (x) : k.R.inclusion x = West.attachment.i (j.R.inclusion x)
  left_seam (x t) : k.L.seamCollar x t = West.attachment.i (j.L.seamCollar x t)
  right_seam (x t) : k.R.seamCollar x t = West.attachment.i (j.R.seamCollar x t)

theorem MatchesCuff.exists_compatibleFilling {j g} (m : MatchesCuff (A := A) (N := N) j g) :
    ∃ k, AgreesOnPieces j g k := by
  let : CompactSpace N.overBoundary.X := N_compact j
  let r : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
  exact ⟨fill j m.toSeparatesFilling (m.footChart r) r,
    fun x => (fill_unfilled ..).trans (congrArg West.attachment.i (m.cancel r x)),
    (fun _ => fill_solid ..), (fun _ => fill_R_sew ..),
    (fun _ _ => fill_left_seamCollar ..), (fun _ _ => fill_right_seamCollar ..)⟩

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere
