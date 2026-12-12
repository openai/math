import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.CollarSlots.SimultaneousCuts
import OAI.Geometry.ExoticSphere.Decomposition.SeparatorCoordinates
import OAI.Geometry.Skein.OrientedPages

/-!
The sewing diagrams for the full separator and for a vertex complement use the same embeddings on
the retained slots and vertices.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Decomposition.Seams
open CollarSlots CollarSlots.Leg Manifold.TangentOrientation

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

namespace Sewing

def restriction : Bool → Restriction
  | true => .full
  | false => .omitVertex 3

abbrev span (b) := (restriction b).restrictedCut.split.span

lemma retains_iff (b i) : (restriction b).retains i ↔ i ∈ live b := by
  cases b <;> exact Iff.rfl

def ambientEmbedding :
    (b : Bool) → Manifold.Collars.OrientedEmbedding (chamberSpace westComplement (.ambient b)).neg
      (restriction b).ambient.neg
  | true => .refl _
  | false => .refl _

abbrev restrictedDecomposition := Seams.restrictedDecomposition westComplement

variable {b : Bool}

lemma ambientEmbedding_eq (b x) :
    (restriction b).inclusion.f ((ambientEmbedding b).f x) =
      (Sewing.restrictedDecomposition.embed (.ambient b)).f x := by
  cases b <;> rfl

abbrev incidentPort (a : SlotAction.Incidence b) : Port := ⟨a.i, a.s, a.touch⟩

lemma visible (a : SlotAction.Incidence b) : (restriction b).retains (incidentPort a).1 :=
  (retains_iff b _).mpr a.i.prop

abbrev jointBoundary (b) := (restriction b).restrictedCut.R.frame

lemma frame (b) :
    (jointBoundary b).orientation = (restriction b).vertexRegion.orientedBoundary.orientation :=
  ((restriction b).restrictedCut.split.leftPage).west_boundaryOrientation.symm

def boundaryMap (a : SlotAction.Incidence b) :
    Manifold.Collars.OrientedEmbedding AnnularWords.models.torus.neg (jointBoundary b) where
  f := (restriction b).boundaryChart (incidentPort a) (visible a)
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation AnnularWords.models.torus.orientation.neg _ _
    rw [AnnularWords.Models.torus_dir', AtlasOrientation.neg_neg, frame]
    exact (positive_boundaryCharts a.i (incidentPort a).2).comp ((restriction b).boundaryEmbedding
        (visible a)).preservesOrientation
  inj := ((restriction b).boundaryEmbedding (visible a)).inj.comp
      ((boundaryCharts a.i).chart_openEmbedding (incidentPort a).2).injective

lemma boundary_bijective :
    Bijective (fun x : Σ _ : SlotAction.Incidence b, Angles => (boundaryMap x.1).f x.2) := by
  constructor
  · rintro ⟨a, z⟩ ⟨c, y⟩ e
    have h : jointCharts.chart (incidentPort a) z = jointCharts.chart (incidentPort c) y := by
      rw [← (restriction b).includeBoundary_boundaryChart (incidentPort a) (visible a),
        ← (restriction b).includeBoundary_boundaryChart (incidentPort c) (visible c)]
      exact congrArg _ e
    obtain ⟨k, rfl⟩ := jointCharts.chart_eq_iff.mp h
    obtain rfl : a = c := Incidence.ext
      (Subtype.ext (congrArg Sigma.fst k))
      (congrArg (fun p : Port => p.2.val) k)
    rfl
  · intro y
    obtain ⟨⟨⟨i, hi⟩, x⟩, rfl⟩ := (restriction b).boundaryEmbedding_union.2 y
    obtain ⟨⟨s, hs⟩, z, rfl⟩ := (boundaryCharts i).chart_cover x
    exact ⟨⟨⟨⟨i, (retains_iff _ _).mp hi⟩, s, hs⟩, z⟩, rfl⟩

def vertexMap (i : live b) :
    Manifold.Collars.OrientedEmbedding (CollarSlots.vertex decomposition i).inside.neg
      (restriction b).vertexRegion.inside where
  f := ((restriction b).vertexEmbedding ((retains_iff _ _).mpr i.prop)).f
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Seams.vertex i).cell.orientation.neg.neg _ _
    rw [AtlasOrientation.neg_neg]
    exact ((restriction b).vertexEmbedding ((retains_iff _ _).mpr i.prop)).preservesOrientation
  inj := ((restriction b).vertexEmbedding ((retains_iff _ _).mpr i.prop)).inj

lemma vertices_bijective (b) :
    Bijective (fun x : Σ i : live b, (CollarSlots.vertex decomposition i).inside.X => (vertexMap
          x.1).f x.2) := by
  cases b
  · exact (restriction false).vertexEmbedding_union
  · exact (restriction true).vertexEmbedding_union

def slotMap (b) (s : Slot) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside.neg
      (restriction b).slotRegion.inside where
  f := ((restriction b).slotEmbedding s).f
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation torusCylinder.inside.orientation.neg _ _
    rw [SeparatorCoordinates.pipe_dir, AtlasOrientation.neg_neg]
    exact ((restriction b).slotEmbedding s).preservesOrientation
  inj := ((restriction b).slotEmbedding s).inj

def restrictedDiagram (b) : CutPresentation Sewing.restrictedDecomposition b (span b) where
  unionMap := ambientEmbedding b
  arm := boundaryMap
  vertex := vertexMap
  slot := slotMap b
  surjective := by cases b <;> exact surjective_id
  arms_bijective := boundary_bijective
  vertices_bijective := vertices_bijective b
  slots_bijective := (restriction b).slotEmbedding_union
  left i x := by
    apply (restriction b).inclusion.inj
    rw [ambientEmbedding_eq]
    exact (Sewing.restrictedDecomposition.name_inj (Sewing.restrictedDecomposition.pointLabel_vertex
          b i i.prop x)).trans
      ((restriction b).vertexEmbedding_inclusion ((retains_iff _ _).mpr i.prop) x).symm
  right s := by
    rintro ⟨z, w⟩
    apply (restriction b).inclusion.inj
    rw [ambientEmbedding_eq]
    exact (Sewing.restrictedDecomposition.name_inj
        ((Sewing.restrictedDecomposition.pointLabel_slot b s z w).trans
          (SeparatorCoordinates.coordinates_slot s z w).symm)).trans
      ((restriction b).slotEmbedding_inclusion s _).symm
  seam a z t ht x := by
    have er : (restriction b).inclusion.f ((span b).split.tube ((boundaryMap a).f z, t)) =
        split.tube (jointCharts.chart (incidentPort a) z, t) :=
      ((restriction b).restrictedCut.run _ _).trans (congrArg (fun y => split.tube (y, t))
        ((restriction b).includeBoundary_boundaryChart (incidentPort a) (visible a) z))
    rw [← (restriction b).inclusion.inj.eq_iff, ambientEmbedding_eq, er,
        ← SeparatorCoordinates.coordinates_inj.eq_iff,
      SeparatorCoordinates.coordinates_run (incidentPort a).2 z t ht]
    rfl

end Sewing
end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere

/-! ## Actual deck geometry -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Decomposition.Seams
open CollarSlots Manifold.TangentOrientation

open Set Function
open Manifold.Gluing Manifold.Cutting
open Incidence
open Decomposition SlotAction

namespace Sewing

def slotEmbedding : Charge.ExteriorAction.SlotEmbedding AnnularWords.models decomposition where
  site s := ⟨_, (slotMap true s).preservesOrientation.negR, (slotMap true s).inj⟩
  chart s z w := by
    change heightSplitting.slotPiece.toCollaredPiece.interiorInclusion
      ((Restriction.full.slotEmbedding s).f _) = _
    rw [Restriction.slotEmbedding_full]
    exact (slot s).formula _

lemma slotEmbedding_placement (v : Charge.ExteriorAction.SlotEmbedding AnnularWords.models
      decomposition) (s : Slot) :
    (v.site s).f = (slotMap true s).f := by
  funext ⟨z, w⟩
  exact heightSplitting.slotPiece.toCollaredPiece.cell.manifold.inner.open_emb.injective
    ((v.chart s z w).trans (slotEmbedding.chart s z w).symm)

def fullEmbedding :
    Manifold.Collars.OrientedEmbedding (chamberSpace westComplement (.ambient true)).neg
      heightSplitting.eastPiece.toCollaredPiece.orientedBoundary where
  f := id
  inj := injective_id
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation heightSplitting.west.outward.neg
      heightSplitting.east.outward id
    rw [heightSplitting.opposite]
    exact Manifold.Orientation.PreservesOrientation.identity _

variable (r : Skein.EnhancedSewing.BoundaryCuts heightSplitting.polygon)

private def reorient {Y : Manifold.Collars.OrientedManifold 2}
    (Q : Skein.SeamAction.BoundaryPiece Y)
    {H : Manifold.Collars.OrientedManifold 2} (p : Manifold.Collars.OrientedEmbedding H
        Q.cell.frame) : Manifold.Collars.OrientedEmbedding H Y :=
  ⟨p.f, by
    have h : Y.orientation = Q.cell.frame.orientation :=
      (AtlasOrientation.neg_neg Y.orientation).symm.trans (congrArg AtlasOrientation.neg Q.boundaryOrientation.symm)
    rw [h]
    exact p.preservesOrientation, p.inj⟩

private lemma left :
    r.outside.left.f = split.left.f := by
  rw [r.outside.viaLeft, r.read_out.1]
  rfl

private lemma right :
    r.outside.right.f = split.right.f := by
  rw [r.outside.viaRight, r.read_out.2]
  rfl

private lemma run :
    r.outside.tube = split.tube := by
  funext ⟨z, t⟩
  rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [CollarGluing.tube_pos, CollarGluing.tube_pos, r.read_out.2]
    rfl
  · rw [CollarGluing.tube_neg, CollarGluing.tube_neg, r.read_out.1]
    rfl

private def transfer {Y : Manifold.Collars.OrientedManifold 2}
    {P Q : Skein.SeamAction.BoundaryPiece Y}
    (S : Skein.SeamAction.Cutting P Q) (H : Manifold.Collars.OrientedManifold 3)
    (s : Manifold.Collars.OrientedCut H P.neg Q.cell)
    (p : Manifold.Collars.OrientedEmbedding H S.whole) (hp : Surjective p.f)
    (hl : S.split.left.f = p.f ∘ s.left.f)
    (hr : S.split.right.f = p.f ∘ s.right.f)
    (hw : S.split.tube = p.f ∘ s.tube)
    {r₀ : HeightSplitting} {p₀ : SeamDecomposition r₀} {O : WestComplement p₀} {W : SlotAtlas O} {b}
    (D : CutPresentation W b s.span) :
    CutPresentation W b S where
  unionMap := D.unionMap.comp p
  arm a := reorient Q (D.arm a)
  vertex := D.vertex
  slot := D.slot
  surjective := hp.comp D.surjective
  arms_bijective := D.arms_bijective
  vertices_bijective := D.vertices_bijective
  slots_bijective := D.slots_bijective
  left i x := by rw [hl]; exact congrArg _ (D.left i x)
  right i x := by rw [hr]; exact congrArg _ (D.right i x)
  seam a z t h x := by
    rw [hw]
    exact p.inj.eq_iff.trans (D.seam a z t h x)

/-- Fit on the given exterior pair. -/
def fullDiagram : CutPresentation Sewing.restrictedDecomposition true r.pair :=
  transfer r.pair heightSplitting.Y.neg split fullEmbedding surjective_id (Sewing.left r)
    (Sewing.right r) (run r)
    (restrictedDiagram true)

lemma fullDiagram_placement (v : Charge.ExteriorAction.SlotEmbedding AnnularWords.models
      decomposition) (s : Slot) :
    ((fullDiagram r).slot s).f = (v.site s).f :=
  (slotEmbedding_placement v s).symm

end Sewing
end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
