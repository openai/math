import OAI.Geometry.ExoticSphere.Decomposition.Seams
import OAI.Geometry.Manifold.Collars.EmbeddingOrientation
import OAI.Geometry.Manifold.SurfaceOrientation

/-!
The orientation on the separator determines the orientations of its vertices and cylinders.
Positivity propagates across the connected incidence graph.
-/

/-! ## Propagation of signs from vertical 1 -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

lemma ExoticSphere.Decomposition.Seams.vertexFace_positive :
    Manifold.Orientation.PreservesOrientation heightSplitting.seamBody.orientation
      heightSplitting.boundaryOrientation.neg (heightSplitting.seamInclusion ∘
        heightSplitting.seamBody.manifold.inner.f) :=
  HeightCuts.vertexEmbedding_positive HeightCuts.sphereOrientation

lemma ExoticSphere.Decomposition.Seams.slotFace_positive :
    Manifold.Orientation.PreservesOrientation heightSplitting.slotBody.orientation
      heightSplitting.boundaryOrientation.neg (heightSplitting.slotInclusion ∘
        heightSplitting.slotBody.manifold.inner.f) :=
  HeightCuts.slotEmbedding_positive HeightCuts.sphereOrientation

lemma ExoticSphere.Decomposition.Seams.slotFace_out :
    heightSplitting.slotBody.outward = heightSplitting.seamBody.outward.neg := by
  unfold Manifold.Collars.CompactBody.outward
  rw [Seams.slotFace_positive.eq_pullOrientation, Seams.vertexFace_positive.eq_pullOrientation]
  exact Orientation.opposite HeightCuts.separatorCut heightSplitting.boundaryOrientation.neg

section product
variable {n : ℕ} (P : DiskFamily RiemannSphere.smoothStructure (Fin n))

abbrev ExoticSphere.Decomposition.Seams.circleBundle : RegionOver (CircleProduct.boundary n) :=
  Manifold.Orientation.Products.productBody smoothCircle
    (Manifold.Orientation.Surface.puncturedSphereBody P)

def ExoticSphere.Decomposition.Seams.bundleOrientation :
    Orientation.Field (CircleProduct.body P).inner.domain :=
  Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
    (Manifold.Orientation.Surface.puncturedSphereOrientation P)

lemma ExoticSphere.Decomposition.Seams.circleBundle_out :
    Orientation.boundary (Seams.circleBundle P) (Seams.bundleOrientation P) =
      Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
        (Orientation.boundary (Manifold.Orientation.Surface.puncturedSphereBody P)
          (Manifold.Orientation.Surface.puncturedSphereOrientation P)).neg := by
  rw [Manifold.Orientation.leftFirst_neg_right]
  exact Manifold.Orientation.Products.boundaryOrientation_leftFirst
    Manifold.Orientation.circleOrientation (Manifold.Orientation.Surface.puncturedSphereBody P)
    (Manifold.Orientation.Surface.puncturedSphereOrientation P)

lemma ExoticSphere.Decomposition.Seams.circleBundle_leg (hP : Pants.HolomorphicCharts P)
    (j : Fin n) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Orientation.boundary (Seams.circleBundle P) (Seams.bundleOrientation P))
      ((CircleProduct.parametrization n).chart j) := by
  rw [Seams.circleBundle_out]
  exact (Manifold.Orientation.PreservesOrientation.identity
      Manifold.Orientation.circleOrientation).leftProd
    (Manifold.Orientation.Surface.negative_punch_leg P hP j).negR

lemma ExoticSphere.Decomposition.Seams.circleBundle_conn :
    PathConnectedSpace (CircleProduct.body P).inner.domain.X := by
  have : CompactSpace (DiskFamily.boundaryCircles (Fin n)).X :=
    inferInstanceAs (CompactSpace (Fin n × Circle))
  have := ConnectedInterior.pathConnected P.collaredSurface
  exact inferInstanceAs (PathConnectedSpace (Circle × P.collaredSurface.inner.domain.X))

end product

lemma ExoticSphere.Decomposition.Seams.positive_twistedCharts (i : Seam) (j : Fin 3) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Orientation.boundary (Seams.circleBundle (Seams.pants i)) (Seams.bundleOrientation
          (Seams.pants i)))
      ((Seams.twistedCharts i).chart j) :=
  (Manifold.Orientation.positive_turn (P := TorusMatrix.shear (Seams.twistNumbers i j))
      (by simp [TorusMatrix.det, TorusMatrix.shear])).comp
    (Seams.circleBundle_leg (Seams.pants i) (Seams.smooth_pants i) j)

abbrev ExoticSphere.Decomposition.Seams.vertex (i : Seam) := Seams.decomposition.cut.part i

lemma ExoticSphere.Decomposition.Seams.vertex_boundary_positive (i) :
    Manifold.Orientation.PreservesOrientation (Seams.vertex i).outward
      heightSplitting.seamBody.outward (Seams.vertexPieces.item i).edge :=
  Seams.decomposition.cut.positive_edge i

lemma ExoticSphere.Decomposition.Seams.vertex_inside (i) :
    Manifold.Orientation.PreservesOrientation (Seams.vertex i).cell.orientation
      heightSplitting.seamBody.orientation (Seams.vertexPieces.item i).inside :=
  Manifold.Collars.BodyDecomposition.positive_inside (M := heightSplitting.seamPiece)
    Seams.vertexPieces i

def ExoticSphere.Decomposition.Seams.VertexPositive (i : Seam) : Prop :=
  Manifold.Orientation.PreservesOrientation (Seams.bundleOrientation (Seams.pants i))
    (Seams.vertex i).cell.orientation (Seams.unfilledPart i).inside

def ExoticSphere.Decomposition.Seams.VertexOnePositive := Seams.VertexPositive 1

lemma ExoticSphere.Decomposition.Seams.vertexPositive_boundaryCharts (i) (d : IncidentSlots i) :
    Seams.VertexPositive i ↔ Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.torusOrientation (Seams.vertex i).outward
      ((Seams.boundaryCharts i).chart d) := by
  have := Seams.circleBundle_conn (Seams.pants i)
  exact Manifold.Orientation.Boundary.positive_iff_on_boundary (Seams.circleBundle (Seams.pants i))
    (Seams.vertex i).cell.toRegionOver
    (inferInstanceAs (PreconnectedSpace (CircleProduct.body (Seams.pants i)).inner.domain.X))
    (show Nonempty (Circle × Circle) from ⟨1⟩)
    (Seams.positive_twistedCharts i (Seams.boundaryIndex i d)) ((Seams.boundaryCharts i).chart_local _) (Seams.unfilledPart i).reg (Seams.boundaryCharts_collar_rise i d)

lemma ExoticSphere.Decomposition.Seams.vertexPositive_jointCharts
    (p : ExoticSphere.Decomposition.Port) :
    Seams.VertexPositive p.1 ↔ Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.torusOrientation heightSplitting.seamBody.outward
      (Seams.jointCharts.chart p) := by
  rw [Seams.vertexPositive_boundaryCharts p.1 p.2, Manifold.Orientation.Boundary.positive_comp_iff
      ((Seams.boundaryCharts p.1).chart_local _) (Seams.vertex_boundary_positive _)]
  rw [show (Seams.vertexPieces.item p.1).edge ∘ (Seams.boundaryCharts p.1).chart p.2 =
      Seams.jointCharts.chart p from funext (Seams.boundaryChart_compatibility _ _)]

lemma ExoticSphere.Decomposition.Seams.angles_nonempty : Nonempty smoothTorus.X :=
  ⟨(1 : Circle × Circle)⟩

lemma ExoticSphere.Decomposition.Seams.pipe_conn :
    PreconnectedSpace (Cylinder.manifold smoothTorus).inner.domain.X :=
  inferInstanceAs (PreconnectedSpace ((Circle × Circle) × Band))

lemma ExoticSphere.Decomposition.Seams.angles_secondCountable :
    SecondCountableTopology smoothTorus.X :=
  inferInstanceAs (SecondCountableTopology (Circle × Circle))

attribute [local instance] Seams.angles_secondCountable

def ExoticSphere.Decomposition.Seams.SlotPositive (s : ExoticSphere.Incidence.Slot) : Prop :=
  Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
      Manifold.Orientation.torusOrientation) heightSplitting.slotBody.orientation
    (Seams.slot s).inside

lemma ExoticSphere.Decomposition.Seams.slotPositive_low (s) :
    Seams.SlotPositive s ↔ Seams.VertexPositive (low s).1 := by
  rw [Seams.vertexPositive_jointCharts (low s)]
  have h :=
    Manifold.Orientation.Boundary.bodyMap_positive_iff_on_boundary
      (Manifold.Orientation.Products.cylinderBody smoothTorus) heightSplitting.slotBody.toRegionOver
      heightSplitting.slotBody.orientation (Seams.slot s)
    Seams.pipe_conn Seams.angles_nonempty (Manifold.Orientation.Products.negative_pipe_left Manifold.Orientation.torusOrientation)
  rw [show (Seams.slot s).edge ∘ Sum.inl = Seams.jointCharts.chart (low s)
      from funext (Seams.slot_foot s)] at h
  change Seams.SlotPositive s ↔ Manifold.Orientation.PreservesOrientation
    Manifold.Orientation.torusOrientation.neg heightSplitting.slotBody.outward _ at h
  rw [Seams.slotFace_out, Manifold.Orientation.Boundary.positive_neg_iff] at h
  exact h

lemma ExoticSphere.Decomposition.Seams.negative_flip (s : ExoticSphere.Incidence.Slot) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      Manifold.Orientation.torusOrientation.neg (flipSlot s).act :=
  Manifold.Orientation.negative_turn (by unfold flipSlot; split <;> decide)

lemma ExoticSphere.Decomposition.Seams.slotPositive_high (s) :
    Seams.SlotPositive s ↔ Seams.VertexPositive (high s).1 := by
  rw [Seams.vertexPositive_jointCharts (high s)]
  have h :=
    Manifold.Orientation.Boundary.bodyMap_positive_iff_on_boundary
      (Manifold.Orientation.Products.cylinderBody smoothTorus) heightSplitting.slotBody.toRegionOver
      heightSplitting.slotBody.orientation (Seams.slot s)
    Seams.pipe_conn Seams.angles_nonempty
    ((Seams.negative_flip s).negL.comp (Manifold.Orientation.Products.positive_pipe_right Manifold.Orientation.torusOrientation))
  have e : (Seams.slot s).edge ∘ Sum.inr ∘ (flipSlot s).act = Seams.jointCharts.chart (high s) := by
    funext x
    rw [comp_apply, comp_apply, Seams.slot_head, ← TorusMatrix.mul_act, Seams.flip_sq,
        TorusMatrix.one_act]
  rw [e] at h
  change Seams.SlotPositive s ↔ Manifold.Orientation.PreservesOrientation
    Manifold.Orientation.torusOrientation.neg heightSplitting.slotBody.outward _ at h
  rw [Seams.slotFace_out, Manifold.Orientation.Boundary.positive_neg_iff] at h
  exact h

lemma ExoticSphere.Decomposition.Seams.positive_iff_across_slot (s : ExoticSphere.Incidence.Slot) :
    Seams.VertexPositive (lo s) ↔ Seams.VertexPositive (hi s) :=
  (Seams.slotPositive_low s).symm.trans (Seams.slotPositive_high s)

lemma ExoticSphere.Decomposition.Seams.VertexOnePositive.vertexPositive
    (h : Seams.VertexOnePositive) (i : Seam) :
    Seams.VertexPositive i := by
  have h3 : Seams.VertexPositive 3 := (Seams.positive_iff_across_slot 4).mp h
  have h0 : Seams.VertexPositive 0 := (Seams.positive_iff_across_slot 0).mpr h3
  fin_cases i
  · exact h0
  · exact h
  · exact (Seams.positive_iff_across_slot 5).mpr h3
  · exact h3
  · exact (Seams.positive_iff_across_slot 6).mp h
  · exact (Seams.positive_iff_across_slot 3).mp h0
  · exact (Seams.positive_iff_across_slot 1).mp h0
  · exact (Seams.positive_iff_across_slot 7).mp h

lemma ExoticSphere.Decomposition.Seams.VertexOnePositive.slot (h : Seams.VertexOnePositive)
    (s : ExoticSphere.Incidence.Slot) :
    Seams.SlotPositive s :=
  (Seams.slotPositive_low s).mpr (h.vertexPositive _)

open ExoticSphere.Lattice.SolidTorus

abbrev ExoticSphere.Decomposition.Seams.solidTorus : RegionOver smoothTorus :=
  Manifold.Orientation.Products.productBody smoothCircle
    (Manifold.Orientation.Surface.discBody CollarWidth.thickness)

def ExoticSphere.Decomposition.Seams.solidTorusOrientation : Orientation.Field solid.inner.domain :=
  Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
    (Manifold.Orientation.Surface.discOrientation CollarWidth.thickness)

lemma ExoticSphere.Decomposition.Seams.solidTorus_boundaryOrientation :
    Orientation.boundary Seams.solidTorus Seams.solidTorusOrientation =
      Manifold.Orientation.torusOrientation.neg := by
  have h :=
    Manifold.Orientation.Products.boundaryOrientation_leftFirst
      Manifold.Orientation.circleOrientation (Manifold.Orientation.Surface.discBody
        CollarWidth.thickness) (Manifold.Orientation.Surface.discOrientation CollarWidth.thickness)
  rw [Manifold.Orientation.Surface.disc_boundaryOrientation] at h
  exact h

lemma ExoticSphere.Decomposition.Seams.solid_conn : PreconnectedSpace solid.inner.domain.X := by
  have : PathConnectedSpace closedUnitDisk :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  have := ConnectedInterior.pathConnected CollarWidth.thickness.collaredDisk
  exact inferInstanceAs (PreconnectedSpace (Circle ×
        CollarWidth.thickness.collaredDisk.inner.domain.X))

lemma ExoticSphere.Decomposition.Seams.positive_filledLeg (b) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Orientation.boundary (Seams.circleBundle (Seams.pants (Seams.cableVertex b)))
          (Seams.bundleOrientation (Seams.pants (Seams.cableVertex b))))
      (Seams.filledLeg_map b) :=
  (Manifold.Orientation.positive_turn (P := Seams.fillingMatrix) (by decide)).comp
    (Seams.circleBundle_leg _ (Seams.smooth_pants (Seams.cableVertex b)) (Seams.filledLeg b))

lemma ExoticSphere.Decomposition.Seams.VertexOnePositive.positive_fillingCollar
    (h : Seams.VertexOnePositive) (b) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.torusOrientation Manifold.Orientation.bandOrientation).neg
      (Seams.vertex (Seams.cableVertex b)).cell.orientation (Seams.fill b).bicollar := by
  have base :
      Manifold.Orientation.PreservesOrientation (Seams.bundleOrientation _) _
        (Seams.fill b).base.inside :=
    (Seams.raw_fill b) ▸ (show Manifold.Orientation.PreservesOrientation _ _ (Seams.unfilledPart (Seams.cableVertex b)).inside from h.vertexPositive _)
  have p :=
    (Manifold.Orientation.Boundary.positive_boundary_iff _ _ _ (Seams.filledLeg_local b)).mp
      (Seams.positive_filledLeg b)
  have q :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation).neg
      (Seams.vertex (Seams.cableVertex b)).cell.orientation ((Seams.fill b).bicollar ∘ positiveSide) := by

    rw [show (Seams.fill b).bicollar ∘ positiveSide =
        (Seams.fill b).base.inside ∘ (Seams.baseBody (Seams.cableVertex b)).innerCollar ∘ Prod.map (Seams.filledLeg_map b) id
        from funext fun _ => (Seams.fill b).bicollar_upper ..]
    exact p.comp base
  obtain ⟨x⟩ := Seams.angles_nonempty
  have z :=
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.torusOrientation).prod
          Manifold.Orientation.Products.positive_intervalIncl).neg.pointwise
    (x, Manifold.Orientation.Products.halfHeight)).of_comp_right (q.pointwise _)
  exact z.everywhere (Seams.fill b).local_bicollar Seams.pipe_conn

lemma ExoticSphere.Decomposition.Seams.VertexOnePositive.positive_cap (h : Seams.VertexOnePositive)
    (b) :
    Manifold.Orientation.PreservesOrientation Seams.solidTorusOrientation
      (Seams.vertex (Seams.cableVertex b)).cell.orientation (Seams.fill b).cap.inside := by
  have g :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.torusOrientation
          Manifold.Orientation.bandOrientation).neg
      negativeSide := by
    rw [← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.torusOrientation).prod
      (Manifold.Orientation.Products.positive_intervalIncl.comp
        Manifold.Orientation.Products.negative_band_reflect)
  have s := g.comp (h.positive_fillingCollar b)
  rw [show (Seams.fill b).bicollar ∘ negativeSide = (Seams.fill b).cap.inside ∘ solid.innerCollar
      from funext fun _ => (Seams.fill b).bicollar_under ..] at s
  have a := Manifold.Orientation.positive_innerCollar Seams.solidTorus Seams.solidTorusOrientation
  rw [Seams.solidTorus_boundaryOrientation, Manifold.Orientation.withOpenInterval_eq,
      Manifold.Orientation.rightFirst_neg_left, AtlasOrientation.neg_neg] at a
  obtain ⟨x⟩ := Seams.angles_nonempty
  exact ((a.pointwise (x, Manifold.Orientation.Products.halfHeight)).of_comp_right
      (s.pointwise _)).everywhere (Seams.fill b).cap.reg Seams.solid_conn

lemma ExoticSphere.Decomposition.Seams.vertex_conn (i) : PathConnectedSpace (Seams.vertex i).X := by
  fin_cases i
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 0).complement))
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 1).complement))
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 2).complement))
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 3).complement))
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 4).complement))
  · exact inferInstanceAs (PathConnectedSpace (Circle × (Seams.pants 5).complement))
  · exact inferInstanceAs (PathConnectedSpace CableFilling.Cable6)
  · exact inferInstanceAs (PathConnectedSpace CableFilling.Cable7)

lemma ExoticSphere.Decomposition.Seams.vertex_inside_conn (i) :
    PathConnectedSpace (Seams.vertex i).body.inner.domain.X :=
  letI := Seams.vertex_conn i
  ConnectedInterior.pathConnected (Seams.vertex i).body

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

lemma ExoticSphere.Decomposition.Seams.gluing_local {n : ℕ} {M : Type} [TopologicalSpace M]
    {A T : OpenManifold n} {C : BoundaryPairing A T (OpenManifold.empty n)}
    {P : CollaredManifold M A} {X : OpenManifold (n+1)} {f : M → X.X}
    (h : C.SmoothGluing P (CollaredManifold.ofBoundaryless X.atlas) f) :
    P.inner.domain.atlas.LocalDiffeo X.atlas (f ∘ P.inner.f) := by
  rw [show f ∘ P.inner.f = h.innerMap from
    funext fun x => (h.map_innerMap x).symm]
  exact h.innerMap_local

open ExoticSphere.Incidence ExoticSphere.Lattice
open ExoticSphere.Lattice.AttachingRegions

lemma ExoticSphere.Decomposition.Seams.positive_send :
    Manifold.Orientation.PreservesOrientation heightSplitting.seamBody.orientation
      heightSplitting.boundaryOrientation.neg (BoundaryGluing.projection West.attachment ∘
        body.inner.f) :=
  Manifold.Orientation.Boundary.positive_of_pushIn (M := heightSplitting.seamBody.X)
    (X := ExoticSphere.Decomposition.boundary) gluing body _ _ (Seams.gluing_local
      (X := ExoticSphere.Decomposition.boundary) (BoundaryGluing.quotient West.attachment))
    Seams.vertexFace_positive

abbrev ExoticSphere.Decomposition.Seams.ungappedVertex (i : Seam) :=
  BoundaryGluing.projection West.attachment ∘ (Seams.vertexPieces.item i).point

lemma ExoticSphere.Decomposition.Seams.positive_ungappedVertex (i) :
    Manifold.Orientation.PreservesOrientation (Seams.vertex i).cell.orientation
      heightSplitting.boundaryOrientation.neg
      (Seams.ungappedVertex i ∘ (Seams.vertexPiece i).body.inner.f) := by
  rw [show Seams.ungappedVertex i ∘ (Seams.vertexPiece i).body.inner.f =
      (BoundaryGluing.projection West.attachment ∘ body.inner.f) ∘ (Seams.vertexPieces.item i).inside from
        funext fun x => congrArg (BoundaryGluing.projection West.attachment) ((Seams.vertexPieces.item i).formula x).symm]
  exact (Seams.vertex_inside i).comp Seams.positive_send

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Lattice.Surgery
open WesternCollar

open EasternCut (secondCountable_of_isClosedEmbedding cut_glue_equiv)
local instance : SecondCountableTopology West.Space := heightSplitting.west.secondCountable
local instance : SecondCountableTopology West.Boundary := heightSplitting.west.toRegionOver.boundary_secondCountable
local instance : SecondCountableTopology Exterior := secondCountable_of_isClosedEmbedding West.attachment.pushout.closed_left
local instance : SecondCountableTopology Handle := secondCountable_of_isClosedEmbedding West.attachment.pushout.closed_right
local instance : SecondCountableTopology Surgery.CutSpace := secondCountable_of_isClosedEmbedding West.attachment.boundaryPushout.closed_left
local instance : SecondCountableTopology EndSpace := secondCountable_of_isClosedEmbedding West.attachment.boundaryPushout.closed_right
attribute [local instance] angles_secondCountable

abbrev surgeryPipe : RegionOver cutBoundary :=
  Manifold.Orientation.Products.cylinderBody smoothTorus

abbrev exteriorBody : RegionOver cutBoundary := { X := Surgery.CutSpace, manifold := cutBody }

abbrev fillingEnds : RegionOver cutBoundary := { X := EndSpace, manifold := markedEnds }

abbrev latticeBoundary : OpenManifold 3 := ⟨West.UnfilledBoundary, West.unfilledAtlas⟩

abbrev latticeRegion : Region 3 :=
  ⟨latticeBoundary, { X := Exterior, manifold := roundedBody West.atlasCompatible }⟩

def latticeCorner : RoundedCorner latticeRegion surgeryPipe exteriorBody where
  M := Exterior
  corner := cutCorner West.atlasCompatible
  boundary := latticeBoundary
  gluing := (cutDecomposition West.atlasCompatible).swap
  smooth := (cutAtlas West.atlasCompatible).flip
  rounding := Rounding.standard
  roundedEquiv :=
    ⟨Homeomorph.refl _, Diffeomorph.refl ..,
      (cut_glue_equiv _ (cutAtlas West.atlasCompatible).flip _ _).preservesGerm⟩

abbrev slabSlit := CollarGluing.canonical torusCylinder markedEnds

abbrev fillingRegion : Region 3 :=
  ⟨⟨_, torusCylinder.gluedAtlas markedEnds slabSlit.pushout⟩, { X := Handle, manifold := slabSlit.standardRounding handleCorner }⟩

def fillingCorner : RoundedCorner fillingRegion surgeryPipe fillingEnds where
  M := Handle
  corner := handleCorner
  boundary := fillingRegion.boundary
  gluing := slabSlit
  smooth := slabSlit.smooth_gluedAtlas
  rounding := Rounding.standard
  roundedEquiv := .refl _

def surgeryCut :
    ProperCut latticeRegion fillingRegion heightSplitting.westPiece.region surgeryPipe exteriorBody
      fillingEnds where
  left := latticeCorner
  right := fillingCorner
  M := West.Space
  Z := West.Boundary
  gluing := West.attachment
  gluedEquiv := .refl _

def orientedSurgery : Manifold.Collars.CornerCut heightSplitting.westPiece :=
  .ofCut surgeryCut rfl rfl

abbrev latticeOrientation : Orientation.Field latticeRegion.manifold.inner.domain :=
  orientedSurgery.L.cell.orientation

lemma positive_latticeIncl :
    Manifold.Orientation.PreservesOrientation latticeOrientation heightSplitting.west.orientation
      Orientation.intoWest := by
  obtain ⟨g, pos, e⟩ := orientedSurgery.extendsL
  have eq : Orientation.intoWest = g := funext fun x =>
    heightSplitting.west.manifold.inner.open_emb.injective (e x).symm
  rw [eq]
  exact pos

lemma latticeRegion_conn : PreconnectedSpace Orientation.BaseInterior := by
  have : CompactSpace latticeRegion.boundary.X := orientedSurgery.L.compact_edge
  have : PathConnectedSpace latticeRegion.X :=
    inferInstanceAs (PathConnectedSpace diskFamily.exterior)
  have : PathConnectedSpace Orientation.BaseInterior :=
    ConnectedInterior.pathConnected latticeRegion.manifold
  infer_instance

lemma latticeOrientation_eq : latticeOrientation = HeightCuts.latticeOrientation :=
  positive_latticeIncl.uniq (HeightCuts.anchor_positive.everywhere positive_latticeIncl.regular
      latticeRegion_conn)

lemma complexFrame_eq :
    (Manifold.Orientation.LeftFirst.frame Complex.basisOneI Complex.basisOneI).map
      Orientation.realCoordinates.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  ext i j
  rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective i
  · rw [Manifold.Orientation.LeftFirst.frame_left]
    fin_cases i <;> fin_cases j <;> simp <;> rfl
  rw [Manifold.Orientation.LeftFirst.frame_right]
  fin_cases i <;> fin_cases j <;> simp <;> rfl

lemma positive_complexFrame :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst
        Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation)
      (Manifold.Orientation.euclideanOrientation 4) Orientation.realCoordinates :=
  (Manifold.Orientation.positive_axis_prod Complex.basisOneI Complex.basisOneI).comp
    (Manifold.Orientation.positive_axis_linear Orientation.realCoordinates
        (congrArg Module.Basis.orientation complexFrame_eq))

lemma latticeRegion_positive :
    Manifold.Orientation.PreservesOrientation (b := smoothPlane.prod smoothPlane) latticeOrientation
      (Manifold.Orientation.leftFirst Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation) Orientation.complexCoordinates := by
  rw [latticeOrientation_eq]
  exact positive_complexFrame.of_comp_left Orientation.realCoordinates.injective
    (Manifold.Orientation.positive_pullOrientation HeightCuts.latticeChart_localDiffeo
      (Manifold.Orientation.euclideanOrientation 4))

abbrev sphereCoords (x : Exterior) : RiemannSphere × RiemannSphere := (x.val.1.val, x.val.2)

lemma positive_sphereCoords :
    Manifold.Orientation.PreservesOrientation (b := RiemannSphere.smoothSphere.prod
        RiemannSphere.smoothSphere) latticeOrientation
      (Manifold.Orientation.leftFirst Manifold.Orientation.Surface.sphereOrientation
        Manifold.Orientation.Surface.sphereOrientation)
      (sphereCoords ∘ latticeRegion.manifold.inner.f) := by
  have e :
      sphereCoords ∘ latticeRegion.manifold.inner.f = Prod.map RiemannSphere.ofComplex
        RiemannSphere.ofComplex ∘ Orientation.complexCoordinates := by
    funext x
    let p := latticeRegion.manifold.inner.f x
    exact Prod.ext
      (RiemannSphere.ofComplex_affineCoord (x := p.val.1.val) fun h => Pants.infinity_notMem (h ▸ p.val.1.prop)).symm
      (RiemannSphere.ofComplex_affineCoord (x := p.val.2) fun h => HorizontalFace.infinity_notMem p.val.1 (by rw [← h]; exact p.prop)).symm
  rw [e]
  exact latticeRegion_positive.comp (Manifold.Orientation.Surface.positive_sphereChart.leftProd
      Manifold.Orientation.Surface.positive_sphereChart)

abbrev vertexTwoBody := CircleProduct.body Pants.pants

abbrev vertexTwoInterior := vertexTwoBody.inner.domain

abbrev vertexTwoPoint (x : CircleProduct.Space Pants.pants) : Circle × CoveringSurface :=
  (x.1, Sum.inr (.inr x.2))

abbrev vertexTwoIncl : vertexTwoInterior.X → Lattice.vertical.inner.domain.X :=
  Prod.map id (Sum.inr ∘ Sum.inr)

lemma vertexTwoIncl_local :
    vertexTwoInterior.atlas.LocalDiffeo Lattice.vertical.inner.domain.atlas vertexTwoIncl :=
  circleStructure.id_local.prod ((pantsBody.inner.domain.atlas.localDiffeo_inr _).comp
      (DoubleCover.fourHoledSphere.collaredSurface.inner.domain.atlas.localDiffeo_inr _))

abbrev vertexTwoBeforeSurgery := West.decomposition.i ∘ vertexTwoPoint ∘ vertexTwoBody.inner.f

lemma vertexTwoBeforeSurgery_local :
    vertexTwoInterior.atlas.LocalDiffeo latticeBoundary.atlas vertexTwoBeforeSurgery :=
  vertexTwoIncl_local.comp West.atlasCompatible.red

lemma vertexTwoFace_positive :
    Manifold.Orientation.PreservesOrientation (a := vertexTwoInterior.prod openUnitInterval)
      (b := RiemannSphere.smoothSphere.prod RiemannSphere.smoothSphere)
      (Manifold.Orientation.rightFirst (bundleOrientation Pants.pants)
          Manifold.Orientation.openIntervalOrientation)
      (Manifold.Orientation.leftFirst Manifold.Orientation.Surface.sphereOrientation
          Manifold.Orientation.Surface.sphereOrientation)
      (fun y => sphereCoords (corner.red.map
        (vertexTwoPoint (vertexTwoBody.inner.f y.1), toHalf y.2))) := by
  have hp :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation Manifold.Orientation.openIntervalOrientation)
        Manifold.Orientation.Surface.sphereOrientation (infinityDisk.infinityChart.collar ∘
          Prod.map id posBand) :=
    ((Manifold.Orientation.PreservesOrientation.identity _).prod Manifold.Orientation.Products.positive_intervalIncl).comp
      (Manifold.Orientation.Surface.positive_frame _ infinityDisk.holomorphic_infinityChart)
  have hs :
      Manifold.Orientation.PreservesOrientation (bundleOrientation Pants.pants)
        (Manifold.Orientation.rightFirst (Manifold.Orientation.Surface.puncturedSphereOrientation
            Pants.pants) Manifold.Orientation.circleOrientation) Prod.swap :=
    Manifold.Orientation.positive_swap_head_tail _ _
  exact ((hs.prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.openIntervalOrientation)).comp
    (Manifold.Orientation.positive_assoc (Manifold.Orientation.Surface.puncturedSphereOrientation Pants.pants) Manifold.Orientation.circleOrientation Manifold.Orientation.openIntervalOrientation)).comp
      ((Manifold.Orientation.Surface.positive_punch Pants.pants).prod hp)

abbrev latticeBoundaryOrientation := orientedSurgery.L.outward

lemma positive_vertexTwoBeforeSurgery :
    Manifold.Orientation.PreservesOrientation (bundleOrientation Pants.pants).neg
      latticeBoundaryOrientation vertexTwoBeforeSurgery := by
  apply Manifold.Orientation.positive_of
  intro x
  let j := Lattice.vertical.inner.f ∘ vertexTwoIncl
  have cj : Continuous j :=
    Lattice.vertical.inner.open_emb.continuous.comp vertexTwoIncl_local.contMDiff.continuous
  have n := TripleGluing.Prism.tileGerm (P := West.decomposition)
    (.inl rfl) (j x) (Lattice.vertical.inner_not_boundary _)
  obtain ⟨t, ht⟩ := Manifold.Collars.exists_small_height
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually n.eventually_nhds)
  apply (Manifold.Orientation.Boundary.positiveAt_boundary_iff latticeRegion.overBoundary _
      latticeOrientation (t := t) (vertexTwoBeforeSurgery_local x)).mpr
  rw [Manifold.Orientation.rightFirst_neg_left, AtlasOrientation.neg_neg]
  apply (positive_sphereCoords.pointwise _).of_comp_left_regular
    (((vertexTwoBeforeSurgery_local.prod unitIntervalAtlas.id_local).comp latticeRegion.manifold.innerCollar_local) (x, t))
  apply (vertexTwoFace_positive.pointwise (x, t)).germ
  have cy : ContinuousAt (Prod.map j toHalf) (x, t) :=
    (cj.prodMap (continuous_subtype_val.subtype_mk _)).continuousAt
  filter_upwards [cy.eventually ht] with ⟨y, v⟩ h
  have red :
      latticeRegion.manifold.collar.map (West.decomposition.tile Rounding.standard
          (j y, toHalf v)) =
      corner.red.map (j y, toHalf v) := CollarGluing.rounding_red ..
  change West.decomposition.tile _ (j y, toHalf v) = (vertexTwoBeforeSurgery y, toHalf v) at h
  change _ = sphereCoords (latticeRegion.manifold.inner.f (latticeRegion.manifold.innerCollar
        (vertexTwoBeforeSurgery y, v)))
  rw [h] at red
  exact congrArg sphereCoords ((latticeRegion.manifold.map_innerCollar (vertexTwoBeforeSurgery y,
          v)).trans red).symm

abbrev exteriorOrientation := orientedSurgery.leftExterior.orientation

lemma positive_uncutExterior :
    Manifold.Orientation.PreservesOrientation exteriorOrientation latticeBoundaryOrientation
      (closeCut West.atlasCompatible ∘ cutBody.inner.f) :=
  Manifold.Orientation.Boundary.positive_of_pushIn (X := latticeBoundary) reunion cutBody _ _
    (gluing_local (X := latticeBoundary)
    (reunionQuotient West.atlasCompatible)) orientedSurgery.leftExteriorOrientation

lemma positive_exteriorIncl :
    Manifold.Orientation.PreservesOrientation exteriorOrientation
      heightSplitting.boundaryOrientation (West.attachment.p ∘ cutBody.inner.f) :=
  orientedSurgery.edgeL_pos

abbrev exteriorBeforeSurgery := BoundaryAssembly.projection West.decomposition

abbrev exteriorAfterSurgery := West.attachment.p ∘ cutProjection

lemma boundarySurgery_preserves {A : OpenManifold 3} (w : Orientation.Field A)
    (j : A.X → BoundaryAssembly.pieces.inner.domain.X)
    (r : A.atlas.LocalDiffeo BoundaryAssembly.pieces.inner.domain.atlas j) :
    Manifold.Orientation.PreservesOrientation w latticeBoundaryOrientation (exteriorBeforeSurgery ∘
        BoundaryAssembly.pieces.inner.f ∘ j) ↔
      Manifold.Orientation.PreservesOrientation w heightSplitting.boundaryOrientation
        (exteriorAfterSurgery ∘ BoundaryAssembly.pieces.inner.f ∘ j) := by
  have a : exteriorBeforeSurgery ∘ BoundaryAssembly.pieces.inner.f ∘ j =
      (closeCut West.atlasCompatible ∘ cutBody.inner.f) ∘ cutQuotient.innerMap ∘ j :=
    funext fun x => (closeCut_project _ _).symm.trans (congrArg _ (cutQuotient.map_innerMap (j x)).symm)
  have b : exteriorAfterSurgery ∘ BoundaryAssembly.pieces.inner.f ∘ j =
      (West.attachment.p ∘ cutBody.inner.f) ∘ cutQuotient.innerMap ∘ j :=
    funext fun x => congrArg West.attachment.p (cutQuotient.map_innerMap (j x)).symm
  have s := r.comp cutQuotient.innerMap_local
  rw [a, b, ← Manifold.Orientation.Boundary.positive_comp_iff s positive_uncutExterior,
      ← Manifold.Orientation.Boundary.positive_comp_iff s positive_exteriorIncl]

open Sum (inl inr)

lemma vertexTwo_afterSurgery (x : CircleProduct.Space Pants.pants) :
    ungappedVertex 2 x = exteriorAfterSurgery (inl (inr (inr x))) :=
  BoundaryGluing.projection_apply West.attachment (inr (inl (inr x)))

lemma vertexTwo_separator_positive :
    Manifold.Orientation.PreservesOrientation (bundleOrientation Pants.pants).neg
      heightSplitting.boundaryOrientation (ungappedVertex 2 ∘ vertexTwoBody.inner.f) := by
  let j : vertexTwoInterior.X → BoundaryAssembly.pieces.inner.domain.X := inl ∘ inr ∘ inr
  have r : vertexTwoInterior.atlas.LocalDiffeo BoundaryAssembly.pieces.inner.domain.atlas j :=
    ((vertexTwoInterior.atlas.localDiffeo_inr _).comp
      ((CircleProduct.body DoubleCover.fourHoledSphere).inner.domain.atlas.localDiffeo_inr _)).comp
      (FaceDecomposition.verticalPieces.inner.domain.atlas.localDiffeo_inl _)
  rw [show ungappedVertex 2 ∘ vertexTwoBody.inner.f = exteriorAfterSurgery ∘
      BoundaryAssembly.pieces.inner.f ∘ j
      from funext fun x => vertexTwo_afterSurgery _]
  exact (boundarySurgery_preserves _ j r).mp positive_vertexTwoBeforeSurgery

lemma vertexTwo_positive : VertexPositive 2 := by
  have e : (vertex 2).cell.orientation = bundleOrientation Pants.pants :=
    (positive_ungappedVertex 2).uniq vertexTwo_separator_positive.negR
  unfold VertexPositive
  rw [e]
  exact Manifold.Orientation.PreservesOrientation.identity _

lemma vertexOne_positive : VertexOnePositive :=
  (positive_iff_across_slot 4).mpr ((positive_iff_across_slot 5).mp vertexTwo_positive)

/-! ## Signs in the port charts -/

lemma positive_unfilledPart (i) :
    Manifold.Orientation.PreservesOrientation (bundleOrientation (pants i))
      (vertex i).cell.orientation (unfilledPart i).inside :=
  vertexOne_positive.vertexPositive i

lemma positive_boundaryCharts (i) (d : IncidentSlots i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (vertex i).outward ((boundaryCharts i).chart d) :=
  (vertexPositive_boundaryCharts i d).mp (vertexOne_positive.vertexPositive i)

lemma positive_jointCharts (p : Decomposition.Port) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      heightSplitting.seamBody.outward (jointCharts.chart p) :=
  (vertexPositive_jointCharts p).mp (vertexOne_positive.vertexPositive p.1)

lemma positive_slot (s : Incidence.Slot) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
        Manifold.Orientation.torusOrientation) heightSplitting.slotBody.orientation
      (slot s).inside :=
  vertexOne_positive.slot s

lemma positive_cap (b) :
    Manifold.Orientation.PreservesOrientation solidTorusOrientation
      (vertex (cableVertex b)).cell.orientation (fill b).cap.inside :=
  vertexOne_positive.positive_cap b

lemma positive_fillingCollar (b) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.torusOrientation Manifold.Orientation.bandOrientation).neg
      (vertex (cableVertex b)).cell.orientation (fill b).bicollar :=
  vertexOne_positive.positive_fillingCollar b

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
