import OAI.Geometry.ExoticSphere.Decomposition.SurgeryBand
import OAI.Geometry.ExoticSphere.Decomposition.WesternPages
import OAI.Geometry.Manifold.Collars.CollarCoordinate

/-!
The filled western splitting retains the specified inner faces and corridor coordinates and induces
an oriented presentation by prisms.
-/

/-! ## Walk the inner faces through surgery -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open _root_.OAI.Geometry.ExoticSphere.Decomposition.Seams
open Sum (inl inr)
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus Filling
open Lattice.WestDecomposition.CutCollar Lattice.BoundaryAssembly

def pageInLattice (c : Bool) (x : (unfilledPage c).X) : lattice.X :=
  corner.blue.boundary ((Western.ends c).inclusion x)

def pageInWest (c : Bool) (x : (filledPage c).X) :=
  heightSplitting.westPiece.body.collar.boundary (pageInSeparator c x)

lemma pageInSeparatorFrameB (x : CuspB.Pieces) :
    pageInSeparator false ((fillingInclusion false).point (CuspB.projection x)) =
      West.attachment.p (Surgery.cutProjection (includeB x)) := by
  rcases x with x|x|x
  · rw [fillingInclusion_pantsVertex_B, pageInSeparatorP]
    exact AttachingRegions.BoundaryGluing.projection_apply West.attachment (inr (inr (inl (inl x))))
  · rw [fillingInclusion_cablePiece_B, pageInSeparatorQ]
    exact AttachingRegions.BoundaryGluing.projection_apply West.attachment
      (inr (inr (inr (inl (inl x)))))
  · rw [fillingInclusion_solid_B, pageInSeparatorQ]
    exact AttachingRegions.BoundaryGluing.projection_apply West.attachment
      (inr (inr (inr (inl (inr x)))))

lemma pageInSeparatorFrameC (x : CuspC.Pieces) :
    pageInSeparator true ((fillingInclusion true).point (CuspC.projection x)) =
      West.attachment.p (Surgery.cutProjection (includeC x)) := by
  rcases x with x|x
  · rw [fillingInclusion_pantsVertex_C, pageInSeparatorP]
    exact AttachingRegions.BoundaryGluing.projection_apply West.attachment (inr (inr (inl (inr x))))
  · rw [fillingInclusion_cablePiece_C, pageInSeparatorQ]
    exact AttachingRegions.BoundaryGluing.projection_apply West.attachment
      (inr (inr (inr (inr (inl x)))))

lemma pageInSeparator_cap (x) :
    pageInSeparator true (solidFilling.R.point x) = West.attachment.q (inr x) := by
  obtain ⟨x, rfl⟩ := reverseLongitude.surjective x
  rw [solidFilling_cap_C, pageInSeparatorQ]
  exact AttachingRegions.BoundaryGluing.projection_apply West.attachment
    (inr (inr (inr (inr (inr (reverseLongitude x))))))

lemma pageInWestB (x) :
    pageInWest false ((fillingInclusion false).point x) = West.attachment.i
      (pageInLattice false x) := by
  obtain ⟨x, rfl⟩ := CuspB.isQuotientMap.surjective x
  rw [pageInWest, pageInSeparatorFrameB]
  exact (West.attachment.collar_cut _ 0).trans (congrArg _ (boundary_B West.atlasCompatible x))

lemma pageInWestC (x) :
    pageInWest true ((fillingInclusion true).point x) = West.attachment.i
      (pageInLattice true (surgeryCollar.pushIn x)) := by
  obtain ⟨x, rfl⟩ := CuspC.isQuotientMap.surjective x
  rw [pageInWest, pageInSeparatorFrameC]
  exact (West.attachment.collar_cut _ 0).trans (congrArg _ (boundary_C West.atlasCompatible x))

lemma pageInWest_solidFilling (x) :
    pageInWest true (solidFilling.R.point x) = West.attachment.j (x, ClosedBand.right 0) := by
  rw [pageInWest, pageInSeparator_cap]
  exact West.attachment.collar_ends _ 0

def innerEnd (c : Bool) : Manifold.Collars.Prism.End := cond c .top .bottom

def outerEnd (c : Bool) : Manifold.Collars.Prism.End := cond c .bottom .top

variable {N : Region 2} [CompactSpace N.boundary.X]

def unfilledSide (j : UnfilledCut N) :
    (c : Bool) → Manifold.Collars.CutSide lattice (Manifold.Collars.RoundedPrism.prism
        (unfilledPage c)) N
  | false => j.R
  | true => j.L

def filledSide (k : FilledCut N) :
    (c : Bool) → Manifold.Collars.CutSide heightSplitting.westPiece.region
      (Manifold.Collars.RoundedPrism.prism (orientedPage c)) N
  | false => k.R
  | true => k.L

structure FixesInnerFaces (j : UnfilledCut N) : Prop where
  fix (c x) : (unfilledSide j c).inclusion (x, (innerEnd c).depth 0) = pageInLattice c x
  safe (c x y t) : (unfilledSide j c).seamCollar y t ≠ pageInLattice c x

structure FixesFilledInnerFaces (k : FilledCut N) : Prop where
  fix (c x) : (filledSide k c).inclusion (x, (innerEnd c).depth 0) = pageInWest c x
  safe (c x y t) : (filledSide k c).seamCollar y t ≠ pageInWest c x

variable {j : UnfilledCut N} {k : FilledCut N}

lemma seam_disjoint_surgeryBlock (g : MeetsSurgeryBand j) (y t z) :
    West.attachment.i (j.L.seamCollar y t) ≠ West.attachment.j z := by
  intro h
  obtain ⟨⟨x, v⟩, e, -⟩ := (West.attachment.pushout.eq_iff _ _).mp h
  change (cutCorner West.atlasCompatible).red.boundary _ = _ at e
  rw [attaching_boundary] at e
  change lattice.manifold.collar.boundary (boundaryCut.i (x, v)) = _ at e
  rw [boundaryCut_i] at e
  exact g.disjoint _ _ _ _ e.symm

lemma fixesFilledInnerFaces (s : ExtendsAdjustedCut j k) (g : MeetsSurgeryBand j)
    (h : FixesInnerFaces j) :
    FixesFilledInnerFaces k where
  fix := by
    rintro (_|_) x
    · exact (s.fillB x _).trans ((congrArg _ (h.fix false x)).trans (pageInWestB x).symm)
    rcases solidFilling.cover x with ⟨x,rfl⟩|⟨x,rfl⟩
    · refine (s.fillC x (ClosedBand.left 0)).trans (Eq.trans ?_ (pageInWestC x).symm)
      rw [prismChange_top]
      exact congrArg _ (h.fix true _)
    exact (s.solid x _).trans (pageInWest_solidFilling x).symm
  safe := by
    rintro (_|_) x y t
    · change k.R.seamCollar y t ≠ pageInWest false ((fillingInclusion false).point x)
      rw [s.right_seam, pageInWestB]
      exact West.attachment.pushout.closed_left.injective.ne (h.safe false x y t)
    change k.L.seamCollar y t ≠ _
    rw [s.left_seam]
    rcases solidFilling.cover x with ⟨x,rfl⟩|⟨x,rfl⟩
    · erw [pageInWestC]
      exact West.attachment.pushout.closed_left.injective.ne (h.safe true _ y t)
    rw [pageInWest_solidFilling]
    exact seam_disjoint_surgeryBlock g _ _ _

end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams hiding latticeRegion
open Sum (inl inr)
open ExoticSphere.Lattice.WestDecomposition ExoticSphere.Lattice.HorizontalFace
  ExoticSphere.Lattice.Pants ExoticSphere.Lattice.Surgery ExoticSphere.Lattice.SolidTorus
  ExoticSphere.Decomposition.Western.Filling

abbrev ExoticSphere.Decomposition.Western.seamPrism (e) :=
  Manifold.Collars.Rounding.shortenCollar (Manifold.Collars.RoundedPrism.prism Western.middlePage) e

instance (e) : CompactSpace (Western.seamPrism e).boundary.X :=
  inferInstanceAs (CompactSpace (Manifold.Collars.RoundedPrism.prism Western.middlePage).boundary.X)

def ExoticSphere.Decomposition.Western.seamStructure (e) :
    Manifold.Collars.PrismStructure (Western.seamPrism e) Western.middlePage where
  slit := Manifold.Collars.RoundedPrism.halves Western.middlePage
  smoothCut := (Manifold.Collars.RoundedPrism.halves Western.middlePage).smooth_gluedAtlas
  productEquiv := Manifold.Collars.Rounding.collarChange _ e
  boundary_eq _ := rfl

lemma ExoticSphere.Decomposition.Western.seamPrism_core (e) :
    ⇑(Western.seamStructure e).interiorDiffeo = id :=
  funext fun z => (Manifold.Collars.RoundedPrism.prism
      Western.middlePage).manifold.inner.open_emb.injective
    ((Western.seamStructure e).productEquiv.preservesGerm.map_innerDiffeo z)

namespace ExoticSphere.Decomposition.Western.CorridorWidth
variable (R : CorridorWidth)

def height (v : R.strip) : Band :=
  ⟨v.val, abs_lt.mp ((R.bound v).trans (by norm_num))⟩

lemma heightPos :
    Manifold.Orientation.PreservesOrientation R.orientation Manifold.Orientation.bandOrientation
      R.height :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective R.val_pos

def pageEmbedding (z : R.strip × middlePage.X) :
    (Manifold.Collars.RoundedPrism.prism middlePage).X :=
  (z.2, ClosedBand.into (Band.reflect (R.height z.1)))

def interiorEmbedding (z : R.strip × middlePage.body.inner.domain.X) :
    (Manifold.Collars.RoundedPrism.prism middlePage).manifold.inner.domain.X :=
  (z.2, Band.reflect (R.height z.1))

abbrev productOrientation :=
  Manifold.Orientation.leftFirst R.orientation middlePage.cell.orientation

lemma pageEmbedding_emb : IsOpenEmbedding R.pageEmbedding :=
  let ho := SmoothStructure.LocalDiffeo.isOpenEmbedding R.heightPos.regular
    (fun _ _ h => Subtype.ext (congrArg (fun t : Band => t.val) h))
  (IsOpenEmbedding.id.prodMap (ClosedBand.isOpenEmbedding_into.comp
    (Manifold.Gluing.reflection.toHomeomorph.isOpenEmbedding.comp ho))).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding

lemma interiorEmbeddingPos :
    Manifold.Orientation.PreservesOrientation (a := R.interval.prod middlePage.body.inner.domain)
    R.productOrientation (Manifold.Orientation.rightFirst middlePage.cell.orientation
        Manifold.Orientation.bandOrientation).neg R.interiorEmbedding := by
  rw [← Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.positive_swap_head_tail R.orientation
      middlePage.cell.orientation).comp
    ((Manifold.Orientation.PreservesOrientation.identity middlePage.cell.orientation).prod (R.heightPos.comp Manifold.Orientation.Products.negative_band_reflect))

end ExoticSphere.Decomposition.Western.CorridorWidth

variable {R : Western.CorridorWidth} {e : CollarRescaling}

def ExoticSphere.Decomposition.Western.RealizesTransport (d : Western.OrientedTransport R)
    (j : UnfilledCut (Western.seamPrism e)) :
    Prop :=
  ∀ c z, (Western.unfilledSide j c).inclusion (d.unfilledMap c z, (Western.outerEnd c).depth 0) =
    (Western.unfilledSide j c).seam (R.pageEmbedding z)

def ExoticSphere.Decomposition.Western.RealizesFilledTransport (d : Western.OrientedTransport R)
    (k : FilledCut (Western.seamPrism e)) :
    Prop :=
  ∀ c z, (c = true → d.unfilledMap true z ∉ surgeryCollar.truncation CollarShift.minHeight) →
    (Western.filledSide k c).inclusion (d.face c z, (Western.outerEnd c).depth 0) =
      (Western.filledSide k c).seam (R.pageEmbedding z)

variable {d : Western.OrientedTransport R} {j : UnfilledCut (Western.seamPrism e)}
  {k : FilledCut (Western.seamPrism e)}

lemma ExoticSphere.Decomposition.Western.realizesFilledTransport (s : ExtendsAdjustedCut j k)
    (p : Western.RealizesTransport d j) :
    Western.RealizesFilledTransport d k := by
  rintro (_|_) z g
  · exact (s.fillB ..).trans ((congrArg _ (p false z)).trans (s.right_seam _ 0).symm)
  refine (s.fillC _ (ClosedBand.right 0)).trans ?_
  rw [prismChange_bottom _ (g rfl)]
  exact (congrArg _ (p true z)).trans (s.left_seam _ 0).symm

abbrev ExoticSphere.Decomposition.Western.inward (c) :=
  Manifold.Collars.RoundedPrism.prismFace (Western.orientedPage c) (Western.innerEnd c)

abbrev ExoticSphere.Decomposition.Western.outward (c) :=
  Manifold.Collars.RoundedPrism.prismFace (Western.orientedPage c) (Western.outerEnd c)

lemma ExoticSphere.Decomposition.Western.seamFace_agrees_on_corridor
    (p : Western.RealizesFilledTransport d k) (c z) (g : c = true → d.unfilledMap true z ∉
      surgeryCollar.truncation CollarShift.minHeight) :
    (Western.filledSide k c).seamInBoundary (R.pageEmbedding z) = Western.outward c
      (d.face c z) := by
  apply (Manifold.Collars.RoundedPrism.prism (Western.orientedPage
        c)).manifold.collar.isClosedEmbedding_boundary.injective
  apply (Western.filledSide k c).inclusion_closedEmbedding.injective
  rw [Manifold.Collars.CutSide.seam_seamInBoundary, Western.outward,
      Manifold.Collars.RoundedPrism.boundary_prismFace, p c z g]

end

end OAI.Geometry

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams hiding latticeRegion
open Sum (inl inr)
open ExoticSphere.Lattice.WestDecomposition ExoticSphere.Lattice.HorizontalFace
  ExoticSphere.Lattice.Pants ExoticSphere.Lattice.Surgery ExoticSphere.Lattice.SolidTorus
  ExoticSphere.Decomposition.Western.Filling

structure ExoticSphere.Decomposition.Western.FilledSplitting (R : Western.CorridorWidth)
    (e : CollarRescaling) where
  transport : Western.OrientedTransport R
  cut : FilledCut (Western.seamPrism e)
  fixesInnerFaces : Western.FixesFilledInnerFaces cut
  realizesTransport : Western.RealizesFilledTransport transport cut

namespace ExoticSphere.Decomposition.Western.FilledSplitting
variable {R : CorridorWidth} {e : CollarRescaling} (s : FilledSplitting R e)

abbrev sideInclusion := filledSide s.cut

abbrev orientedCut :=
  Manifold.Collars.CornerSplitting.toCornerCut heightSplitting.westPiece s.cut.swap

def prismOrientation :
    (c : Bool) → Orientation.Field (Manifold.Collars.RoundedPrism.prism
        (orientedPage c)).manifold.inner.domain
  | false => s.orientedCut.L.cell.orientation
  | true => s.orientedCut.R.cell.orientation

def piece (c : Bool) : Manifold.Collars.CompactPiece 3 :=
  .fromRegion (Manifold.Collars.RoundedPrism.prism (orientedPage c)) (s.prismOrientation c)
    inferInstance

def exteriorOrientation :
    (c : Bool) → Orientation.Field (s.sideInclusion c).outerFace.manifold.inner.domain
  | false => s.orientedCut.leftExteriorPiece.cell.orientation
  | true => s.orientedCut.rightExteriorPiece.cell.orientation

def outerPieces (c : Bool) : Manifold.Collars.CompactPiece 2 :=
  .fromRegion ⟨_, (s.sideInclusion c).outerFace⟩ (s.exteriorOrientation c)
    (by cases c; exact s.orientedCut.leftExteriorPiece.cell.compact; exact s.orientedCut.rightExteriorPiece.cell.compact)

lemma edge_pos (c) :
    Manifold.Orientation.PreservesOrientation (s.exteriorOrientation c)
      heightSplitting.boundaryOrientation
    ((s.sideInclusion c).edge ∘ (s.outerPieces c).body.inner.f) := by
  cases c
  · exact s.orientedCut.edgeL_pos
  exact s.orientedCut.edgeR_pos

lemma positive_exterior (c) :
    Manifold.Orientation.PreservesOrientation (s.exteriorOrientation c) (s.piece c).outward
    ((s.sideInclusion c).outerInBoundary ∘ (s.outerPieces c).body.inner.f) := by
  cases c
  · exact s.orientedCut.leftExteriorOrientation
  exact s.orientedCut.rightExteriorOrientation

lemma sewn_pageInSeparator (c x) :
    (s.sideInclusion c).inclusion ((s.piece c).body.collar.boundary (inward c x)) =
      pageInWest c x :=
  (congrArg _ (Manifold.Collars.RoundedPrism.boundary_prismFace ..)).trans
    (s.fixesInnerFaces.fix c x)

lemma safe (c x) : pageInWest c x ∉ range (s.sideInclusion c).seam :=
  fun ⟨y, h⟩ => s.fixesInnerFaces.safe c x y 0 h

lemma inward_pos (c) :
    Manifold.Orientation.PreservesOrientation (filledPage c).cell.orientation.neg
      (s.piece c).outward
      (inward c ∘ (filledPage c).body.inner.f) :=
  (s.sideInclusion c).pos_strict (s.positive_exterior c) (s.edge_pos c)
    (fun _ => s.sewn_pageInSeparator c _) (fun _ => s.safe c _) (pageInSeparatorPos c).negL

lemma rightward (c) :
    (Manifold.Collars.RoundedPrism.prismStructure (orientedPage c)).OrientsTop (s.piece c) := by
  cases c
  · exact Manifold.Collars.PrismStructure.ofBottom _ _ (s.inward_pos false)
  change Manifold.Orientation.PreservesOrientation (pageOrientation true) _ _
  rw [pageOrientation_true]
  exact s.inward_pos true

lemma leftEmbedding (z) :
    s.orientedCut.leftSeamMap (R.pageEmbedding z) = outward false (s.transport.face false z) :=
  seamFace_agrees_on_corridor s.realizesTransport false z (by simp)

lemma seam_injective : Injective (s.orientedCut.leftSeamMap ∘ s.orientedCut.seam.body.inner.f) :=
  (Manifold.Collars.CornerFaces.red_embedding s.orientedCut.cut.left).injective.comp
    s.orientedCut.seam.body.inner.open_emb.injective

lemma interiorEmbedding_pos :
    Manifold.Orientation.PreservesOrientation (a := R.interval.prod middlePage.body.inner.domain)
      R.productOrientation s.orientedCut.seam.cell.orientation R.interiorEmbedding := by
  have h :
      Manifold.Orientation.PreservesOrientation s.orientedCut.seam.cell.orientation
        (s.piece false).outward
      (s.orientedCut.leftSeamMap ∘ s.orientedCut.seam.body.inner.f) := s.orientedCut.leftSeamOrientation
  apply h.of_comp_left s.seam_injective
  rw [show (s.orientedCut.leftSeamMap ∘ s.orientedCut.seam.body.inner.f) ∘ R.interiorEmbedding =
      (outward false ∘ (filledPage false).body.inner.f) ∘ s.transport.filledInteriorMap false from
    funext fun z => (s.leftEmbedding (z.1, middlePage.body.inner.f z.2)).trans
      (congrArg _ (s.transport.filledInteriorMap_read false z).symm)]
  exact (s.transport.positive false).comp (s.rightward false)

lemma seam_right : (seamStructure e).OrientsTop s.orientedCut.seam := by
  apply Manifold.Collars.PrismStructure.ofInteriorDiffeoAt
  intro y
  refine ⟨(R.interiorEmbedding (R.center, y)).2, ?_⟩
  erw [seamPrism_core]
  exact ((R.interiorEmbeddingPos.pointwise (R.center, y)).of_comp_right (g := id)
      (s.interiorEmbedding_pos.pointwise _)).negR

def side (c) : Manifold.Collars.OrientedPrism (s.piece c) (orientedPage c) :=
  Manifold.Collars.PrismStructure.orientedPrism _ _ (s.rightward c)

lemma onto (c x) : ∃ z : (s.outerPieces c).X, (s.sideInclusion c).outerInBoundary z = inward c x ∧
    (s.sideInclusion c).edge z = pageInSeparator c x :=
  (s.sideInclusion c).at_edge _ _ (s.sewn_pageInSeparator c x)

def presentation : PagePresentation where
  width := R
  orientedTransport := s.transport
  cut := s.orientedCut
  leftPrism := s.side false
  rightPrism := s.side true
  seamPrism := Manifold.Collars.PrismStructure.orientedPrism _ _ s.seam_right
  faceB x := (s.onto false x).choose
  faceC x := (s.onto true x).choose
  readB := funext fun x => (s.onto false x).choose_spec.1
  readC := funext fun x => (s.onto true x).choose_spec.1
  pageInSeparatorB := funext fun x => (s.onto false x).choose_spec.2
  pageInSeparatorC := funext fun x => (s.onto true x).choose_spec.2

end ExoticSphere.Decomposition.Western.FilledSplitting

structure ExoticSphere.Decomposition.Western.UnfilledSplitting (R : Western.CorridorWidth)
    (e : CollarRescaling) where
  transport : Western.OrientedTransport R
  cut : UnfilledCut (Western.seamPrism e)
  fixesInnerFaces : Western.FixesInnerFaces cut
  realizesTransport : Western.RealizesTransport transport cut
  meetsSurgeryBand : MeetsSurgeryBand cut

def ExoticSphere.Decomposition.Western.UnfilledSplitting.filledSplitting {R e}
    (r : Western.UnfilledSplitting R e) :
    Western.FilledSplitting R e where
  transport := r.transport
  cut := (exists_adjustedExtension r.meetsSurgeryBand).choose
  fixesInnerFaces := Western.fixesFilledInnerFaces (exists_adjustedExtension r.meetsSurgeryBand).choose_spec r.meetsSurgeryBand r.fixesInnerFaces
  realizesTransport := Western.realizesFilledTransport (exists_adjustedExtension r.meetsSurgeryBand).choose_spec r.realizesTransport

lemma ExoticSphere.Decomposition.Western.UnfilledSplitting.extendsCut {R e}
    (r : Western.UnfilledSplitting R e) :
    ExtendsAdjustedCut r.cut r.filledSplitting.cut :=
  (exists_adjustedExtension r.meetsSurgeryBand).choose_spec

end

end OAI.Geometry
