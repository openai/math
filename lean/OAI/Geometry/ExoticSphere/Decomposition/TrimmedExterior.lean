import OAI.Geometry.ExoticSphere.Decomposition.ArmCollars
import OAI.Geometry.Manifold.Collars.EmbeddingIsotopy
import OAI.Geometry.Manifold.Collars.GlueEmbeddings

/-!
Compatible embeddings of the trimmed faces glue to an embedding of the trimmed exterior in the
separator.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

section
open ExoticSphere.Decomposition.Western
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

variable {R : CorridorWidth} {e : CollarRescaling} (s : FilledSplitting R e)

lemma ExoticSphere.Decomposition.Compression.includeSeam_compresses :
    (Compression.includeSeam s).inside.Compresses := by
  have h : range (Compression.includeSeam s).inside.f =
      (Compression.surfaceTrim.inside : Set middlePage.toCollaredPiece.inside.X) ×ˢ {t : Band | |t.val| < R.radius} := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨v, y⟩, g⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
      exact ⟨y.prop,show |-v.val| < _ by rw [abs_neg]; exact abs_lt.mpr v.prop⟩
    · rintro ⟨k, h⟩
      have v : |-t.val| < R.radius := by rw [abs_neg]; exact h
      exact ⟨(⟨_, abs_lt.mp v⟩, ⟨x, k⟩), Prod.ext rfl (Subtype.ext (neg_neg _))⟩
  obtain ⟨p, a⟩ := Compression.surfaceTrim.isotopy
  obtain ⟨q, b⟩ :=
    Manifold.Collars.EmbeddingIsotopy.compresses_band R.pos (R.narrow.trans (by norm_num))
  exact Manifold.Collars.EmbeddingIsotopy.compresses _ (p.prod q) (by rw [h]; exact a.prod b)

end

open ExoticSphere.Decomposition.Western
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

open ExoticSphere.Decomposition.Western.PrismCut

def ExoticSphere.Decomposition.Compression.glueSides {R : CorridorWidth} {e : CollarRescaling}
    (p : FilledSplitting R e)
    (k : ∀ c, Compression.MatchesArmCollars p c) :=
  Manifold.Collars.GlueEmbeddings.glueExterior (L := (Compression.leftTrim p.presentation).neg.cell)
    (R := (Compression.rightTrim p.presentation).cell)
    p.orientedCut (k false).exterior (k true).exterior

      (Eq.trans (b := Compression.armInPrism) rfl rfl)

def ExoticSphere.Decomposition.Compression.gluedSides :=
  Compression.glueSides filledSplitting Compression.matchesArmCollars

abbrev ExoticSphere.Decomposition.Compression.trimmedExterior :=
  Compression.gluedSides.orientedManifold

abbrev ExoticSphere.Decomposition.Compression.exteriorCut := Compression.gluedSides.cut

abbrev ExoticSphere.Decomposition.Compression.inSeparator := Compression.gluedSides.embedding

def ExoticSphere.Decomposition.Compression.sideInSeparator (c) :
    (Compression.trimmedSide width c).X → heightSplitting.Y.X :=
  (filledSplitting.sideInclusion c).edge ∘ (Compression.exteriorEmbedding c).f

lemma ExoticSphere.Decomposition.Compression.left_sideInSeparator (x) :
    Compression.inSeparator.f (Compression.exteriorCut.i x) = Compression.sideInSeparator false x :=
  congrArg Compression.gluedSides.identification (Compression.gluedSides.leftMap x)

lemma ExoticSphere.Decomposition.Compression.right_sideInSeparator (x) :
    Compression.inSeparator.f (Compression.exteriorCut.j x) = Compression.sideInSeparator true x :=
  congrArg Compression.gluedSides.identification (Compression.gluedSides.rightMap x)

def ExoticSphere.Decomposition.Compression.trimImage : Set heightSplitting.Y.X :=
  range Compression.inSeparator.f

lemma ExoticSphere.Decomposition.Compression.trimImage_open : IsOpen trimImage :=
  Compression.inSeparator.embedding.isOpen_range

lemma ExoticSphere.Decomposition.Compression.sideInSeparator_mem (c x) :
    Compression.sideInSeparator c x ∈ trimImage := by
  cases c
  · exact ⟨_, Compression.left_sideInSeparator x⟩
  exact ⟨_, Compression.right_sideInSeparator x⟩

lemma ExoticSphere.Decomposition.Compression.trimImage_iff (y) :
    y ∈ Compression.trimImage ↔ ∃ c, y ∈ range (Compression.sideInSeparator c) := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases Compression.exteriorCut.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨false, x, (Compression.left_sideInSeparator x).symm⟩
    exact ⟨true, x, (Compression.right_sideInSeparator x).symm⟩
  rintro ⟨c, x, rfl⟩; exact Compression.sideInSeparator_mem ..

lemma ExoticSphere.Decomposition.Compression.sideInSeparator_iff (c y) :
    y ∈ range (Compression.sideInSeparator c) ↔
    ∃ x, heightSplitting.westPiece.body.collar.boundary y = Compression.sideInWest c
      (Compression.trimInBoundary width c x) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (Compression.matchesArmCollars c).map_boundaryInWest x⟩
  rintro ⟨x, g⟩
  exact ⟨x, heightSplitting.westPiece.body.collar.isClosedEmbedding_boundary.injective
    (((Compression.matchesArmCollars c).map_boundaryInWest x).trans g.symm)⟩

lemma ExoticSphere.Decomposition.Compression.walk_sideInSeparator (c x) :
    pageInSeparator c x ∈ range (Compression.sideInSeparator c) := by
  obtain ⟨y, h⟩ := Compression.trimInBoundary_inner width c x
  refine (Compression.sideInSeparator_iff ..).mpr ⟨y, ?_⟩
  rw [h]; exact (Compression.boundaryInWest_inner filledSplitting c x).symm

def ExoticSphere.Decomposition.Compression.AvoidsRemovedVertex : Prop :=
  Compression.trimImage ⊆ range westComplement.inclusion.f

def ExoticSphere.Decomposition.Compression.complementImage :=
  westComplement.inclusion.f ⁻¹' Compression.trimImage

def ExoticSphere.Decomposition.Compression.inComplement (a : Compression.AvoidsRemovedVertex) :
    Manifold.Collars.OrientedEmbedding Compression.trimmedExterior westComplement.interior :=
  westComplement.inclusion.factorIn Compression.inSeparator a

lemma ExoticSphere.Decomposition.Compression.inSeparator_eq (a : Compression.AvoidsRemovedVertex)
    (x) :
    westComplement.inclusion.f ((Compression.inComplement a).f x) = Compression.inSeparator.f x :=
      westComplement.inclusion.factorIn_f Compression.inSeparator a x

lemma ExoticSphere.Decomposition.Compression.inSeparator_range
    (a : Compression.AvoidsRemovedVertex) :
    range (Compression.inComplement a).f = complementImage := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, (Compression.inSeparator_eq a y).symm⟩
  rintro ⟨y, h⟩; exact ⟨y, westComplement.inclusion.inj ((Compression.inSeparator_eq _ y).trans h)⟩

def ExoticSphere.Decomposition.Compression.CompressesComplement : Prop :=
  ∃ p : Manifold.Collars.EmbeddingIsotopy westComplement.interior.toOpenManifold,
    p.CompressesTo Compression.complementImage

def ExoticSphere.Decomposition.Compression.mkDiagram (a : Compression.AvoidsRemovedVertex)
    (h : Compression.CompressesComplement) :
    Compression.TrimDiagram presentation where
  includeSeam := Compression.includeSeam filledSplitting
  seam_compresses := Compression.includeSeam_compresses filledSplitting
  left_compresses := (Compression.sideTrim width false).compresses
  right_compresses := (Compression.sideTrim width true).compresses
  leftExterior := Compression.exteriorEmbedding false
  rightExterior := Compression.exteriorEmbedding true
  left_arm := rfl
  right_arm := rfl
  left_seam := Compression.seamProductMap_B filledSplitting
  right_seam := Compression.seamProductMap_C filledSplitting
  left_equator := funext (Compression.matchesArmCollars false).map_eq
  right_equator := funext (Compression.matchesArmCollars true).map_eq
  trimmedExterior := Compression.trimmedExterior
  cut := Compression.exteriorCut
  intoComplement := Compression.inComplement a
  complement_compresses := Manifold.Collars.EmbeddingIsotopy.compresses _ h.choose ((Compression.inSeparator_range a).symm ▸ h.choose_spec)
  left_factors := funext fun x =>
    (Compression.left_sideInSeparator x).symm.trans (Compression.inSeparator_eq a _).symm
  right_factors := funext fun x =>
    (Compression.right_sideInSeparator x).symm.trans (Compression.inSeparator_eq a _).symm

end

end OAI.Geometry
