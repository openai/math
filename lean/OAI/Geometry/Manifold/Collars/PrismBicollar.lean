import OAI.Geometry.Manifold.Collars.PrismFaces
import OAI.Geometry.Manifold.Collars.RoundingComparison
import OAI.Geometry.Manifold.Collars.SeparatingBicollar

/-!
For a cut along a rounded prism, the page and normal coordinates give a triple corner chart on each
side.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open CollarCoordinate

variable {n : ℕ} (F : CompactPiece n)

attribute [local instance] RoundedPrism.trayDoubleCompact

abbrev RoundedPrism.cornerTori := Cylinder.boundary F.bd

abbrev RoundedPrism.prismCorner := CollaredCylinder.corner F.body

abbrev RoundedPrism.pageDepth : CollarCoordinate (RoundedPrism.prism F).X :=
  Rounding.collarCoord (RoundedPrism.prismCorner F).red

abbrev RoundedPrism.radialDepth : CollarCoordinate (RoundedPrism.prism F).X :=
  Rounding.collarCoord (RoundedPrism.prismCorner F).blue

lemma RoundedPrism.prism_roundsPair :
    RoundsPair (RoundedPrism.radialDepth F) (RoundedPrism.pageDepth F)
      (Rounding.collarOf (RoundedPrism.prism F)) :=
  Rounding.round_roundsPair (RoundedPrism.halves F) (RoundedPrism.prismCorner F)

open Gluing.OctantChart Gluing.Rounding

abbrev RoundedPrism.cornerChart :
    (RoundedPrism.cornerTori F).X × Square → (RoundedPrism.prism F).X :=
  Rounding.cornerCoords (RoundedPrism.prismCorner F)

lemma RoundedPrism.cornerChart_page (z) :
    (RoundedPrism.pageDepth F).depth (RoundedPrism.cornerChart F z) = z.2.2 :=
  Rounding.collarCoord_at ..

lemma RoundedPrism.cornerChart_radial (z) :
    (RoundedPrism.radialDepth F).depth (RoundedPrism.cornerChart F z) = z.2.1 := by
  rw [RoundedPrism.cornerChart, Rounding.cornerCoords_blue, RoundedPrism.radialDepth,
      Rounding.collarCoord_at]

lemma RoundedPrism.exists_cornerCoords (x) (r : (RoundedPrism.radialDepth F).IsZero x)
    (p : (RoundedPrism.pageDepth F).IsZero x) :
    ∃ y, RoundedPrism.cornerChart F (y, 0, 0) = x := by
  obtain ⟨y, rfl⟩ := (Rounding.collarCoord_hit ..).mp p
  obtain ⟨z, rfl⟩ :=
    ((RoundedPrism.prismCorner F).mem_blue_iff y 0).mp ((Rounding.collarCoord_hit ..).mp r)
  exact ⟨z, rfl⟩

lemma RoundedPrism.cornerChart_mem_boundary_iff (z) :
    RoundedPrism.cornerChart F z ∈ range (RoundedPrism.prism F).manifold.collar.boundary ↔ z.2.1 =
      0 ∨ z.2.2 = 0 := by
  rw [← Rounding.collarCoord_hit]
  change (Rounding.collarOf _).IsZero _ ↔ _
  rw [(RoundedPrism.prism_roundsPair F).zero_iff, IsZero, IsZero, RoundedPrism.cornerChart_page,
      RoundedPrism.cornerChart_radial]

def RoundedPrism.cornerInteriorChart (x : (RoundedPrism.cornerTori F).X × OpenUnit × OpenUnit) :
    (RoundedPrism.prism F).manifold.inner.domain.X :=
  (RoundedPrism.prismCorner F).innerCollar ((Cylinder.manifold F.bd).innerCollar (x.1, x.2.1),
      x.2.2)

lemma RoundedPrism.cornerInteriorChart_loc :
    ((RoundedPrism.cornerTori F).atlas.prod (unitIntervalAtlas.prod unitIntervalAtlas)).LocalDiffeo
      (RoundedPrism.prism F).manifold.inner.domain.atlas
      (RoundedPrism.cornerInteriorChart F) :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc ..).symm.isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
          (Cylinder.manifold F.bd).innerCollar_local unitIntervalAtlas.id_local)
      (RoundedPrism.prismCorner F).local_innerCollar)

lemma RoundedPrism.cornerInteriorChart_read (x) :
    (RoundedPrism.prism F).manifold.inner.f (RoundedPrism.cornerInteriorChart F x) =
      RoundedPrism.cornerChart F (x.1, toHalf x.2.1, toHalf x.2.2) := by
  refine ((RoundedPrism.prismCorner F).map_innerCollar _).trans ?_
  rw [(Cylinder.manifold F.bd).map_innerCollar]
  rfl

abbrev RoundedPrism.shortenedPrism (e) := Rounding.shortenCollar (RoundedPrism.prism F) e

local instance RoundedPrism.shortenedPrism_cornerTori (e) : CompactSpace (RoundedPrism.shortenedPrism F e).boundary.X :=
  inferInstanceAs (CompactSpace (RoundedPrism.prism F).boundary.X)

namespace SeparatingBicollar.CompatibleCollars
variable {F} {M : Region (n+2)} {e : CollarRescaling}
  {k : SeparatingBicollar (RoundedPrism.shortenedPrism F e) M} (g : k.CompatibleCollars) (c : Bool)

def tripleCoords (z : (RoundedPrism.cornerTori F).X × Octant) : (g.roundedSide c).X :=
  (g.corner c).red.map (RoundedPrism.cornerChart F (z.1, z.2.2), z.2.1)

lemma tripleCoords_emb : IsOpenEmbedding (g.tripleCoords c) :=
  (g.corner c).red.emb.comp
    (((Rounding.cornerCoordsOpen (RoundedPrism.prismCorner F)).prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodAssoc ..).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.prodComm ..).isOpenEmbedding)))

lemma tripleCoords_inner (z) :
    g.tripleCoords c z ∈ range (g.roundedSide c).manifold.inner.f ↔ z.2 ∈
      range includeInterior := by
  refine ((g.corner c).range_iff _).trans ?_
  rw [tripleCoords, (g.corner c).mem_faces_iff, Rounding.mem_range_openOctant]
  have h :
      (RoundedPrism.shortenedPrism F e).manifold.collar.boundary =
        (RoundedPrism.prism F).manifold.collar.boundary :=
    Collar.rescale_boundary _
  rw [h, RoundedPrism.cornerChart_mem_boundary_iff, not_or, not_or]

def tripleChart : TripleCornerChart (RoundedPrism.cornerTori F) (g.roundedSide c) where
  base := g.tripleCoords c
  emb := g.tripleCoords_emb c
  atlas := {
    chart := fun z => (g.corner c).innerCollar (RoundedPrism.cornerInteriorChart F (z.1, z.2.2), z.2.1)
    localDiffeo := SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.prod (RoundedPrism.cornerTori F).atlas.id_local (SmoothStructure.prodComm ..).isLocalDiffeomorph)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc ..).symm.isLocalDiffeomorph
        (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod (RoundedPrism.cornerInteriorChart_loc F) unitIntervalAtlas.id_local)
          (g.corner c).local_innerCollar))
    map_chart := fun _ => ((g.corner c).map_innerCollar _).trans
      (congrArg _ (Prod.ext (RoundedPrism.cornerInteriorChart_read F _) rfl))
    mem_inner_iff := g.tripleCoords_inner c }

end SeparatingBicollar.CompatibleCollars

end

end OAI.Geometry.Manifold.Collars

/-! ## `PrismBicollar` cutting through both walls -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open CollarCoordinate

variable {n : ℕ}

structure PrismBicollar (F : CompactPiece n) (M : Region (n+2)) where
  radialCoord : CollarCoordinate M.X
  pageCoord : CollarCoordinate M.X
  ambient : RoundsPair radialCoord pageCoord (Rounding.collarOf M)
  bicollar : (RoundedPrism.prism F).X × Band → M.X
  inj : Injective bicollar
  side : Bool → Set M.X
  closed : ∀ c, IsClosed (side c)
  cover : side false ∪ side true = univ
  meet : side false ∩ side true = range (fun x => bicollar (x, 0))
  left : ∀ x t, bicollar (x, t) ∈ side false ↔ t.val ≤ 0
  right : ∀ x t, bicollar (x, t) ∈ side true ↔ 0 ≤ t.val
  interiorMap : (RoundedPrism.prism F).manifold.inner.domain.X × Band → M.manifold.inner.domain.X
  interior_local : ((RoundedPrism.prism F).manifold.inner.domain.atlas.prod bandAtlas).LocalDiffeo M.manifold.inner.domain.atlas interiorMap
  read : ∀ x t, M.manifold.inner.f (interiorMap (x, t)) = bicollar ((RoundedPrism.prism F).manifold.inner.f x, t)
  radial (x) : PreservesCollar True ((RoundedPrism.radialDepth F).param Band) radialCoord bicollar x
  page (x) : PreservesCollar True ((RoundedPrism.pageDepth F).param Band) pageCoord bicollar x

namespace PrismBicollar
variable {F : CompactPiece n} {M : Region (n+2)} (b : PrismBicollar F M)

lemma preservesCollar (x) :
    PreservesCollar True ((Rounding.collarOf (RoundedPrism.prism F)).param Band)
      (Rounding.collarOf M) b.bicollar x :=
  (RoundedPrism.prism_roundsPair F).param.preservesCollar b.ambient (b.radial x) (b.page x)

def boundaryInclusion := Prod.map (RoundedPrism.prism F).manifold.collar.boundary (id : Band → Band)

lemma isZero_boundaryInclusion (z : (RoundedPrism.prism F).boundary.X × Band) :
    ((Rounding.collarOf (RoundedPrism.prism F)).param Band).IsZero (boundaryInclusion z) :=
  Rounding.collarCoord_zero_boundary ..

lemma hit (z) : b.bicollar (boundaryInclusion z) ∈ range M.manifold.collar.boundary :=
  (Rounding.collarCoord_hit ..).mp ((b.preservesCollar _).zero_iff.mpr (isZero_boundaryInclusion z))

def edge (z) := (b.hit z).choose

def toSeparatingBicollar : SeparatingBicollar (RoundedPrism.prism F) M where
  bicollar := b.bicollar
  cont := continuous_iff_continuousAt.mpr fun x => (b.preservesCollar x).cont
  inj := b.inj
  side := b.side
  closed := b.closed
  cover := b.cover
  meet := b.meet
  left := b.left
  right := b.right
  interiorMap := b.interiorMap
  interior_local := b.interior_local
  hit := b.read
  edge := b.edge
  square z := by
    have c : Continuous (boundaryInclusion (F := F)) :=
      (RoundedPrism.prism F).manifold.collar.isClosedEmbedding_boundary.continuous.prodMap continuous_id
    have h := ((c.prodMap continuous_id).comp continuous_swap).continuousAt (x := ((0 : Half), z))
    filter_upwards [h.eventually ((b.preservesCollar _).rescaling trivial
          (isZero_boundaryInclusion z))]
      with ⟨t, y⟩ e
    rw [← Rounding.collarCoord_set_boundary M.manifold.collar,
      show M.manifold.collar.boundary (b.edge y) = _ from (b.hit y).choose_spec]
    refine Eq.trans ?_ e.symm
    exact congrArg _ (Prod.ext (Rounding.collarCoord_set_boundary
          (RoundedPrism.prism F).manifold.collar y.1 t).symm rfl)

/-- Widths giving square across both full widths. -/
structure Shortening where
  normalScale : CollarRescaling
  collarScale : CollarRescaling
  compatibleCollars : (b.toSeparatingBicollar.shorten normalScale collarScale).CompatibleCollars

lemma shortening [CompactSpace M.boundary.X] (p : CollarRescaling) (hp : p.p 1 < 1) :
    ∃ s : b.Shortening, s.normalScale = p :=
  let ⟨e, h⟩ := b.toSeparatingBicollar.compatible p hp
  ⟨⟨p, e, h⟩, rfl⟩

attribute [local instance] RoundedPrism.shortenedPrism_cornerTori

namespace Shortening
variable {b} (s : b.Shortening) (c : Bool)

abbrev seamRegion := RoundedPrism.shortenedPrism F s.collarScale

abbrev shortened : SeparatingBicollar s.seamRegion (Rounding.shortenCollar M s.collarScale) :=
  b.toSeparatingBicollar.shorten s.normalScale s.collarScale

lemma compatible : s.shortened.CompatibleCollars := s.compatibleCollars

abbrev corner := s.compatible.corner c

abbrev roundedSide := s.compatible.roundedSide c

abbrev seamCollar := (s.corner c).red

abbrev seamCoord : CollarCoordinate (b.side c) := Rounding.collarCoord (s.seamCollar c)

abbrev outerCoord : CollarCoordinate (b.side c) := Rounding.collarCoord (s.corner c).blue

/-- Target boundary compact if M compact. -/
lemma compact [CompactSpace M.X] : CompactSpace (s.roundedSide c).boundary.X :=
  CompactPiece.boundaryCompact (s.roundedSide c).overBoundary (isCompact_iff_compactSpace.mp
      (b.closed c).isCompact)

lemma side :
    RoundsPair (s.seamCoord c) (s.outerCoord c) (Rounding.collarOf (s.roundedSide c)) :=
  (Rounding.round_roundsPair (s.compatible.boundaryCut c) (s.corner c)).swap

lemma preserves_outer_depth {w} (y) :
    PreservesCollar w (s.outerCoord c) (Rounding.collarOf M) Subtype.val y := by
  suffices PreservesCollar w (s.outerCoord c)
      (Rounding.collarOf (Rounding.shortenCollar M s.collarScale)) Subtype.val y from
    this.trans (Rounding.collarCoord_collarChange M.manifold.collar s.collarScale _)
  by_cases h : (s.outerCoord c).IsZero y
  · obtain ⟨z, rfl⟩ := (Rounding.collarCoord_hit ..).mp h
    exact Rounding.collarCoord_preservesCollar _ _ continuous_subtype_val.continuousAt
      (Eventually.of_forall
      fun _ => ⟨_, s.compatible.outerCollar_eq c _ 0, s.compatible.outerCollar_eq c _ _⟩)
  refine .away continuous_subtype_val.continuousAt h (fun a => h ?_)
  obtain ⟨z, e⟩ := (Rounding.collarCoord_hit ..).mp a
  let x : s.shortened.boundarySide c :=
    ⟨z, show (Rounding.shortenCollar M s.collarScale).manifold.collar.boundary z ∈
        b.side c from e.symm ▸ y.prop⟩
  exact (Rounding.collarCoord_hit ..).mpr ⟨x, Subtype.ext
      ((s.compatible.outerCollar_eq c x 0).trans e)⟩

def scaledHeight := Rounding.toward c ∘ s.normalScale.half

lemma via (x t) :
    ((s.seamCollar c).map (x, t)).val = b.bicollar (x, s.scaledHeight c t) :=
  (s.compatible.seamCollar_eq c x t).trans (congrArg b.bicollar
      (Prod.ext rfl (Rounding.reparam_toward ..)))

lemma scaledHeight_cont : Continuous (s.scaledHeight c) := by
  have h : Continuous (Rounding.toward c) := by
    cases c
    · exact Band.closed_neg.continuous
    exact Band.closed_pos.continuous
  exact h.comp s.normalScale.isOpenEmbedding_half.continuous

lemma zero : s.scaledHeight c 0 = 0 := by
  rw [scaledHeight, comp_apply, s.normalScale.half_zero, Rounding.toward_zero]

lemma foot (x) :
    ((s.seamCollar c).boundary x).val = b.bicollar (x, 0) := by
  exact (s.via c x 0).trans (congrArg b.bicollar (Prod.ext rfl (s.zero c)))

open Gluing.OctantChart

abbrev tripleChart := s.compatible.tripleChart c

lemma tripleChart_seamCoord (z) :
    AgreeNearZero ((s.seamCoord c).depth ∘ (s.tripleChart c).base) (fun x => x.2.1) z :=
  AgreeNearZero.ofEq (Eventually.of_forall fun _ => Rounding.collarCoord_at ..)

def chartCoords (z : (RoundedPrism.cornerTori F).X × Octant) :=
  (RoundedPrism.cornerChart F (z.1, z.2.2), s.scaledHeight c z.2.1)

lemma chartCoords_cont : Continuous (s.chartCoords c) :=
  ((Rounding.cornerCoordsOpen (RoundedPrism.prismCorner F)).continuous.comp
    (continuous_fst.prodMk continuous_snd.snd)).prodMk
      ((s.scaledHeight_cont c).comp continuous_snd.fst)

lemma tripleChart_read :
    Subtype.val ∘ (s.tripleChart c).base = b.bicollar ∘ s.chartCoords c :=
  funext fun _ => s.via c _ _

lemma tripleChart_radialCoord (z) :
    AgreeNearZero (b.radialCoord.depth ∘ Subtype.val ∘ (s.tripleChart c).base)
      (fun x => x.2.2.1) z := by
  rw [tripleChart_read]
  exact ((b.radial _).agreesNearZero.comp (s.chartCoords_cont c).continuousAt).trans
    (AgreeNearZero.ofEq (Eventually.of_forall fun _ => RoundedPrism.cornerChart_radial ..))

lemma tripleChart_pageCoord (z) :
    AgreeNearZero (b.pageCoord.depth ∘ Subtype.val ∘ (s.tripleChart c).base)
      (fun x => x.2.2.2) z := by
  rw [tripleChart_read]
  exact ((b.page _).agreesNearZero.comp (s.chartCoords_cont c).continuousAt).trans
    (AgreeNearZero.ofEq (Eventually.of_forall fun _ => RoundedPrism.cornerChart_page ..))

lemma tripleChart_fit (y) (a : (s.seamCoord c).IsZero y) (h : b.radialCoord.IsZero y.val)
    (v : b.pageCoord.IsZero y.val) :
    ∃ x, (s.tripleChart c).base (x, 0, 0, 0) = y := by
  obtain ⟨x, rfl⟩ := (Rounding.collarCoord_hit ..).mp a
  erw [s.foot] at h v
  obtain ⟨z, rfl⟩ :=
    RoundedPrism.exists_cornerCoords F x ((b.radial _).zero_iff.mp h) ((b.page _).zero_iff.mp v)
  exact ⟨z, rfl⟩

end Shortening
end PrismBicollar

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open CollarCoordinate

attribute [local instance] RoundedPrism.trayDoubleCompact RoundedPrism.shortenedPrism_cornerTori

variable {n : ℕ} {F : CompactPiece n} {M : Region (n+2)}
  {b : PrismBicollar F M}

structure PrismParametrization (s : b.Shortening) (c : Bool) (U : CompactPiece (n+1)) where
  point : (RoundedPrism.prism U).X ≃ₜ b.side c
  core : (RoundedPrism.prism U).manifold.inner.domain.X → M.manifold.inner.domain.X
  read : ∀ x, M.manifold.inner.f (core x) = (point ((RoundedPrism.prism U).manifold.inner.f x)).val
  loc : (RoundedPrism.prism U).manifold.inner.domain.atlas.LocalDiffeo M.manifold.inner.domain.atlas core
  fixedSet : Set (RoundedPrism.prism U).X
  closed : IsClosed fixedSet
  page (x) : PreservesCollar (x ∈ fixedSet) (RoundedPrism.pageDepth U) b.pageCoord (Subtype.val ∘ point) x
  horizontal (x) : ¬ (s.seamCoord c).IsZero (point x) →
    PreservesCollar (x ∈ fixedSet) (RoundedPrism.radialDepth U) b.radialCoord (Subtype.val ∘ point) x
  preserves_seam_depth (x) : ¬ b.radialCoord.IsZero (point x).val →
    PreservesCollar (x ∈ fixedSet) (RoundedPrism.radialDepth U) (s.seamCoord c) point x
  triple (x) : (s.seamCoord c).IsZero (point x) → b.radialCoord.IsZero (point x).val →
    x ∉ fixedSet ∧ ∀ᶠ z in 𝓝 x,
      (RoundedPrism.radialDepth U).depth z = height ((s.seamCoord c).depth (point z)) (b.radialCoord.depth (point z).val)

namespace PrismParametrization
variable {U : CompactPiece (n+1)} {c : Bool} {s : b.Shortening} (p : PrismParametrization s c U)

def comparison : RoundingComparison (RoundedPrism.prism U) (s.roundedSide c) M where
  f := p.point
  i := Subtype.val
  inj := Subtype.val_injective
  radialCoord := RoundedPrism.radialDepth U
  pageCoord := RoundedPrism.pageDepth U
  seamCoord := s.seamCoord c
  outerCoord := s.outerCoord c
  horizontalCoord := b.radialCoord
  verticalCoord := b.pageCoord
  fixedSet := p.fixedSet
  closed := p.closed
  prism := RoundedPrism.prism_roundsPair U
  side := s.side c
  ambient := b.ambient
  include_outer := s.preserves_outer_depth c
  page := p.page
  horizontal := p.horizontal
  preserves_seam_depth := p.preserves_seam_depth
  tripleCorner := p.triple

lemma adaptedChart : p.comparison.AdaptedChart (s.tripleChart c) :=
  ⟨s.tripleChart_seamCoord c, s.tripleChart_radialCoord c, s.tripleChart_pageCoord c,
      fun y h => s.tripleChart_fit c y h.1 h.2.1 h.2.2⟩

theorem exists_change [CompactSpace M.X] :
    ∃ f : CollaredEquiv (RoundedPrism.prism U).overBoundary (s.roundedSide c).overBoundary,
      ∀ x ∈ p.fixedSet, x ∈ range (RoundedPrism.prism U).manifold.collar.boundary → f.homeomorph x =
        p.point x := by
  have h :
      ∀ x, p.point ((RoundedPrism.prism U).manifold.inner.f x) ∈
        range (s.roundedSide c).manifold.inner.f := by
    intro x
    rw [(s.roundedSide c).manifold.mem_inner_iff]
    exact mt (p.comparison.both _).mp ((RoundedPrism.prism U).manifold.inner_not_boundary x)
  choose g hg using h
  have := s.compact c
  refine p.adaptedChart.change_piece g hg ?_
  intro x
  apply SmoothStructure.cancel_left (M.manifold.inner.domain.atlas.localDiffeoAt_inclusion
      (b.toSeparatingBicollar.openCut c) _)
    Subtype.val_injective
  erw [show Subtype.val ∘ g = p.core from funext fun x =>
    M.manifold.inner.open_emb.injective
      ((congrArg Subtype.val (hg x)).trans (p.read x).symm)]
  exact p.loc _

def roundedEquiv [CompactSpace M.X] :
    CollaredEquiv (RoundedPrism.prism U).overBoundary (s.roundedSide c).overBoundary :=
  p.exists_change.choose

lemma roundedEquiv_read [CompactSpace M.X] (x) (h : x ∈ p.fixedSet)
    (r : x ∈ range (RoundedPrism.prism U).manifold.collar.boundary) :
    p.roundedEquiv.homeomorph x = p.point x :=
  p.exists_change.choose_spec x h r

end PrismParametrization

end

end OAI.Geometry.Manifold.Collars
