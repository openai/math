import OAI.Geometry.ExoticSphere.BoundaryFraming

/-!
# Capping the framed exterior

The boundary framing identifies the four boundary components of the exterior with copies
of the three-torus. Gluing a copy of T² × D² to each component gives the closed smooth
four-manifold `CappedManifold`. The cap interiors provide four disjoint neighborhoods
of framed tori.
-/

namespace OAI.Geometry.ExoticSphere

open Set Function _root_.Topology _root_.Manifold
open Manifold.Gluing Manifold.Surface Manifold.TorusGluing Manifold.TorusModel
open _root_.OAI.Geometry.ExoticSphere.Lattice (vertical horizontal)
open Lattice.CollarWidth (thickness)
open Bars.Attachment (BarAttachment)
open BoundaryFraming BoundaryFraming.AlternatingStrips
open scoped ContDiff

noncomputable section

set_option synthInstance.maxSize 8192

variable {Y M Y' K W X : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y} {D : S.Smooth Z}
  [TopologicalSpace M] [TopologicalSpace Y'] {P : Lattice.Surgery.HandleAttachment D M Y'}
  [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace X]

namespace CapGluing

abbrev Cap := Torus × closedUnitDisk

abbrev CapSpace := Quad Cap

abbrev capBody : CollaredManifold Cap threeTorus :=
  thickness.collaredDisk.prodLeft smoothTorus

def caps : CollaredManifold CapSpace boundaryTori :=
  capBody.sum (capBody.sum (capBody.sum capBody))

variable (F : BarAttachment P W K)

/-- Reparametrize the boundary collar of the exterior by the four standard three-tori. -/
def framedExterior : CollaredManifold W boundaryTori :=
  F.exterior.transfer (boundaryFraming F).symm (Homeomorph.refl W)

lemma exterior_equiv :
    F.exterior.PreservesCollar (framedExterior F) (boundaryFraming F).symm (Homeomorph.refl W) :=
  CollaredManifold.transfer_preservesCollar ..

theorem framedExterior_collar (x : Quad ThreeTorus) (t : Half) :
    (framedExterior F).collar.map (x, t) = F.exterior.collar.map (boundaryFraming F x, t) :=
  (exterior_equiv F).symm.map_collar ..

/-- A gluing of the exterior and caps along their parametrized boundary collars. -/
abbrev Presentation (F : BarAttachment P W K) (X : Type) [TopologicalSpace X] :=
  CollarGluing (framedExterior F).collar caps.collar X

namespace Presentation

variable {F} (T : Presentation F X)

/-- The smooth structure obtained by extending the two interior atlases across the collars. -/
def atlas : SmoothStructure X 4 :=
  (framedExterior F).gluedAtlas caps T.pushout

lemma compatible_atlas : T.Smooth T.atlas :=
  T.smooth_gluedAtlas

@[implicit_reducible]
def charts : ChartedSpace CornerSpace₄ X :=
  SmoothStructure.remodeled I₄ finrank_E₄ T.atlas

lemma manifold :
    letI := T.charts
    IsManifold I₄ ∞ X :=
  SmoothStructure.remodeled_manifold I₄ finrank_E₄ T.atlas

lemma isLocalDiffeomorph_id :
    letI := T.charts
    IsLocalDiffeomorph T.atlas.I I₄ ∞ (id (α := X)) :=
  SmoothStructure.localDiffeo_changeModel I₄ finrank_E₄ T.atlas

include T

lemma compact [CompactSpace W] : CompactSpace X :=
  T.pushout.compact

lemma secondCountable [CompactSpace W] : SecondCountableTopology X := by
  let _ := T.compact
  exact T.atlas.secondCountable

end Presentation
end CapGluing

/-- The four-manifold formed by attaching the four caps to the framed exterior. -/
abbrev CappedManifold : Type :=
  ((CapGluing.framedExterior Bars.Exterior.attachment).collar.span CapGluing.caps.collar).Pushout

/-- The canonical inclusion maps of the exterior and the caps in `CappedManifold`. -/
def capGluing : CapGluing.Presentation Bars.Exterior.attachment CappedManifold :=
  CollarGluing.canonical (CapGluing.framedExterior Bars.Exterior.attachment) CapGluing.caps

instance : ChartedSpace CornerSpace₄ CappedManifold := capGluing.charts

instance : IsManifold I₄ ∞ CappedManifold := capGluing.manifold

instance : SecondCountableTopology CappedManifold :=
  CapGluing.Presentation.secondCountable capGluing

instance t2Space_cappedManifold : T2Space CappedManifold := by infer_instance

instance compactSpace_cappedManifold : CompactSpace CappedManifold := by infer_instance

/-! ## Framed tori in the cap interiors -/

namespace CapGluing
namespace TubeEmbedding

open OpenPartialHomeomorph (univUnitBall)

/-- The complex normal plane parametrizes the open unit disk. -/
def toOpenDisc (x : ℂ) : thickness.collaredDisk.inner.domain.X := by
  refine (show thickness.oneSidedRegion.inside from ⟨univUnitBall x, ?_⟩)
  change univUnitBall x ∈ closedUnitDisk \ range (fun t => thickness.inward (t, 0))
  exact thickness.disk_diff_rim.symm ▸ univUnitBall.map_source (mem_univ x)

lemma isLocalDiffeomorph_toOpenDisc :
    planeStructure.LocalDiffeo thickness.collaredDisk.inner.domain.atlas toOpenDisc := by
  intro x
  apply SmoothStructure.cancel_left
    (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure)
      thickness.oneSidedRegion.inside _)
    Subtype.val_injective
  let f : planeStructure.PartialDiffeo planeStructure :=
    { __ := univUnitBall
      contMDiffOn_toFun :=
        (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)).contDiffOn.contMDiffOn
      contMDiffOn_invFun :=
        (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (E := ℂ)).contMDiffOn }
  exact SmoothStructure.localDiffeoAt_of_partial f (mem_univ _)

def intoCap : Tube → capBody.inner.domain.X :=
  Prod.map id toOpenDisc

lemma intoCap_injective : Injective intoCap :=
  injective_id.prodMap (fun x y h => by
    apply OpenPartialHomeomorph.injOn (univUnitBall (E := ℂ)) (mem_univ x) (mem_univ y)
    exact congrArg (Subtype.val ∘ thickness.collaredDisk.inner.f) h)

lemma isLocalDiffeomorph_intoCap :
    (torusAtlas.prod planeStructure).LocalDiffeo capBody.inner.domain.atlas intoCap :=
  SmoothStructure.LocalDiffeo.prod torusAtlas.id_local isLocalDiffeomorph_toOpenDisc

lemma component_injective {X : Type} (i : Fin 4) : Injective (componentInclusion (X := X) i) := by
  fin_cases i
  · exact Sum.inl_injective
  · exact Sum.inr_injective.comp Sum.inl_injective
  · exact Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  · exact Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)

lemma component_ne {X : Type} {i j : Fin 4} (h : i ≠ j) (x y : X) :
    componentInclusion i x ≠ componentInclusion j y := by
  fin_cases i <;> fin_cases j <;> simp_all [componentInclusion]

lemma interiorMap_component (i : Fin 4) (u : capBody.inner.domain.X) :
    caps.inner.f (componentInclusion i u) = componentInclusion i (capBody.inner.f u) := by
  fin_cases i <;> rfl

lemma isLocalDiffeomorph_component (i : Fin 4) :
    capBody.inner.domain.atlas.LocalDiffeo caps.inner.domain.atlas (componentInclusion i) := by
  let P := capBody.inner.domain.atlas
  let Q := P.sum P
  let L := P.sum Q
  fin_cases i
  · exact SmoothStructure.localDiffeo_inl P L
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl P Q)
      (SmoothStructure.localDiffeo_inr P L)
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl P P)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr P Q)
        (SmoothStructure.localDiffeo_inr P L))
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr P P)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr P Q)
        (SmoothStructure.localDiffeo_inr P L))

end TubeEmbedding

namespace Presentation

open TubeEmbedding

variable {F : BarAttachment P W K} (T : Presentation F X)

/-- The product coordinates in the interior of the `i`-th cap. -/
def tubeMap (i : Fin 4) : Tube → X :=
  (T.j ∘ caps.inner.f) ∘ (componentInclusion i ∘ intoCap)

lemma isLocalDiffeomorph_tubeMap (i : Fin 4) :
    (torusAtlas.prod planeStructure).LocalDiffeo T.atlas (T.tubeMap i) :=
  SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.comp isLocalDiffeomorph_intoCap (isLocalDiffeomorph_component i))
    T.compatible_atlas.blue

lemma isOpenEmbedding_tubeMap (i : Fin 4) : IsOpenEmbedding (T.tubeMap i) :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding (T.isLocalDiffeomorph_tubeMap i)
    ((T.pushout.closed_right.injective.comp caps.inner.open_emb.injective).comp
      ((component_injective i).comp intoCap_injective))

def markedTubes :
    letI := T.charts
    MarkedTubes X := by
  letI := T.charts
  refine
    { tube := fun i =>
        { embedding := T.tubeMap i
          isOpenEmbedding := T.isOpenEmbedding_tubeMap i
          isLocalDiffeomorph := (show IsLocalDiffeomorph I₄ I₄ ∞ (id ∘ T.tubeMap i) from ?_) }
      pairwiseDisjoint := ?_ }
  · intro x
    exact IsLocalDiffeomorphAt.comp _ _ (T.isLocalDiffeomorph_tubeMap i x)
      (T.isLocalDiffeomorph_id (T.tubeMap i x))
  · intro i j h
    apply disjoint_left.mpr
    rintro x ⟨u, rfl⟩ ⟨w, k⟩
    exact component_ne h (intoCap u) (intoCap w)
      (caps.inner.open_emb.injective (T.pushout.closed_right.injective k.symm))

lemma markedTubes_apply (i : Fin 4) (x : Tube) :
    letI := T.charts
    (T.markedTubes.tube i).embedding x =
      T.j (componentInclusion i (x.1, thickness.collaredDisk.inner.f (toOpenDisc x.2))) := by
  let := T.charts
  exact congrArg T.j (interiorMap_component i (intoCap x))

end Presentation
end CapGluing

/-- Four disjoint tube charts, one around the core torus of each cap. -/
def capTubes : MarkedTubes CappedManifold := capGluing.markedTubes

/-- The `i`-th tube contains `a i` oppositely oriented pairs of parallel tori. -/
def parallelCapTori (a : Fin 4 → ℕ) : TorusConfiguration CappedManifold :=
  capTubes.parallelPairs a

end

end OAI.Geometry.ExoticSphere
