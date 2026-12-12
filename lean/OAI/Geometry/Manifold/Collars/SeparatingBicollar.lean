import OAI.Geometry.Manifold.Collars.CollarCoordinate
import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms

/-!
A separating bicollar that respects the boundary collar near the rim cuts a manifold into two pieces
with corners.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

open Gluing.TransverseCut Gluing.SeparatingHypersurface

variable {n : ℕ}

structure SeparatingBicollar (N : Region n) (M : Region (n+1)) where
  bicollar : N.X × Band → M.X
  cont : Continuous bicollar
  inj : Injective bicollar
  side : Bool → Set M.X
  closed : ∀ c, IsClosed (side c)
  cover : side false ∪ side true = univ
  meet : side false ∩ side true = range (fun x => bicollar (x, 0))
  left : ∀ x t, bicollar (x, t) ∈ side false ↔ t.val ≤ 0
  right : ∀ x t, bicollar (x, t) ∈ side true ↔ 0 ≤ t.val
  interiorMap : N.manifold.inner.domain.X × Band → M.manifold.inner.domain.X
  interior_local : (N.manifold.inner.domain.atlas.prod bandAtlas).LocalDiffeo M.manifold.inner.domain.atlas interiorMap
  hit : ∀ x t, M.manifold.inner.f (interiorMap (x, t)) = bicollar (N.manifold.inner.f x, t)
  edge : N.boundary.X × Band → M.boundary.X
  square : ∀ z : N.boundary.X × Band, ∀ᶠ w in 𝓝 ((0 : Half), z),
    bicollar (N.manifold.collar.map (w.2.1, w.1), w.2.2) =
      M.manifold.collar.map (edge w.2, w.1)

namespace SeparatingBicollar
variable {N : Region n} {M : Region (n+1)} (k : SeparatingBicollar N M)

lemma map_boundary (x t) :
    k.bicollar (N.manifold.collar.boundary x, t) = M.manifold.collar.boundary (k.edge (x, t)) :=
  (k.square (x, t)).self_of_nhds

lemma edgeInj : Injective k.edge := by
  rintro ⟨x, t⟩ ⟨y, s⟩ h
  have g := congrArg M.manifold.collar.boundary h
  rw [← k.map_boundary, ← k.map_boundary] at g
  obtain ⟨e, rfl⟩ := Prod.mk.inj (k.inj g)
  exact Prod.ext (N.manifold.collar.isClosedEmbedding_boundary.injective e) rfl

def CompatibleCollars : Prop := ∀ x t y h,
  k.bicollar (x, t) = M.manifold.collar.map (y, h) ↔
    ∃ z, y = k.edge (z, t) ∧ N.manifold.collar.map (z, h) = x

namespace CompatibleCollars
variable {k} (g : k.CompatibleCollars)
include g

lemma across (z t h) :
    k.bicollar (N.manifold.collar.map (z, h), t) = M.manifold.collar.map (k.edge (z, t), h) :=
  (g ..).mpr ⟨z, rfl, rfl⟩

lemma edge_lift (z t h) :
    M.manifold.innerCollar (k.edge (z, t), h) = k.interiorMap (N.manifold.innerCollar (z, h),
        t) := by
  apply M.manifold.inner.open_emb.injective
  rw [k.hit, N.manifold.map_innerCollar, M.manifold.map_innerCollar]
  exact (g.across ..).symm

lemma edgeProd : ((N.boundary.atlas.prod bandAtlas).prod unitIntervalAtlas).LocalDiffeo
    (M.boundary.atlas.prod unitIntervalAtlas) (Prod.map k.edge id) := by
  intro x
  apply SmoothStructure.cancel_left (M.manifold.innerCollar_local _)
    (fun _ _ h => M.manifold.collar.inner_emb.injective (by rw [← M.manifold.map_innerCollar, ← M.manifold.map_innerCollar, h]))
  rw [show M.manifold.innerCollar ∘ Prod.map k.edge id =
    (k.interiorMap ∘ Prod.map N.manifold.innerCollar id) ∘ SmoothStructure.swapLast N.boundary.atlas bandAtlas unitIntervalAtlas
    from funext fun _ => g.edge_lift ..]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.swapLast ..).isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod N.manifold.innerCollar_local bandAtlas.id_local) k.interior_local) x

lemma edgeLoc : (N.boundary.atlas.prod bandAtlas).LocalDiffeo M.boundary.atlas k.edge := by
  intro x
  let h : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
  refine Skein.FramedFamily.localDiffeoAt_slice (A := openUnitInterval)
    (B := N.boundary.prod openBand)
    (C := M.boundary) (p := h) (f := fun y => k.edge y.2) ?_
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm ..).isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.comp g.edgeProd (SmoothStructure.prodComm ..).isLocalDiffeomorph) _

lemma edgeOpen : IsOpenEmbedding k.edge :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding g.edgeLoc k.edgeInj

omit g in
lemma via {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} (p : Z → X) (hp : Continuous p)
    (h : IsOpenMap (f ∘ p)) (z : Z) :
    𝓝 (f (p z)) ≤ (𝓝 (p z)).map f := by
  refine le_trans (h.nhds_le z) ?_
  rw [← map_map]
  exact map_mono hp.continuousAt

lemma bicollarOpen : IsOpenEmbedding k.bicollar := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap k.cont k.inj
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨x, t⟩
  rcases N.manifold.inner_or_boundary x with ⟨x,rfl⟩|⟨x,rfl⟩
  · refine via (Prod.map N.manifold.inner.f id)
      (N.manifold.inner.open_emb.continuous.prodMap continuous_id) ?_ (x, t)
    rw [show k.bicollar ∘ Prod.map N.manifold.inner.f id = M.manifold.inner.f ∘ k.interiorMap
      from funext fun _ => (k.hit ..).symm]
    exact M.manifold.inner.open_emb.isOpenMap.comp (IsLocalDiffeomorph.isOpenMap k.interior_local)
  let p : (N.boundary.X × Band) × Half → N.X × Band := fun z =>
    (N.manifold.collar.map (z.1.1, z.2), z.1.2)
  refine via p ((N.manifold.collar.emb.continuous.comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd) ?_ ((x, t), 0)
  rw [show k.bicollar ∘ p = M.manifold.collar.map ∘ Prod.map k.edge id
    from funext fun _ => g.across ..]
  exact M.manifold.collar.emb.isOpenMap.comp (g.edgeOpen.prodMap .id).isOpenMap

lemma persists (y c u v)
    (h : M.manifold.collar.map (y, u) ∈ k.side c) : M.manifold.collar.map (y, v) ∈ k.side c := by
  have pc : IsPreconnected (range fun w => M.manifold.collar.map (y, w)) := by
    have : PreconnectedSpace Half := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
    exact isPreconnected_range (M.manifold.collar.emb.continuous.comp
      (continuous_const.prodMk continuous_id))
  by_contra j
  have cov : univ ⊆ k.side c ∪ k.side (!c) := by
    cases c
    · exact k.cover.ge
    rw [union_comm]; exact k.cover.ge
  obtain ⟨_, ⟨w, rfl⟩, b⟩ := isPreconnected_closed_iff.mp pc _ _
    (k.closed c) (k.closed (!c)) (Subset.trans (subset_univ _) cov)
    ⟨_, mem_range_self u, h⟩ ⟨_, mem_range_self v, (cov (mem_univ _)).resolve_left j⟩
  rw [show k.side c ∩ k.side (!c) = k.side false ∩ k.side true from
    by cases c; rfl; exact inter_comm .., k.meet] at b
  obtain ⟨x, hx⟩ := b
  obtain ⟨z, rfl, -⟩ := (g ..).mp hx
  apply j
  rw [← g.across]
  cases c
  · exact (k.left ..).mpr le_rfl
  exact (k.right ..).mpr le_rfl

def boundarySplitting : SeparatingHypersurface.Partition N.boundary M.boundary.atlas where
  left := M.manifold.collar.boundary ⁻¹' k.side false
  right := M.manifold.collar.boundary ⁻¹' k.side true
  closed_left := (k.closed _).preimage M.manifold.collar.isClosedEmbedding_boundary.continuous
  closed_right := (k.closed _).preimage M.manifold.collar.isClosedEmbedding_boundary.continuous
  cover := by rw [← preimage_union,k.cover,preimage_univ]
  tube := k.edge
  open_tube := g.edgeOpen
  tube_local := g.edgeLoc
  meets := by
    rw [← preimage_inter, k.meet]
    ext y
    constructor
    · rintro ⟨x, h⟩
      obtain ⟨z, rfl, -⟩ := (g x 0 y 0).mp h
      exact mem_range_self z
    rintro ⟨z, rfl⟩
    exact ⟨_, k.map_boundary z 0⟩
  neg z t := by rw [mem_preimage,← k.map_boundary,k.left]
  pos z t := by rw [mem_preimage,← k.map_boundary,k.right]

def collarGluing :
    TransverseCut.Partition M.manifold N.manifold g.boundarySplitting.leftManifold
      g.boundarySplitting.rightManifold where
  left := k.side false
  right := k.side true
  closed_left := k.closed false
  closed_right := k.closed true
  cover := k.cover
  boundaryGluing := g.boundarySplitting.gluing
  smooth_boundary := g.boundarySplitting.smooth
  tube := k.bicollar
  tube_open := g.bicollarOpen
  joint := k.meet
  tube_left := k.left
  tube_right := k.right
  west y v := by
    rw [show range g.boundarySplitting.gluing.i = g.boundarySplitting.left from Subtype.range_coe]
    exact ⟨g.persists y false v 0, g.persists y false 0 v⟩
  east y v := by
    rw [show range g.boundarySplitting.gluing.j = g.boundarySplitting.right from Subtype.range_coe]
    exact ⟨g.persists y true v 0, g.persists y true 0 v⟩
  overlap_iff x t y h := by
    simp only [g.boundarySplitting.gluing_tube]
    exact g x t y h
  innerTube := k.interiorMap
  innerTube_local := k.interior_local
  map_innerTube := k.hit

end CompatibleCollars
end SeparatingBicollar

end

end OAI.Geometry.Manifold.Collars

/-! ## Cut after collar shortening -/

namespace OAI.Geometry.Manifold.Collars.SeparatingBicollar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

variable {n : ℕ} {N : Region n} {M : Region (n+1)}
  (k : SeparatingBicollar N M)

def shorten (p e : CollarRescaling) :
    SeparatingBicollar (Rounding.shortenCollar N e) (Rounding.shortenCollar M e) where
  bicollar := k.bicollar ∘ Prod.map id p.band
  cont := k.cont.comp (continuous_id.prodMap
    (IsLocalDiffeomorph.contMDiff p.band_local).continuous)
  inj := k.inj.comp (injective_id.prodMap (Rounding.collarReparam_strict p).injective)
  side := k.side
  closed := k.closed
  cover := k.cover
  meet := by
    rw [k.meet]
    exact congrArg _ (funext fun x => congrArg _ (Prod.ext rfl
          (Rounding.collarReparam_zero p).symm))
  left x t := (k.left x (p.band t)).trans
    (show p.band t ≤ 0 ↔ t ≤ 0 by
      simpa only [Rounding.collarReparam_zero] using
        ((Rounding.collarReparam_strict p).le_iff_le (a := t) (b := 0)))
  right x t := (k.right x (p.band t)).trans
    (show 0 ≤ p.band t ↔ 0 ≤ t by
      simpa only [Rounding.collarReparam_zero] using
        ((Rounding.collarReparam_strict p).le_iff_le (a := 0) (b := t)))
  interiorMap := k.interiorMap ∘ Prod.map id p.band
  interior_local := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
    N.manifold.inner.domain.atlas.id_local p.band_local) k.interior_local
  hit x t := k.hit x (p.band t)
  edge := k.edge ∘ Prod.map id p.band
  square z := by
    have h := (e.isOpenEmbedding_half.continuous.prodMap
      ((continuous_id (X := N.boundary.X)).prodMap
        (IsLocalDiffeomorph.contMDiff p.band_local).continuous)).continuousAt
        (x := ((0 : Half), z))
    have l := k.square (z.1, p.band z.2)
    rw [← e.half_zero] at l
    exact h.eventually l

def CollarsMeet (p : Half × (N.X × Band) × M.boundary.X) : Prop :=
  k.bicollar p.2.1 = M.manifold.collar.map (p.2.2, p.1) →
    ∃ z, p.2.2 = k.edge (z, p.2.1.2) ∧ N.manifold.collar.map (z, p.1) = p.2.1.1

lemma collarsMeet_boundary (z t y) :
    ∀ᶠ p in 𝓝 (0, (N.manifold.collar.boundary z, t), y), k.CollarsMeet p := by
  let f := Prod.map (id : Half → Half) (Prod.map
    (Prod.map N.manifold.collar.map (id : Band → Band)) (id : M.boundary.X → M.boundary.X))
  have h : IsOpenMap f :=
    (IsOpenEmbedding.id.prodMap
      ((N.manifold.collar.emb.prodMap .id).prodMap .id)).isOpenMap
  apply h.nhds_le (0, ((z, 0), t), y)
  have g : Tendsto (fun p => (p.2.1.1.2, p.2.1.1.1, p.2.1.2))
      (𝓝 ((0 : Half), ((z, (0 : Half)), t), y)) (𝓝 (0, z, t)) :=
    (continuous_snd.fst.fst.snd.prodMk
      (continuous_snd.fst.fst.fst.prodMk continuous_snd.fst.snd)).continuousAt
  change ∀ᶠ p in 𝓝 (0, ((z, 0), t), y), k.CollarsMeet (f p)
  filter_upwards [g.eventually (k.square (z, t))] with ⟨a, ⟨⟨z, b⟩, t⟩, y⟩ hs eq
  obtain ⟨hy, he⟩ := Prod.mk.inj
    (M.manifold.collar.emb.injective (eq.symm.trans hs))
  obtain rfl : a = b := he
  exact ⟨z, hy, rfl⟩

lemma collarsMeet (x t y) : ∀ᶠ p in 𝓝 (0, (x, t), y), k.CollarsMeet p := by
  rcases N.manifold.inner_or_boundary x with ⟨x,rfl⟩|⟨x,rfl⟩
  · have c : IsClosed {p : Half × (N.X × Band) × M.boundary.X |
        k.bicollar p.2.1 = M.manifold.collar.map (p.2.2, p.1)} :=
      isClosed_eq (k.cont.comp continuous_snd.fst)
        (M.manifold.collar.emb.continuous.comp (continuous_snd.snd.prodMk continuous_fst))
    have u : k.bicollar (N.manifold.inner.f x, t) ≠ M.manifold.collar.boundary y := by
      rw [← k.hit]; exact fun h => M.manifold.inner_not_boundary _ ⟨_, h.symm⟩
    filter_upwards [c.isOpen_compl.mem_nhds (x := (0, (N.manifold.inner.f x, t), y)) u]
    intro p hp h
    exact (hp h).elim
  exact k.collarsMeet_boundary ..

variable [CompactSpace N.X] [CompactSpace M.boundary.X]

theorem compatible (p : CollarRescaling) (hp : p.p 1 < 1) :
    ∃ e, (k.shorten p e).CompatibleCollars := by
  have : CompactSpace N.boundary.X := CompactPiece.boundaryCompact N.overBoundary inferInstance
  obtain ⟨K, hK, l⟩ := Rounding.collarReparam_compact p hp
  have a : ∀ᶠ h in 𝓝 0, ∀ z ∈ univ ×ˢ K,
      k.bicollar (N.manifold.collar.map (z.1, h), z.2) =
        M.manifold.collar.map (k.edge z, h) :=
    (isCompact_univ.prod hK).eventually_forall_of_forall_eventually
      (fun z _ => k.square z)
  have b : ∀ᶠ h in 𝓝 0, ∀ z ∈ (univ ×ˢ K) ×ˢ univ, k.CollarsMeet (h, z) :=
    ((isCompact_univ.prod hK).prod isCompact_univ).eventually_forall_of_forall_eventually
      (fun z _ => k.collarsMeet ..)
  obtain ⟨e, w⟩ := CollarRescaling.exists_range_subset (a.and b)
  refine ⟨e, fun x t y h => ⟨?_, ?_⟩⟩
  · exact (w h).2 ((x, p.band t), y)
      ⟨⟨trivial, l (mem_range_self t)⟩, trivial⟩
  rintro ⟨z, rfl, rfl⟩
  exact (w h).1 (z, p.band t) ⟨trivial, l (mem_range_self t)⟩

end

end OAI.Geometry.Manifold.Collars.SeparatingBicollar

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

def Rounding.toward (c : Bool) : Half → Band := cond c Band.pos Band.neg

lemma Rounding.toward_zero (c) : Rounding.toward c 0 = 0 := by
  cases c
  · exact Band.neg_zero
  rfl

lemma Rounding.reparam_toward (p : CollarRescaling) (c t) :
    p.band (Rounding.toward c t) = Rounding.toward c (p.half t) := by
  cases c
  · exact p.band_neg t
  exact p.band_pos t

variable {n : ℕ} {N : Region n} {M : Region (n+1)}

namespace SeparatingBicollar

def boundarySide (k : SeparatingBicollar N M) (c : Bool) : Set M.boundary.X :=
  M.manifold.collar.boundary ⁻¹' k.side c

/-- Exterior-truncated interior of a piece. -/
def openCut (k : SeparatingBicollar N M) (c : Bool) :
    TopologicalSpace.Opens M.manifold.inner.domain.X :=
  ⟨M.manifold.inner.f ⁻¹' (k.side (!c))ᶜ,
    (k.closed _).isOpen_compl.preimage M.manifold.inner.open_emb.continuous⟩

lemma within (k : SeparatingBicollar N M) (c : Bool) (x : k.openCut c) :
    M.manifold.inner.f x.val ∈ k.side c := by
  have h := k.cover.ge (mem_univ (M.manifold.inner.f x.val))
  cases c
  · exact h.resolve_right x.prop
  exact h.resolve_left x.prop

namespace CompatibleCollars

variable {k : SeparatingBicollar N M} (g : k.CompatibleCollars)

def outerBody : (c : Bool) → CollaredManifold (k.boundarySide c) N.boundary
  | false => g.boundarySplitting.leftManifold
  | true => g.boundarySplitting.rightManifold

def outerFace (c : Bool) : RegionOver N.boundary :=
  { X := k.boundarySide c, manifold := g.outerBody c }

lemma outerFace_read (c z t) :
    ((g.outerFace c).manifold.collar.map (z, t)).val = k.edge (z, Rounding.toward c t) := by
  cases c <;> rfl

def initialCorner : (c : Bool) → Corner (k.side c) N.manifold (g.outerFace c).manifold
  | false => g.collarGluing.corner
  | true => g.collarGluing.rev.corner

def corner (c : Bool) : Corner (k.side c) N.manifold (g.outerFace c).manifold where
  toCornerCollars := (g.initialCorner c).toCornerCollars
  inner := {
    domain := M.manifold.inner.domain.restrict (k.openCut c)
    f := fun x => ⟨_, k.within c x⟩
    open_emb := by cases c
                   · exact (g.initialCorner false).inner.open_emb
                   · exact (g.initialCorner true).inner.open_emb }
  range_iff := by
    cases c
    · exact (g.initialCorner false).range_iff
    · exact (g.initialCorner true).range_iff
  red_local := by
    cases c
    · exact (g.initialCorner false).red_local
    · exact (g.initialCorner true).red_local
  blue_local := by
    cases c
    · exact (g.initialCorner false).blue_local
    · exact (g.initialCorner true).blue_local

lemma seamCollar_eq (c x t) :
    ((g.corner c).red.map (x, t)).val = k.bicollar (x, Rounding.toward c t) := by
  cases c
  · rfl
  exact (g.collarGluing.tube_pos x t).symm

lemma outerCollar_eq (c x t) :
    ((g.corner c).blue.map (x, t)).val = M.manifold.collar.map (x.val, t) := by
  cases c <;> rfl

variable [CompactSpace N.boundary.X]

abbrev boundaryCut (c) := CollarGluing.canonical N.manifold (g.outerFace c).manifold

def roundedSide (c : Bool) : Region (n+1) :=
  ⟨_, { X := k.side c, manifold := (g.boundaryCut c).standardRounding (g.corner c) }⟩

variable {W : Region (n+1)} {T : Bool → Region (n+1)}
  (q : CollaredEquiv M.overBoundary W.overBoundary)
  (f : (c : Bool) → CollaredEquiv (T c).overBoundary (g.roundedSide c).overBoundary)

def site (c) : RoundedCorner (T c) N.overBoundary (g.outerFace c) where
  M := k.side c
  corner := g.corner c
  boundary := (g.roundedSide c).boundary
  gluing := g.boundaryCut c
  smooth := (g.boundaryCut c).smooth_gluedAtlas
  rounding := Rounding.standard
  roundedEquiv := (f c).symm

def cornerSplitting : CornerSplitting W (T false) (T true) N where
  leftExterior := g.outerFace false
  rightExterior := g.outerFace true
  cut := {
    left := g.site f false
    right := g.site f true
    M := M.X
    Z := M.boundary.X
    gluing := g.collarGluing.regluing
    gluedEquiv := CollaredEquiv.trans ⟨_, _, g.collarGluing.regluing_preservesCollar.preservesGerm⟩ q }
  left_pattern := rfl
  right_pattern := rfl

end CompatibleCollars
end SeparatingBicollar

end

end OAI.Geometry.Manifold.Collars
