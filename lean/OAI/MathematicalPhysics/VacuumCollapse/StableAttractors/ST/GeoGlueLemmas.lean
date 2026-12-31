module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.ThickSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Piece API

The main arguments (composition, local persistence, inverse pieces)
are given for regularity k ≥ 1. This is the range used in gluing.

Also: some direct consequences of closed gluing. In particular:
`Seamed.nhds` / `nhds_of_eq` give the neighborhood filter along the
seam; `left_off` / `right_off` give local openness away from it.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology

set_option autoImplicit false

-- Include regularity hypotheses in uniform fashion even when
-- some aren't needed by the individual lemma's proof (k ≥ 1 for
-- the C² isometry regime, regular target, thick target).

set_option linter.unusedVariables false

variable {S T U : ST} {k k' : ℕ∞} {p : S} {f f' : S → T} {g : T → U}

/-! ## Stability -/

theorem PieceAt.of_le (hf : S.PieceAt T k f p) (h : k' ≤ k) :
    S.PieceAt T k' f p := /-impl-/
  ⟨hf.toIsoAt, hf.reg.of_le (add_le_add_left h 1)⟩

theorem PieceAt.congr (hf : S.PieceAt T k f p) (hs : S.Regular k) (hp : p ∈ S.pts)
    (e : f' =ᶠ[𝓝[S.pts] p] f) :
    S.PieceAt T k f' p := /-impl-/
  ⟨hf.toIsoAt.congr hs hp e, hf.reg.congr hs.good hp e⟩

theorem PieceAt.comp (hg : T.PieceAt U k g (f p)) (hf : S.PieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hu : U.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    S.PieceAt U k (g ∘ f) p := /-impl-/
  ⟨hg.toIsoAt.comp hf.toIsoAt hs ht hu hp,
    hg.reg.comp hf.reg hs.good ht.good hu.good hp⟩

theorem OpenPieceAt.of_le (hf : S.OpenPieceAt T k f p) (h : k' ≤ k) :
    S.OpenPieceAt T k' f p := /-impl-/
  ⟨hf.toPieceAt.of_le h, hf.onto⟩

theorem OpenPieceAt.congr (hf : S.OpenPieceAt T k f p) (hs : S.Regular k) (hp : p ∈ S.pts)
    (e : f' =ᶠ[𝓝[S.pts] p] f) :
    S.OpenPieceAt T k f' p := /-impl-/ by
  refine ⟨hf.toPieceAt.congr hs hp e, ?_⟩
  rw [mem_of_mem_nhdsWithin hp e, Filter.map_congr e]
  exact hf.onto

theorem OpenPieceAt.comp (hg : T.OpenPieceAt U k g (f p)) (hf : S.OpenPieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hu : U.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    S.OpenPieceAt U k (g ∘ f) p := /-impl-/ by
  refine ⟨hg.toPieceAt.comp hf.toPieceAt hs ht hu hk hp, ?_⟩
  rw [← map_map]
  exact hg.onto.trans (map_mono hf.onto)

theorem Piece.of_le (hf : S.Piece T k f) (h : k' ≤ k) :
    S.Piece T k' f := /-impl-/
  ⟨hf.toIsoEmb, hf.reg.of_le (add_le_add_left h 1)⟩

theorem Piece.congr (hf : S.Piece T k f) (hs : S.Regular k)
    (e : EqOn f' f S.pts) :
    S.Piece T k f' := /-impl-/
  ⟨hf.toIsoEmb.congr hs e, hf.reg.congr hs.good e⟩

theorem Piece.comp (hg : T.Piece U k g) (hf : S.Piece T k f)
    (hs : S.Regular k) (ht : T.Regular k) (hu : U.Regular k) (hk : 1 ≤ k) :
    S.Piece U k (g ∘ f) := /-impl-/
  ⟨hg.toIsoEmb.comp hf.toIsoEmb hs ht hu,
    hg.reg.comp hf.reg hs.good ht.good hu.good⟩

theorem OpenPiece.of_le (hf : S.OpenPiece T k f) (h : k' ≤ k) :
    S.OpenPiece T k' f := /-impl-/
  ⟨hf.toPiece.of_le h, hf.relOpen⟩

theorem OpenPiece.congr (hf : S.OpenPiece T k f) (hs : S.Regular k)
    (e : EqOn f' f S.pts) :
    S.OpenPiece T k f' := /-impl-/
  ⟨hf.toPiece.congr hs e, e.image_eq.symm ▸ hf.relOpen⟩

theorem OpenPiece.comp (hg : T.OpenPiece U k g) (hf : S.OpenPiece T k f)
    (hs : S.Regular k) (ht : T.Regular k) (hu : U.Regular k) (hk : 1 ≤ k) :
    S.OpenPiece U k (g ∘ f) := /-impl-/ by
  refine ⟨hg.toPiece.comp hf.toPiece hs ht hu hk, ?_⟩
  rw [image_comp]
  exact hg.relOpen.trans (hg.emb.relEmbedding.image_relOpen hf.relOpen)

theorem ClosedPiece.of_le (hf : S.ClosedPiece T k f) (h : k' ≤ k) :
    S.ClosedPiece T k' f := /-impl-/
  ⟨hf.toPiece.of_le h, hf.relClosed⟩

theorem ClosedPiece.congr (hf : S.ClosedPiece T k f) (hs : S.Regular k)
    (e : EqOn f' f S.pts) :
    S.ClosedPiece T k f' := /-impl-/
  ⟨hf.toPiece.congr hs e, e.image_eq.symm ▸ hf.relClosed⟩

theorem ClosedPiece.comp (hg : T.ClosedPiece U k g) (hf : S.ClosedPiece T k f)
    (hs : S.Regular k) (ht : T.Regular k) (hu : U.Regular k) (hk : 1 ≤ k) :
    S.ClosedPiece U k (g ∘ f) := /-impl-/ by
  refine ⟨hg.toPiece.comp hf.toPiece hs ht hu hk, ?_⟩
  rw [image_comp]
  exact hg.relClosed.trans (hg.emb.relEmbedding.image_relClosed hf.relClosed)

/-! ## Germs -/

theorem PieceAt.eventually (hf : S.PieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    ∀ᶠ q in 𝓝[S.pts] p, S.PieceAt T k f q := /-impl-/ by
  filter_upwards [hf.toIsoAt.eventually (hs.of_le hk) (ht.of_le hk) hp,
    hf.reg.eventually hs.good ht.good hp] with _ hi hr using ⟨hi, hr⟩

theorem OpenPieceAt.eventually (hf : S.OpenPieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    ∀ᶠ q in 𝓝[S.pts] p, S.OpenPieceAt T k f q := /-impl-/ by
  have ho := (hf.reg.of_le (one_le_step k)).eventually_onto hs.good ht.good hp
    (Mat.mv_injective (hf.det hs hp)) hf.onto
  filter_upwards [hf.toPieceAt.eventually hs ht hk hp, ho] with _ hi ho using ⟨hi, ho⟩

theorem PieceAt.openPieceAt (hf : S.PieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hi : S.Interior p) :
    S.OpenPieceAt T k f p := /-impl-/
  ⟨hf, hf.onto hs ht hi⟩

theorem OpenPieceAt.map_nhdsWithin (hf : S.OpenPieceAt T k f p) :
    Filter.map f (𝓝[S.pts] p) = 𝓝[T.pts] (f p) := /-impl-/
  le_antisymm hf.reg.tendsto hf.onto

theorem OpenPieceAt.interior_iff (hf : S.OpenPieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    T.Interior (f p) ↔ S.Interior p := /-impl-/
  ((hf.reg.of_le (one_le_step k)).interior_iff hs.good ht.good hp (hf.det hs hp) hf.onto).symm

theorem OpenPieceAt.exists_inverse (hf : S.OpenPieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts) :
    ∃ i, T.OpenPieceAt S k i (f p) ∧
      i ∘ f =ᶠ[𝓝[S.pts] p] id ∧ f ∘ i =ᶠ[𝓝[T.pts] (f p)] id := /-impl-/ by
  obtain ⟨i, hi, hl, hr⟩ := hf.toIsoAt.exists_inverse hs (ht.of_le hk) hp hf.onto
  have e : i (f p) = p := hl.self_of_nhdsWithin hp
  refine ⟨i, ⟨⟨hi, ?_⟩, ?_⟩, hl, hr⟩
  · exact hf.reg.inverse hs.good ht.good hp (one_le_step k) (hf.det hs hp)
      (by simpa only [e] using hi.map.tendsto) hr
  · rw [e, ← hf.map_nhdsWithin, map_map, Filter.map_congr hl, map_id]

theorem OpenPieceAt.inverse (hf : S.OpenPieceAt T k f p)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (hp : p ∈ S.pts)
    {i : T → S} (hi : i ∘ f =ᶠ[𝓝[S.pts] p] id) :
    T.OpenPieceAt S k i (f p) := /-impl-/ by
  obtain ⟨j, hj, hl, -⟩ := hf.exists_inverse hs ht hk hp
  apply hj.congr ht (hf.reg.mem_pts hp)
  rw [← hf.map_nhdsWithin]
  exact hi.trans hl.symm

/-! ## Local to global -/

theorem Piece.pieceAt (hf : S.Piece T k f) (hp : p ∈ S.pts) : S.PieceAt T k f p := /-impl-/
  ⟨hf.isoAt hp, hf.reg.mapAt hp⟩

theorem Piece.openPieceAt_of_image (hf : S.Piece T k f) (hp : p ∈ S.pts)
    (hm : f '' S.pts ∈ 𝓝[T.pts] (f p)) : S.OpenPieceAt T k f p := /-impl-/
  ⟨hf.pieceAt hp, hf.emb.relEmbedding.onto_of_mem hp hm⟩

theorem OpenPiece.openPieceAt (hf : S.OpenPiece T k f) (hp : p ∈ S.pts) :
    S.OpenPieceAt T k f p := /-impl-/
  hf.openPieceAt_of_image hp (hf.relOpen.2 _ (mem_image_of_mem f hp))

theorem ClosedPiece.relClosedEmbedding (hf : S.ClosedPiece T k f) :
    RelClosedEmbedding S.pts T.pts f := /-impl-/
  ⟨hf.emb.relEmbedding, hf.relClosed⟩

theorem Piece.of_local (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k)
    (he : RelEmbedding S.pts T.pts f)
    (hf : ∀ p ∈ S.pts, S.PieceAt T k f p) :
    S.Piece T k f := /-impl-/ by
  have hi := (iso_iff hs).mpr fun p hp => (hf p hp).toIsoAt
  exact ⟨hi.isoEmb (hi.map.embedding_of_relEmbedding he fun _ hp =>
    Mat.mv_injective ((hf _ hp).det hs hp)),
    (Atlas.map_iff hs.good).mpr fun _ hp => (hf _ hp).reg⟩

theorem OpenPiece.of_local (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k)
    (hi : InjOn f S.pts)
    (hf : ∀ p ∈ S.pts, S.OpenPieceAt T k f p) :
    S.OpenPiece T k f := /-impl-/ by
  have hr := (Atlas.map_iff hs.good).mpr fun p hp => (hf p hp).reg
  have he := RelEmbedding.of_onto hr.maps hr.cont hi fun p hp => (hf p hp).onto
  exact ⟨Piece.of_local hs ht hk he fun p hp => (hf p hp).toPieceAt,
    relOpen_image hr.maps fun p hp => (hf p hp).onto⟩

theorem Piece.openPiece (hf : S.Piece T k f)
    (hs : S.Regular k) (ht : T.Regular k) (hk : 1 ≤ k) (ho : S.Open) :
    S.OpenPiece T k f := /-impl-/
  ⟨hf, hf.iso.relOpen hs ht ho⟩

/-! ## Identities and inclusions -/

theorem Regular.openPiece_id (hs : S.Regular k) (hk : 1 ≤ k) : S.OpenPiece S k id := /-impl-/
  ⟨⟨(hs.of_le hk).isoEmb_id, hs.good.map_id⟩, by rw [image_id]; exact relOpen_self⟩

theorem Regular.closedPiece_id (hs : S.Regular k) (hk : 1 ≤ k) : S.ClosedPiece S k id := /-impl-/
  ⟨(hs.openPiece_id hk).toPiece, by rw [image_id]; exact relClosed_self⟩

theorem Regular.piece_incl (hs : S.Regular k) (hk : 1 ≤ k)
    {s : Set S} (hu : S.ThickSub s) : (S.sub s).Piece S k id := /-impl-/
  ⟨(hs.of_le hk).isoEmb_incl hu, (hs.good.embedding_incl hu).toMap⟩

theorem Regular.openPiece_incl (hs : S.Regular k) (hk : 1 ≤ k)
    {s : Set S} (hu : RelOpen S.pts s) : (S.sub s).OpenPiece S k id := /-impl-/
  ⟨hs.piece_incl hk hu.thickSub, by
    change RelOpen _ (id '' (S.pts ∩ s))
    rw [image_id, inter_eq_self_of_subset_right hu.1]
    exact hu⟩

section

variable {s t : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}

theorem pieceCoordIncl (hs : Thick s) (ht : Thick t) (hsu : s ⊆ t) :
    (coord s G τ).Piece (coord t G τ) k id := /-impl-/ by
  have hm : MapsTo id s t := hsu
  have hi : (coord s G τ).Iso (coord t G τ) id := iso_coord_iff.mpr ⟨hm, cNear_id,
    fun x hx => by rw [eJac_id hs hx, Mat.pull_one]; rfl,
    fun x hx _ hv => by rw [eJac_id hs hx, Mat.one_mv]; exact hv⟩
  refine ⟨hi.isoEmb (hi.map.embedding_of_relEmbedding
    ((RelEmbedding.id s).restrict Subset.rfl hm) ?_), Atlas.map_euclid.mpr ⟨hm, cNear_id⟩⟩
  intro x hx
  change Function.Injective ((Atlas.euclid s).diff (Atlas.euclid t) id x).mv
  rw [Atlas.diff_euclid hx (hm hx), eJac_id hs hx]
  intro a b h
  simpa only [Mat.one_mv] using h

theorem openPieceCoordIncl (ht : Thick t) (hsu : RelOpen t s) :
    (coord s G τ).OpenPiece (coord t G τ) k id := /-impl-/
  ⟨pieceCoordIncl (ht.relOpen hsu) ht hsu.1, by rw [image_id]; exact hsu⟩

end

/-! ## Closed seams -/

variable {Z : Type} [TopologicalSpace Z] {u : Set Z} {a : Z → S} {b : Z → T}
variable {Model : Z → (C : ST) → (S → C) → (T → C) → Prop}
variable {G : ST} {i : S → G} {j : T → G}

namespace Seamed

variable (h : Seamed S T k u a b Model G i j)
include h

theorem agree (hm : SeamModels S T k u a b Model) {z : Z} (hz : z ∈ u) :
    i (a z) = j (b z) := /-impl-/
  (h.overlap _ (hm.emb_left.maps hz) _ (hm.emb_right.maps hz)).mpr ⟨z, hz, rfl, rfl⟩

omit [TopologicalSpace Z] in
theorem nhds_of_eq {x : S} {y : T} (hx : x ∈ S.pts) (hy : y ∈ T.pts) (he : i x = j y) :
    𝓝[G.pts] (i x) =
      map i (𝓝[S.pts] x) ⊔ map j (𝓝[T.pts] y) := /-impl-/ by
  rw [h.left.emb.relEmbedding.map_nhdsWithin hx, h.right.emb.relEmbedding.map_nhdsWithin hy,
    he, ← nhdsWithin_union, h.cover]

theorem nhds (hm : SeamModels S T k u a b Model) {z : Z} (hz : z ∈ u) :
    𝓝[G.pts] (i (a z)) =
      map i (𝓝[S.pts] (a z)) ⊔ map j (𝓝[T.pts] (b z)) := /-impl-/
  h.nhds_of_eq (hm.emb_left.maps hz) (hm.emb_right.maps hz) (h.agree hm hz)

omit [TopologicalSpace Z] in
theorem left_off {x : S} (hx : x ∈ S.pts) (ho : x ∉ a '' u) : S.OpenPieceAt G k i x := /-impl-/ by
  have hn : i x ∉ j '' T.pts := by
    rintro ⟨y, hy, he⟩
    obtain ⟨z, hz, hz', -⟩ := (h.overlap _ hx _ hy).mp he.symm
    exact ho ⟨z, hz, hz'⟩
  apply h.left.openPieceAt_of_image hx
  filter_upwards [h.right.relClosed.relOpen_diff.2 _ ⟨h.left.reg.maps hx, hn⟩] with p hp
  rw [← h.cover] at hp
  exact hp.1.resolve_right hp.2

omit [TopologicalSpace Z] in
theorem right_off {y : T} (hy : y ∈ T.pts) (ho : y ∉ b '' u) : T.OpenPieceAt G k j y := /-impl-/ by
  have hn : j y ∉ i '' S.pts := by
    rintro ⟨x, hx, he⟩
    obtain ⟨z, hz, -, hz'⟩ := (h.overlap _ hx _ hy).mp he
    exact ho ⟨z, hz, hz'⟩
  apply h.right.openPieceAt_of_image hy
  filter_upwards [h.left.relClosed.relOpen_diff.2 _ ⟨h.right.reg.maps hy, hn⟩] with p hp
  rw [← h.cover] at hp
  exact hp.1.resolve_left hp.2

end Seamed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
