module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueSeamModels
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build

-- internal

/-!
# Closed seam gluing

Glue two locally compact spacetimes along a closed seam:

1. Topological gluing: the ambient space, its points, embeddings;
   Hausdorffness and local compactness.
2. View locally into regular spacetimes: across the seam via model;
   off seam via the input spacetime. Views persist, and really give
   tiles as needed in `Build`.
3. Compatible tiling: across the seam use model compatibility; off
   seam compare through the input. Get the assembled spacetime.
4. Verify the `Seamed` conclusion.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology

set_option autoImplicit false

-- begin internal

open Build

/-! ## Topological gluing -/

section

variable {P Q : Type} [TopologicalSpace P] {s : Set P} {i : P → Q}

theorem closed_along {u : Set Q} :
    IsClosed[along s i] u ↔ RelClosed s (s ∩ i ⁻¹' u) := by
  rw [isClosed_coinduced, relClosed_iff_subtype, preimage_inter, Subtype.coe_preimage_self,
    univ_inter, and_iff_right inter_subset_left]
  rfl

theorem closed_sup {τ τ' : TopologicalSpace Q} {v : Set Q} :
    IsClosed[τ ⊔ τ'] v ↔ IsClosed[τ] v ∧ IsClosed[τ'] v := by
  rw [← @isOpen_compl_iff _ _ τ, ← @isOpen_compl_iff _ _ τ', ← @isOpen_compl_iff _ _ (τ ⊔ τ')]
  exact isOpen_sup

variable [τ : TopologicalSpace Q] {t : Set Q}

/-- Compact closed neighborhoods, within one input. -/
theorem compact_piece [T2Space P] (hi : RelClosedEmbedding s t i)
    (hs : LocallyCompactSpace s) (ht : IsClosed t) {p : Q} {u : Set Q} (hu : u ∈ 𝓝 p) :
    ∃ K ∈ 𝓝[i '' s] p, K ⊆ u ∧ IsCompact K ∧ IsClosed K := by
  by_cases hp : p ∈ i '' s
  · obtain ⟨x, hx, rfl⟩ := hp
    let a : s := ⟨x, hx⟩
    have h := hi.cont.domRestrict
    obtain ⟨L, hn, hl, c⟩ := hs.local_compact_nhds a _ (h.tendsto a hu)
    rw [← hi.map_nhdsWithin hx, ← show (a : P) = x from rfl, ← map_nhds_subtype_val, map_map]
    refine ⟨_, image_mem_map hn, image_subset_iff.mpr hl, c.image h, ?_⟩
    rw [image_comp]
    exact (hi.closed_image (relClosed_of_closed (c.image continuous_subtype_val).isClosed
      (image_subset_iff.mpr fun x _ => x.2))).isClosed ht
  · refine ⟨∅, ?_, empty_subset _, isCompact_empty, isClosed_empty⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hi.closed.isClosed ht).isOpen_compl.mem_nhds hp),
      self_mem_nhdsWithin] with _ hn h using (hn h).elim

variable {R Z : Type} [TopologicalSpace R] [TopologicalSpace Z]
  {w : Set R} {u : Set Z} {j : R → Q} {a : Z → P} {b : Z → R}

/-- With intended identifications on underlying sets, final topology
makes each side a closed embedding. -/
theorem closed_emb
    (ha : RelClosedEmbedding u s a) (hb : RelClosedEmbedding u w b)
    (hm : MapsTo i s t) (hinj : Function.Injective i)
    (overlap : ∀ x y, i x = j y ↔ ∃ z ∈ u, a z = x ∧ b z = y)
    (final : τ = along s i ⊔ along w j) :
    RelClosedEmbedding s t i := by
  apply RelClosedEmbedding.of_closed hm (cont_along (by rw [final]; exact le_sup_left)) hinj.injOn
  intro s' hs'
  apply relClosed_of_closed _ (hm.mono_left hs'.subset).image_subset
  rw [final]
  refine closed_sup.mpr ⟨closed_along.mpr ?_, closed_along.mpr ?_⟩
  · rwa [preimage_image_eq _ hinj, inter_eq_self_of_subset_right hs'.subset]
  have e : w ∩ j ⁻¹' (i '' s') = b '' (u ∩ a ⁻¹' s') := by
    apply Subset.antisymm
    · rintro y ⟨-, x, hx, hxy⟩
      obtain ⟨z, hz, rfl, rfl⟩ := (overlap x y).mp hxy
      exact ⟨z, ⟨hz, hx⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hx⟩, rfl⟩
      exact ⟨hb.maps hz, _, hx, (overlap _ _).mpr ⟨z, hz, rfl, rfl⟩⟩
  rw [e]
  exact hb.closed_image (hs'.preimage ha.maps ha.cont)

end

/-- Data of a closed gluing problem. -/
structure Job where
  Z : Type
  [topZ : TopologicalSpace Z]
  u : Set Z
  S : ST
  T : ST
  k : ℕ∞
  a : Z → S
  b : Z → T
  M : Z → (C : ST) → (S → C) → (T → C) → Prop
  models : SeamModels S T k u a b M
  pos : 1 ≤ k
  rs : S.Regular k
  rt : T.Regular k
  ls : LocallyCompactSpace S.pts
  lt : LocallyCompactSpace T.pts

attribute [local instance] Job.topZ

namespace Job

open Classical

variable (B : Job)

/-- Ambient space. Use left representatives along the seam; redundant right
representatives are non-points. -/
structure Point where
  rep : B.S ⊕ B.T

def i (x : B.S) : B.Point := ⟨.inl x⟩

def j (y : B.T) : B.Point :=
  if h : y ∈ B.b '' B.u then B.i (B.a h.choose) else ⟨.inr y⟩

def pts := B.i '' B.S.pts ∪ B.j '' B.T.pts

instance topo : TopologicalSpace B.Point :=
  along B.S.pts B.i ⊔ along B.T.pts B.j

variable {z : B.Z}

theorem agree (hz : z ∈ B.u) : B.i (B.a z) = B.j (B.b z) := by
  have h := mem_image_of_mem B.b hz
  rw [j, dite_eq_left h, B.models.emb_right.inj h.choose_spec.1 hz h.choose_spec.2]

theorem i_inj : Function.Injective B.i :=
  fun _ _ e => Sum.inl.inj (congrArg Point.rep e)

theorem overlap (x y) : B.i x = B.j y ↔ ∃ z ∈ B.u, B.a z = x ∧ B.b z = y := by
  constructor
  · unfold j
    split
    · rename_i h
      exact fun e => ⟨_, h.choose_spec.1, B.i_inj e.symm, h.choose_spec.2⟩
    · intro e; cases e
  · rintro ⟨z, hz, rfl, rfl⟩
    exact B.agree hz

theorem j_inj : Function.Injective B.j := by
  intro x y
  unfold j
  split <;> split
  · rename_i hx hy
    intro e
    have he := B.models.emb_left.inj hx.choose_spec.1 hy.choose_spec.1 (B.i_inj e)
    exact hx.choose_spec.2.symm.trans ((congrArg B.b he).trans hy.choose_spec.2)
  · intro e; cases e
  · intro e; cases e
  · exact fun e => Sum.inr.inj (congrArg Point.rep e)

theorem left : RelClosedEmbedding B.S.pts B.pts B.i :=
  closed_emb B.models.emb_left B.models.emb_right
    (fun _ hx => .inl (mem_image_of_mem _ hx)) B.i_inj B.overlap rfl

theorem right : RelClosedEmbedding B.T.pts B.pts B.j :=
  closed_emb B.models.emb_right B.models.emb_left
    (fun _ hx => .inr (mem_image_of_mem _ hx)) B.j_inj
    (fun x y => by
      rw [eq_comm, B.overlap]
      exact exists_congr fun _ => and_congr_right fun _ => and_comm)
    (sup_comm ..)

theorem free {u} (h : Disjoint B.pts u ∨ B.pts ⊆ u) : IsOpen u :=
  isOpen_sup.mpr ⟨free_along h B.left.maps, free_along h B.right.maps⟩

theorem pts_open : IsOpen B.pts := B.free (.inr Subset.rfl)

-- Singletons closed by either preimage test.

instance : T1Space B.Point := by
  refine ⟨fun p => closed_sup.mpr ⟨closed_along.mpr ?_, closed_along.mpr ?_⟩⟩
  · exact relClosed_inter (subsingleton_singleton.preimage B.i_inj).isClosed
  · exact relClosed_inter (subsingleton_singleton.preimage B.j_inj).isClosed

/-- Compact closed neighborhoods; hence locally compact and Hausdorff (T₁ + regular). -/
theorem basis (p : B.Point) (u) (hu : u ∈ 𝓝 p) :
    ∃ K ∈ 𝓝 p, K ⊆ u ∧ IsCompact K ∧ IsClosed K := by
  by_cases hp : p ∈ B.pts
  · have cl : IsClosed B.pts := ⟨B.free (.inl disjoint_compl_right)⟩
    obtain ⟨L, hn, hs, c, h⟩ := compact_piece B.left B.ls cl hu
    obtain ⟨R, hn', hs', c', h'⟩ := compact_piece B.right B.lt cl hu
    refine ⟨_, ?_, union_subset hs hs', c.union c', h.union h'⟩
    rw [← B.pts_open.nhdsWithin_eq hp, pts, nhdsWithin_union]
    exact union_mem_sup hn hn'
  · exact ⟨{p}, (B.free (.inl (disjoint_singleton_right.mpr hp))).mem_nhds rfl,
      singleton_subset_iff.mpr (mem_of_mem_nhds hu), isCompact_singleton, isClosed_singleton⟩

instance : RegularSpace B.Point :=
  RegularSpace.of_exists_mem_nhds_isClosed_subset fun p u hu =>
    let ⟨K, h, s, _, c⟩ := B.basis p u hu
    ⟨K, h, c, s⟩

instance : LocallyCompactSpace B.Point :=
  ⟨fun p u hu =>
    let ⟨K, h, s, c, _⟩ := B.basis p u hu
    ⟨K, h, s, c⟩⟩

/-! ## Localizing

On seam, neighborhoods have two parts; off seam, they come just from one input.
-/

variable {p : B.Point}

theorem descend (hp : p ∈ B.pts) {F : B.Point → Prop}
    (hl : ∀ x ∈ B.S.pts, B.i x = p → ∀ᶠ x' in 𝓝[B.S.pts] x, F (B.i x'))
    (hr : ∀ y ∈ B.T.pts, B.j y = p → ∀ᶠ y' in 𝓝[B.T.pts] y, F (B.j y')) :
    ∀ᶠ q in 𝓝[B.pts] p, F q := by
  filter_upwards [self_mem_nhdsWithin,
    B.left.push_eventually hp (F := F ∘ B.i) hl,
    B.right.push_eventually hp (F := F ∘ B.j) hr] with q h hl hr
  rcases h with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact hl x hx rfl
  · exact hr y hy rfl

theorem am (hz : z ∈ B.u) : B.a z ∈ B.S.pts := B.models.emb_left.maps hz

theorem bm (hz : z ∈ B.u) : B.b z ∈ B.T.pts := B.models.emb_right.maps hz

theorem point (hz : z ∈ B.u) : B.i (B.a z) ∈ B.pts := B.left.maps (B.am hz)

theorem seam_nhds (hz : z ∈ B.u) :
    𝓝[B.pts] (B.i (B.a z)) =
      map B.i (𝓝[B.S.pts] (B.a z)) ⊔ map B.j (𝓝[B.T.pts] (B.b z)) := by
  rw [B.left.map_nhdsWithin (B.am hz), B.right.map_nhdsWithin (B.bm hz), B.agree hz,
    ← nhdsWithin_union, pts]

/-- Off the seam, one of the embeddings is a local homeomorphism. -/
theorem trichotomy (hp : p ∈ B.pts) :
    (∃ z ∈ B.u, B.i (B.a z) = p) ∨
    (∃ x ∈ B.S.pts, B.i x = p ∧ p ∉ B.j '' B.T.pts ∧
      map B.i (𝓝[B.S.pts] x) = 𝓝[B.pts] p) ∨
    (∃ y ∈ B.T.pts, B.j y = p ∧ p ∉ B.i '' B.S.pts ∧
      map B.j (𝓝[B.T.pts] y) = 𝓝[B.pts] p) := by
  by_cases hl : p ∈ B.i '' B.S.pts
  · obtain ⟨x, hx, rfl⟩ := hl
    by_cases hr : B.i x ∈ B.j '' B.T.pts
    · obtain ⟨y, _, e⟩ := hr
      obtain ⟨z, hz, rfl, rfl⟩ := (B.overlap x y).mp e.symm
      exact .inl ⟨_, hz, rfl⟩
    exact .inr (.inl ⟨_, hx, rfl, hr,
      le_antisymm (B.left.tendsto hx) (fun _ h => B.descend hp
        (fun _ _ e => B.i_inj e ▸ h) (fun _ hy e => (hr ⟨_, hy, e⟩).elim))⟩)
  · obtain ⟨y, hy, rfl⟩ := Or.resolve_left hp hl
    exact .inr (.inr ⟨_, hy, rfl, hl,
      le_antisymm (B.right.tendsto hy) (fun _ h => B.descend hp
        (fun _ hx e => (hl ⟨_, hx, e⟩).elim) (fun _ _ e => B.j_inj e ▸ h))⟩)

/-! ## Views into model spacetimes -/

variable {C : ST} {f : B.S → C} {g : B.T → C}

/-- Descend the maps of a seam model to the glued space, locally. It's
convenient to use a specific extension rather than an arbitrary representative. -/
def read (f : B.S → C) (g : B.T → C) (p : B.Point) : C :=
  Sum.elim f g p.rep

theorem read_left : B.read f g ∘ B.i = f := rfl

theorem read_right (hz : z ∈ B.u) (m : B.M z C f g) :
    B.read f g ∘ B.j =ᶠ[𝓝[B.T.pts] (B.b z)] g := by
  have e := (B.models.good hz m).agree
  have hi := B.models.emb_right
  filter_upwards [hi.push_eventually (B.bm hz) (F := fun w => f (B.a w) = g (B.b w))
    (fun _ hw eq => hi.inj hw hz eq ▸ e)] with y hy
  rw [Function.comp_apply, j]
  split
  · rename_i h
    exact (hy _ h.choose_spec.1 h.choose_spec.2).trans (congrArg g h.choose_spec.2)
  · rfl

/-- Map compatible with pieces, given by some model on the seam. -/
structure Good (C : ST) (h : B.Point → C) (p : B.Point) : Prop where
  left : ∀ x ∈ B.S.pts, B.i x = p → B.S.PieceAt C B.k (h ∘ B.i) x
  right : ∀ y ∈ B.T.pts, B.j y = p → B.T.PieceAt C B.k (h ∘ B.j) y
  seam : ∀ z ∈ B.u, B.i (B.a z) = p → ∃ f g, B.M z C f g ∧ h = B.read f g

/-- Compatible map covering neighborhoods. Such views will actually give tiles:
they are local homeomorphisms by local injectivity and covering on a compact
neighborhood. We have views across seam given by models; off seam the piece
itself is available. -/
structure View (C : ST) (h : B.Point → C) (p : B.Point) : Prop where
  good : B.Good C h p
  reg : C.Regular B.k
  onto : 𝓝[C.pts] (h p) ≤ map h (𝓝[B.pts] p)

theorem read_view (hz : z ∈ B.u) (m : B.M z C f g) :
    B.View C (B.read f g) (B.i (B.a z)) := by
  have gm := B.models.good hz m
  refine ⟨⟨?_, ?_, ?_⟩, gm.regular, ?_⟩
  · intro _ _ e
    rw [B.i_inj e, B.read_left]
    exact gm.left
  · intro _ _ e
    rw [B.j_inj (e.trans (B.agree hz))]
    exact gm.right.congr B.rt (B.bm hz) (B.read_right hz m)
  · intro _ hw e
    rw [B.models.emb_left.inj hw hz (B.i_inj e)]
    exact ⟨_, _, m, rfl⟩
  · rw [B.seam_nhds hz, Filter.map_sup, map_map, map_map, B.read_left,
      Filter.map_congr (B.read_right hz m)]
    exact gm.cover

theorem exists_view (hp : p ∈ B.pts) : ∃ C h, B.View C h p := by
  rcases B.trichotomy hp with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl, ne, hn⟩ | ⟨y, hy, rfl, ne, hn⟩
  · obtain ⟨C, f, g, m⟩ := B.models.exists_model z hz
    exact ⟨_, _, B.read_view hz m⟩
  · have : Nonempty B.S.Pt := ⟨x⟩
    obtain ⟨r, hr⟩ := B.i_inj.hasLeftInverse
    refine ⟨B.S, r, ⟨?_, ?_, ?_⟩, B.rs, ?_⟩
    · rw [hr.id]
      exact fun _ hx _ => (B.rs.openPiece_id B.pos).pieceAt hx
    · exact fun y hy e => (ne ⟨_, hy, e⟩).elim
    · exact fun z hz e => (ne ⟨_, B.bm hz, (B.agree hz).symm.trans e⟩).elim
    · rw [hr x, ← hn, map_map, hr.id, map_id]
  · have : Nonempty B.T.Pt := ⟨y⟩
    obtain ⟨r, hr⟩ := B.j_inj.hasLeftInverse
    refine ⟨B.T, r, ⟨?_, ?_, ?_⟩, B.rt, ?_⟩
    · exact fun x hx e => (ne ⟨_, hx, e⟩).elim
    · rw [hr.id]
      exact fun _ hy _ => (B.rt.openPiece_id B.pos).pieceAt hy
    · exact fun z hz e => (ne ⟨_, B.am hz, e⟩).elim
    · rw [hr y, ← hn, map_map, hr.id, map_id]

/-! ## Views are local tiles -/

variable {h : B.Point → C}

/-- Piece compatibility and model use persist: the pieces and the seam are closed. -/
theorem persists (hc : C.Regular B.k) (hp : p ∈ B.pts) (hh : B.Good C h p) :
    ∀ᶠ q in 𝓝[B.pts] p, B.Good C h q := by
  have seam : RelClosedEmbedding B.u B.pts (B.i ∘ B.a) :=
    B.left.comp B.models.emb_left
  have hm := seam.push_eventually hp (F := fun z => ∃ f g, B.M z C f g ∧ h = B.read f g) (by
    intro z hz e
    obtain ⟨f, g, m, eq⟩ := hh.seam z hz e
    exact (B.models.persists hz m).mono fun _ m => ⟨_, _, m, eq⟩)
  have hl := B.left.push_eventually hp fun x hx e => (hh.left x hx e).eventually B.rs hc B.pos hx
  have hr := B.right.push_eventually hp fun y hy e => (hh.right y hy e).eventually B.rt hc B.pos hy
  filter_upwards [hl, hr, hm] with _ l r m using ⟨l, r, m⟩

theorem tendsto (hp : p ∈ B.pts) (hh : B.Good C h p) :
    Tendsto h (𝓝[B.pts] p) (𝓝[C.pts] (h p)) := by
  intro V hV
  apply B.descend hp (F := fun q => h q ∈ V)
  · rintro x hx rfl
    exact (hh.left x hx rfl).reg.tendsto hV
  · rintro y hy rfl
    exact (hh.right y hy rfl).reg.tendsto hV

/-- Local injectivity: each piece locally injective; across seam use the
overlap condition. -/
theorem injective (hc : C.Regular B.k) (hp : p ∈ B.pts) (hh : B.Good C h p) :
    ∃ v ∈ 𝓝[B.pts] p, InjOn h v := by
  let sep (z : B.Point × B.Point) := h z.1 = h z.2 → z.1 = z.2
  suffices ∀ᶠ z in 𝓝[B.pts] p ×ˢ 𝓝[B.pts] p, sep z by
    obtain ⟨v, hv, d⟩ := mem_prod_same_iff.mp this
    exact ⟨v, hv, fun a ha b hb => @d (a, b) ⟨ha, hb⟩⟩
  -- Filtering both points along a single piece: injectivity from piece isometry.
  have within {S : ST} (hs : S.Regular B.k) {x : S} (hx : x ∈ S.pts)
      {i : S → B.Point} (he : S.PieceAt C B.k (h ∘ i) x) :
      ∀ᶠ z in map i (𝓝[S.pts] x) ×ˢ map i (𝓝[S.pts] x), sep z := by
    rw [prod_map_map_eq, eventually_map]
    obtain ⟨u, hu, inj⟩ := (he.reg.of_le (one_le_step B.k)).exists_inj
      hs.good hc.good hx (Mat.mv_injective (he.det hs hx))
    exact mem_of_superset (prod_mem_prod hu hu) fun _ hz e => congrArg i (inj hz.1 hz.2 e)
  -- At seam, left-right pairs are controlled too (given overlap).
  rcases B.trichotomy hp with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl, -, hn⟩ | ⟨y, hy, rfl, -, hn⟩
  · rw [B.seam_nhds hz, sup_prod]
    simp only [prod_sup, eventually_sup]
    have cross : ∀ᶠ p in map B.i (𝓝[B.S.pts] (B.a z)) ×ˢ map B.j (𝓝[B.T.pts] (B.b z)),
        sep p := by
      rw [prod_map_map_eq, eventually_map]
      obtain ⟨f, g, m, rfl⟩ := hh.seam z hz rfl
      have hov := (B.models.good hz m).overlap
      rw [nhdsWithin_prod_eq] at hov
      filter_upwards [hov, tendsto_snd.eventually (B.read_right hz m)] with p hp he e
      exact (B.overlap ..).mpr (hp (e.trans he))
    have hx := B.am hz
    have hy := B.bm hz
    exact ⟨⟨within B.rs hx (hh.left _ hx rfl), cross⟩,
      eventually_swap_iff.mpr (cross.mono fun _ h e => (h e.symm).symm),
      within B.rt hy (hh.right _ hy (B.agree hz).symm)⟩
  · rw [← hn]; exact within B.rs hx (hh.left _ hx rfl)
  · rw [← hn]; exact within B.rt hy (hh.right _ hy rfl)

/-- On a small compact neighborhood the view is a continuous injection,
hence embedding. Since it covers neighborhoods, we get a local
homeomorphism as needed in a tile. -/
theorem window (hp : p ∈ B.pts) (hv : B.View C h p) :
    ∃ dom box F, RelOpen B.pts dom ∧ RelOpen C.pts box ∧ HomeoOn dom box h F ∧
      p ∈ dom ∧ ∀ q ∈ dom, B.Good C h q := by
  obtain ⟨v, vn, vi⟩ := B.injective hv.reg hp hv.good
  have n := inter_mem self_mem_nhdsWithin (inter_mem vn (B.persists hv.reg hp hv.good))
  rw [B.pts_open.nhdsWithin_eq hp] at n
  obtain ⟨K, kn, sub, c, -⟩ := B.basis _ _ n
  have ht q (hq : q ∈ K) := (B.tendsto (sub hq).1 (sub hq).2.2).mono_left
    (nhdsWithin_mono _ (sub.trans inter_subset_left))
  have he : RelClosedEmbedding K C.pts h := RelClosedEmbedding.of_compact c
    (fun q hq => ((ht q hq).eventually self_mem_nhdsWithin).self_of_nhdsWithin hq)
    (fun q hq => (ht q hq).mono_right nhdsWithin_le_nhds)
    (vi.mono (fun _ hq => (sub hq).2.1))
  obtain ⟨U, hu, pu, uk⟩ := exists_relOpen hp (mem_nhdsWithin_of_mem_nhds kn)
  have e := he.toRelEmbedding.restrict uk (he.maps.mono_left uk)
  obtain ⟨V, openV, pv, vu⟩ := exists_relOpen (e.maps pu)
    (hv.onto (image_mem_map (hu.2 p pu)))
  have : Nonempty B.Point := ⟨p⟩
  exact ⟨_, _, _, hu.trans (openV.preimage e.maps e.cont), openV,
    (e.homeoOn e.inj.leftInvOn_invFunOn).restrict_preimage vu,
    ⟨pu, pv⟩, fun _ hq => (sub (uk hq.1)).2.2⟩

/-! ## Compatible tiling and final assembly -/

variable {A A' : Tile B.pts B.k}

/-- Off seam compare through the common piece. -/
theorem compat_off {S : ST} (hs : S.Regular B.k) {x : S} (hx : x ∈ S.pts)
    {i : S → B.Point} (hn : map i (𝓝[S.pts] x) = 𝓝[B.pts] (i x))
    (hd : i x ∈ A.dom)
    (ha : S.PieceAt A.toST B.k (A.f ∘ i) x) (ha' : S.PieceAt A'.toST B.k (A'.f ∘ i) x) :
    ∃ h, A.PieceAt A'.toST B.k h (A.f (i x)) ∧ h ∘ A.f =ᶠ[𝓝[B.pts] (i x)] A'.f := by
  have ho : S.OpenPieceAt A.toST B.k (A.f ∘ i) x :=
    ⟨ha, by rw [← map_map, hn, A.nhds hd]; exact le_rfl⟩
  obtain ⟨j, hj, e, -⟩ := ho.exists_inverse hs A.reg B.pos hx
  have ej : j (A.f (i x)) = x := e.self_of_nhdsWithin hx
  refine ⟨(A'.f ∘ i) ∘ j, PieceAt.comp ?_ hj.toPieceAt A.reg hs A'.reg B.pos
    (A.mem hd), ?_⟩
  · rwa [ej]
  · rw [← hn]
    exact e.fun_comp (A'.f ∘ i)

/-- Now take all compatible tiles. Off seam transitions are compositions
of open piece germs; on seam use model compatibility. -/
def pattern : Pattern B.pts B.k where
  pos := B.pos
  tiles := {A | ∀ p ∈ A.dom, B.Good A.toST A.f p}
  cover p hp := by
    obtain ⟨C, h, hv⟩ := B.exists_view hp
    obtain ⟨d, e, i, od, oe, homeo, pd, good⟩ := B.window hp hv
    exact ⟨⟨C, hv.reg, d, e, h, i, od, oe, homeo⟩, good, pd⟩
  compat := by
    intro A ha A' ha' p hd hd'
    have h := ha p hd
    have h' := ha' p hd'
    rcases B.trichotomy (A.od.1 hd) with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl, -, hn⟩ | ⟨y, hy, rfl, -, hn⟩
    · obtain ⟨f, g, m, e⟩ := h.seam z hz rfl
      obtain ⟨f', g', m', e'⟩ := h'.seam z hz rfl
      obtain ⟨j, hj, jf, jg⟩ := B.models.compat hz m m'
      rw [e, e', B.seam_nhds hz]
      exact ⟨j, hj, jf,
        (((B.read_right hz m).fun_comp j).trans jg).trans (B.read_right hz m').symm⟩
    · exact B.compat_off B.rs hx hn hd (h.left x hx rfl) (h'.left x hx rfl)
    · exact B.compat_off B.rt hy hn hd (h.right y hy rfl) (h'.right y hy rfl)

/-- Every view becomes an open isometric embedding germ. -/
theorem view_piece (hp : p ∈ B.pts) (hv : B.View C h p) :
    B.pattern.world.OpenPieceAt C B.k h p := by
  obtain ⟨d, e, i, od, oe, homeo, pd, good⟩ := B.window hp hv
  let W : Tile B.pts B.k := ⟨C, hv.reg, d, e, h, i, od, oe, homeo⟩
  exact B.pattern.piece (T := W) good pd

/-- Both piece inclusions become isometries (verify through views). -/
theorem map_piece {S : ST} (hs : S.Regular B.k)
    {i : S → B.Point} (hi : RelClosedEmbedding S.pts B.pts i)
    (hh : ∀ x ∈ S.pts, ∀ C h, B.Good C h (i x) → S.PieceAt C B.k (h ∘ i) x) :
    S.ClosedPiece B.pattern.world B.k i := by
  refine ⟨Piece.of_local hs B.pattern.regular B.pos hi.toRelEmbedding ?_, hi.closed⟩
  intro x hx
  obtain ⟨C, h, hv⟩ := B.exists_view (hi.maps hx)
  have hc := hv.reg
  obtain ⟨j, hj, e, -⟩ := (B.view_piece (hi.maps hx) hv).exists_inverse
    B.pattern.regular hc B.pos (hi.maps hx)
  exact (hj.toPieceAt.comp (hh x hx C h hv.good) hs hc B.pattern.regular B.pos hx).congr hs hx
    ((hi.tendsto hx).eventually e.symm)

theorem result :
    Seamed B.S B.T B.k B.u B.a B.b B.M B.pattern.world B.i B.j :=
  { regular := B.pattern.regular
    left := B.map_piece B.rs B.left fun x hx _ _ h => h.left x hx rfl
    right := B.map_piece B.rt B.right fun y hy _ _ h => h.right y hy rfl
    cover := rfl
    overlap := fun x _ y _ => B.overlap x y
    realize := fun _ hz _ _ _ m =>
      ⟨_, B.view_piece (B.point hz) (B.read_view hz m), EventuallyEq.rfl, B.read_right hz m⟩
    locallyCompact := B.pts_open.locallyCompactSpace
    sc := fun hs ht => sc_of_lindelof B.pattern.good
      (((lindelof hs).image_of_continuousOn B.left.cont).union
        ((lindelof ht).image_of_continuousOn B.right.cont)) }

end Job

-- end internal

/-- Glue across closed faces, given compatible local models along the seam. -/
public theorem glueSeam {Z : Type} [TopologicalSpace Z] {S T : ST} {k : ℕ∞}
    (hk : 1 ≤ k) (hs : S.Regular k) (ht : T.Regular k)
    (hs' : LocallyCompactSpace S.pts) (ht' : LocallyCompactSpace T.pts)
    {u : Set Z} {a b Model} (hm : SeamModels S T k u a b Model) :
    ∃ G i j, Seamed S T k u a b Model G i j := /-impl-/
  ⟨_, _, _, Job.result ⟨_, _, _, _, _, _, _, _, hm, hk, hs, ht, hs', ht'⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
