import OAI.Geometry.Manifold.Gluing.CollaredEquivalences
import OAI.Geometry.Manifold.Gluing.Rounding

/-!
A gluing of two collared faces determines the boundary of a rounded corner. Compatible equivalences
of the faces induce a diffeomorphism of the glued boundary.
-/

/-! A slit in a boundary or wall is part of the data of a corner operation. -/

namespace OAI.Geometry.Manifold.Gluing

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {T X Y W Z : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace Z] {n : ℕ}

lemma map_nhds_of_comp {i : X → Y} (h : IsOpenEmbedding i) {f : Y → Z} (x : X)
    (k : (𝓝 x).map (f ∘ i) = 𝓝 (f (i x))) : (𝓝 (i x)).map f = 𝓝 (f (i x)) := by
  conv_lhs => rw [← h.map_nhds_eq x, map_map]
  exact k

lemma isOpenEmbedding_of_map_nhds {i : X → Y} (h : Injective i) (H : ∀ x, (𝓝 x).map i = 𝓝 (i x)) :
    IsOpenEmbedding i :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (H x).le) h (IsOpenMap.of_nhds_le fun x => (H x).ge)

lemma map_nhds_congr {i j : X → Y} {x} (h : (𝓝 x).map i = 𝓝 (i x)) (e : i =ᶠ[𝓝 x] j) :
    (𝓝 x).map j = 𝓝 (j x) := by rw [← map_congr e, ← e.eq_of_nhds,h]

namespace Collar
variable (S : Collar T X)

def truncation (a : Half) : Set X := S.map '' (univ ×ˢ (Iic a))

lemma isCompact_truncation [CompactSpace T] (a) : IsCompact (S.truncation a) := by
  refine (isCompact_univ.prod ?_).image S.emb.continuous
  apply (show IsEmbedding (Subtype.val : Half → ℝ) from IsEmbedding.subtypeVal).isCompact_iff.mpr
  rw [show Subtype.val '' (Iic a) = Icc (0 : ℝ) a.val by
    ext x; constructor
    · rintro ⟨y, H, rfl⟩; exact ⟨y.2.1, H⟩
    · intro H; exact ⟨⟨x, H.1, lt_of_le_of_lt H.2 a.2.2⟩, H.2, rfl⟩]
  exact isCompact_Icc

lemma boundary_subset_truncation (a) : range S.boundary ⊆ S.truncation a := by
  rintro x ⟨y, rfl⟩; exact ⟨(y, 0), ⟨mem_univ _, a.2.1⟩, rfl⟩

lemma mem_truncation_iff (a x y) : S.map (x, y) ∈ S.truncation a ↔ y ≤ a := by
  rw [truncation, S.emb.injective.mem_set_image]; exact and_iff_right (mem_univ _)

end Collar

structure CollarGluing (r : Collar T X) (b : Collar T Y) (Z : Type) [TopologicalSpace Z] where
  i : X → Z
  j : Y → Z
  pushout : (r.span b).IsPushout i j

namespace CollarGluing
variable {r : Collar T X} {b : Collar T Y} (P : CollarGluing r b Z)

def swap : CollarGluing b r Z := ⟨P.j, P.i, P.pushout.flip⟩

def tube : T × Band → Z := r.collarBridge b (i := P.i) (j := P.j)

lemma tube_neg (x t) : P.tube (x, Band.neg t) = P.i (r.map (x, t)) :=
  Collar.collarBridge_neg r b (x, t)

lemma tube_pos (x t) : P.tube (x, Band.pos t) = P.j (b.map (x, t)) :=
  Collar.collarBridge_pos r b P.pushout (x, t)

lemma tube_zero (x) : P.tube (x, 0) = P.i (r.boundary x) := Collar.bridge_zero _

theorem isOpenEmbedding_tube : IsOpenEmbedding P.tube := Collar.tube_open r b P.pushout

lemma tube_swap_reflect (x t) : P.swap.tube (x, Band.reflect t) = P.tube (x, t) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact (P.swap.tube_neg x t).trans (P.tube_pos x t).symm
  rw [show Band.reflect (Band.neg t) = Band.pos t from Subtype.ext (neg_neg _), P.swap.tube_pos,
      P.tube_neg]
  rfl

lemma tube_swap (x t) : P.swap.tube (x, t) = P.tube (x, Band.reflect t) := by
  have k := P.tube_swap_reflect x (Band.reflect t)
  rw [show Band.reflect (Band.reflect t) = t from Band.reflect.left_inv _] at k; exact k

lemma mem_tube_left (x : X) : P.i x ∈ range P.tube ↔ x ∈ range r.map := by
  constructor
  · rintro ⟨⟨t,v⟩,e⟩; rcases Band.pos_or_neg v with ⟨s,rfl⟩|⟨s,rfl⟩
    · rw [P.tube_pos] at e
      obtain ⟨z, rfl⟩ := (P.pushout.mem_right_iff x).1 ⟨_, e⟩
      exact ⟨_, rfl⟩
    rw [P.tube_neg] at e; exact ⟨_, P.pushout.closed_left.injective e⟩
  rintro ⟨⟨t, v⟩, rfl⟩; exact ⟨_, P.tube_neg t v⟩

lemma range_tube_swap : range P.swap.tube = range P.tube := by
  ext x; constructor
  · rintro ⟨⟨t, v⟩, rfl⟩; exact ⟨_, (P.tube_swap t v).symm⟩
  rintro ⟨⟨t, v⟩, rfl⟩; exact ⟨_, P.tube_swap_reflect t v⟩

-- Smooth structure compatibility, any presentation may be used.
variable {K : OpenManifold n} {R : CollaredManifold X K} {B : CollaredManifold Y K}
  {P}

structure Smooth (P : CollarGluing R.collar B.collar Z) (A : SmoothStructure Z (n+1)) : Prop where
  red : R.inner.domain.atlas.LocalDiffeo A (P.i ∘ R.inner.f)
  blue : B.inner.domain.atlas.LocalDiffeo A (P.j ∘ B.inner.f)
  tube_local : (K.atlas.prod bandAtlas).LocalDiffeo A P.tube

lemma smooth_gluedAtlas (P : CollarGluing R.collar B.collar Z) :
    P.Smooth (CollaredManifold.gluedAtlas R B P.pushout) :=
  ⟨CollaredManifold.left_loc R B P.pushout, CollaredManifold.right_loc R B P.pushout,
      CollaredManifold.collar_loc R B P.pushout⟩

lemma Smooth.flip {P : CollarGluing R.collar B.collar Z} {A : SmoothStructure Z (n+1)}
    (D : P.Smooth A) :
    P.swap.Smooth A := by
  refine ⟨D.blue, D.red, ?_⟩
  rw [show P.swap.tube = P.tube ∘ Prod.map id Band.reflect from funext fun x => P.tube_swap x.1 x.2]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod K.atlas.id_local
      reflection.isLocalDiffeomorph) D.tube_local

end CollarGluing
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
namespace CollarGluing
open Rounding

variable {T X Y Z : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {r : Collar T X} {b : Collar T Y} (P : CollarGluing r b Z)
variable (S : CornerMap)

def roundedTube : T × Square → Z × Half :=
  Prod.map P.tube id ∘ (Homeomorph.prodAssoc T (Gluing.Band : Type) (Half : Type)).symm ∘
    Prod.map id S.map

lemma isOpenEmbedding_roundedTube : IsOpenEmbedding (P.roundedTube S) :=
  (P.isOpenEmbedding_tube.prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.prodAssoc ..).symm.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap S.map.isOpenEmbedding))

def cornerTube (r : Collar T X) : T × Square → X × Half :=
  Prod.map r.map id ∘ (Homeomorph.prodAssoc T (Half : Type) (Half : Type)).symm

lemma isOpenEmbedding_cornerTube : IsOpenEmbedding (cornerTube r) :=
  (r.emb.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodAssoc ..).symm.isOpenEmbedding

def tile : X × Half → Z × Half := by
  classical
  exact fun p => if h : p ∈ range (cornerTube r) then P.roundedTube S h.choose else (P.i p.1, p.2)

lemma tile_cornerTube (x : T × Square) : P.tile S (cornerTube r x) = P.roundedTube S x := by
  rw [tile, dite_eq_left (mem_range_self x)]
  exact congrArg (P.roundedTube S) (isOpenEmbedding_cornerTube.injective
      (mem_range_self _).choose_spec)

lemma tile_collar (x t u) : P.tile S (r.map (x, t), u) =
    (P.tube (x, (S.map (t, u)).1), (S.map (t, u)).2) := P.tile_cornerTube S (x, t, u)

lemma mem_roundedTube (x t) : (x, t) ∈ range (P.roundedTube S) ↔ x ∈ range P.tube := by
  constructor
  · rintro ⟨z, e⟩; exact ⟨_, congrArg Prod.fst e⟩
  rintro ⟨⟨y, v⟩, rfl⟩; obtain ⟨w, h⟩ := S.map.surjective (v, t)
  refine ⟨(y, w), ?_⟩; change (P.tube (y, (S.map w).1), _) = _
  exact congrArg (fun s : Rect => (P.tube (y, s.1), s.2)) h

lemma mem_cornerTube (x : X) (y : Half) : (x, y) ∈ range (cornerTube r) ↔ x ∈ range r.map := by
  constructor
  · rintro ⟨t, e⟩; exact ⟨_, congrArg Prod.fst e⟩
  rintro ⟨⟨i, t⟩, rfl⟩; exact ⟨(i, t, y), rfl⟩

lemma tile_off (x y) (h : x ∉ range r.map) : P.tile S (x, y) = (P.i x, y) := by
  rw [tile, dite_eq_right (fun H => h ((mem_cornerTube ..).1 H))]

lemma tile_inj : Function.Injective (P.tile S) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ k
  by_cases h : x ∈ range r.map <;> by_cases H : y ∈ range r.map
  · obtain ⟨l, e⟩ := (mem_cornerTube x u).2 h; obtain ⟨t, f⟩ := (mem_cornerTube y v).2 H
    rw [← e, ← f, P.tile_cornerTube, P.tile_cornerTube] at k
    exact e.symm.trans (by rw [(P.isOpenEmbedding_roundedTube S).injective k, f])
  · obtain ⟨l, e⟩ := (mem_cornerTube x u).2 h; rw [← e, P.tile_cornerTube, P.tile_off S _ _ H] at k
    exact (H ((P.mem_tube_left y).1 ((P.mem_roundedTube S _ _).1 ⟨l, k⟩))).elim
  · obtain ⟨t, f⟩ := (mem_cornerTube y v).2 H; rw [← f, P.tile_cornerTube, P.tile_off S _ _ h] at k
    exact (h ((P.mem_tube_left x).1 ((P.mem_roundedTube S _ _).1 ⟨t, k.symm⟩))).elim
  rw [P.tile_off S _ _ h, P.tile_off S _ _ H] at k; exact Prod.ext (P.pushout.closed_left.injective (congrArg Prod.fst k)) (congrArg (Prod.snd : Z × Half → _) k)

lemma tile_zero (x) : P.tile S (x, 0) = (P.i x, 0) := by
  by_cases k : x ∈ range r.map
  · obtain ⟨⟨t, s⟩, rfl⟩ := k; rw [P.tile_collar, S.map_red]; exact Prod.ext (P.tube_neg ..).symm.symm rfl
  exact P.tile_off S _ _ k

lemma tile_swap (x t u) : P.swap.tile S.flip (b.map (x, u), t) = P.tile S (r.map (x, t), u) := by
  rw [P.swap.tile_collar, S.flip_apply, P.tile_collar]
  exact Prod.ext (P.tube_swap_reflect ..) rfl

lemma no_overlap_off_collar {x} (h : x ∉ range r.map) {y}
    (H : P.i x = P.j y) : False := by
  obtain ⟨z, H⟩ := (P.pushout.mem_right_iff x).1 ⟨_, H.symm⟩; exact h ⟨_, H⟩

lemma tile_overlap_iff (x y t u) : P.tile S (x, t) = P.swap.tile S.flip (y, u) ↔
    ∃ k, r.map (k, u) = x ∧ b.map (k, t) = y := by
  constructor
  · intro h
    by_cases k : x ∈ range r.map
    · obtain ⟨⟨l, s⟩, rfl⟩ := k
      rw [← P.tile_swap] at h
      obtain ⟨i, j⟩ := Prod.mk.inj ((P.swap.tile_inj S.flip) h)
      exact ⟨l, j ▸ rfl, i⟩
    by_cases a : y ∈ range b.map
    · obtain ⟨⟨l, s⟩, rfl⟩ := a
      rw [P.tile_swap] at h
      obtain ⟨i, -⟩ := Prod.mk.inj ((P.tile_inj S) h); exact (k ⟨(l, u), i.symm⟩).elim
    rw [P.tile_off S _ _ k, P.swap.tile_off S.flip _ _ a] at h
    exact (P.no_overlap_off_collar k (congrArg Prod.fst h)).elim
  rintro ⟨k, rfl, rfl⟩; exact (P.tile_swap S _ _ _).symm

lemma tiles_cover (x : Z × Half) : x ∈ range (P.tile S) ∨ x ∈ range (P.swap.tile S.flip) := by
  rcases x with ⟨x, u⟩
  rcases P.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · by_cases k : x ∈ range r.map
    · obtain ⟨l, e⟩ := (P.mem_roundedTube S _ u).2 ((P.mem_tube_left _).2 k)
      exact Or.inl ⟨_, (P.tile_cornerTube S l).trans e⟩
    exact Or.inl ⟨_, P.tile_off S _ _ k⟩
  by_cases k : x ∈ range b.map
  · obtain ⟨l, e⟩ := (P.swap.mem_roundedTube S.flip _ u).2 ((P.swap.mem_tube_left _).2 k)
    exact Or.inr ⟨_, (P.swap.tile_cornerTube S.flip l).trans e⟩
  exact Or.inr ⟨_, P.swap.tile_off S.flip _ _ k⟩

lemma positive_tile (x t) : (P.tile S (x, t)).2 ≠ 0 ↔ t ≠ 0 ∧ x ∉ range r.boundary := by
  constructor
  · intro H; refine ⟨fun h => ?_, ?_⟩
    · subst t; rw [P.tile_zero] at H; exact H rfl
    rintro ⟨v, rfl⟩; change (P.tile S (r.map (v, 0), t)).2 ≠ 0 at H; rw [P.tile_collar, S.map_blue] at H
    exact H rfl
  rintro ⟨k, h⟩
  by_cases q : x ∈ range r.map
  · obtain ⟨⟨u, y⟩, rfl⟩ := q; obtain ⟨v, rfl⟩ := Band.exists_toHalf ((r.mem_boundary_iff (t := y)).not.1 h)
    obtain ⟨w, rfl⟩ := Band.exists_toHalf k
    rw [P.tile_collar]; change (S.map (includeSquare (v, w))).2 ≠ 0
    rw [← S.map_inner]; exact toHalf_ne_zero _
  rw [P.tile_off S _ _ q]; exact k

variable [CompactSpace T] [T2Space X]

lemma germ_far {x} (t : Half) (h : x ∉ range r.map) :
    P.tile S =ᶠ[𝓝 (x, t)] Prod.map P.i id := by
  obtain ⟨a, hA⟩ := S.flatRed t
  have k : x ∈ (r.truncation a)ᶜ := fun ⟨y, _, e⟩ => h ⟨y, e⟩
  filter_upwards [continuousAt_fst (p := (x, t))
      ((r.isCompact_truncation a).isClosed.isOpen_compl.mem_nhds k),
    continuousAt_snd (p := (x, t)) hA] with z hz hu
  rcases z with ⟨y, z⟩; by_cases E : y ∈ range r.map
  · obtain ⟨⟨i, v⟩, rfl⟩ := E
    rw [P.tile_collar]; change (∀ x : Half, _ ≤ x → _) at hu; rw [hu v (lt_of_not_ge (fun h => hz ((r.mem_truncation_iff ..).2 h))).le]; exact Prod.ext (P.tube_neg i v) rfl
  exact P.tile_off S y z E

lemma isOpenEmbedding_tile : IsOpenEmbedding (P.tile S) := by
  apply isOpenEmbedding_of_map_nhds (P.tile_inj S)
  rintro ⟨x, t⟩
  by_cases k : x ∈ range r.map
  · obtain ⟨a, e⟩ := (mem_cornerTube x t).2 k
    rw [← e]; apply map_nhds_of_comp (f := P.tile S) isOpenEmbedding_cornerTube a
    rw [show P.tile S ∘ cornerTube r = P.roundedTube S from funext (P.tile_cornerTube S),
        P.tile_cornerTube]
    exact (P.isOpenEmbedding_roundedTube S).map_nhds_eq _
  refine map_nhds_congr ?_ (P.germ_far S _ k).symm
  have k' : x ∈ (range r.boundary)ᶜ := by rintro ⟨z,E⟩; exact k ⟨_,E⟩
  let V : Type := ↥((range r.boundary)ᶜ : Set X)
  let w : V := ⟨x, k'⟩
  have U := r.closed.isOpen_compl.isOpenEmbedding_subtypeVal
  have K :=
    P.pushout.isOpenEmbedding_off_seam (show IsOpenEmbedding ((Subtype.val : V → X)) from U)
      (fun z : V => z.2)
  exact map_nhds_of_comp (f := Prod.map P.i id) (U.prodMap (IsOpenEmbedding.id
        (X := (Half : Type)))) (w, t)
    ((K.prodMap IsOpenEmbedding.id).map_nhds_eq (w, t))

end CollarGluing
end

end OAI.Geometry.Manifold.Gluing

/-! The common tilt model matches the smooth sectors of the two different interiors. -/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold Rounding
open scoped ContDiff
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}
variable {K : OpenManifold n} {R : CollaredManifold X K} {B : CollaredManifold Y K}
variable (P : CollarGluing R.collar B.collar Z) (S : CornerMap)

def includePositive (Z : Type) : Z × OpenUnit → Z × Half := Prod.map id toHalf

lemma isOpenEmbedding_includePositive : IsOpenEmbedding (includePositive Z) :=
  IsOpenEmbedding.id.prodMap isOpenEmbedding_toHalf

abbrev InnerStrip (R : CollaredManifold X K) := R.inner.domain.X × OpenUnit

lemma tile_inner_positive (x : InnerStrip R) :
    P.tile S (R.inner.f x.1, toHalf x.2) ∈ range (includePositive Z) := by
  let z := P.tile S (R.inner.f x.1, toHalf x.2)
  obtain ⟨y, h⟩ :=
    Band.exists_toHalf ((P.positive_tile S (R.inner.f x.1) _).2 ⟨toHalf_ne_zero x.2,
          R.inner_not_boundary x.1⟩)
  exact ⟨(z.1, y), Prod.ext rfl h⟩

def innerTile (x : InnerStrip R) := (P.tile_inner_positive S x).choose

lemma map_innerTile (x : InnerStrip R) :
    includePositive Z (P.innerTile S x) = P.tile S (R.inner.f x.1, toHalf x.2) :=
  (P.tile_inner_positive S x).choose_spec

lemma mem_innerTile (x : Z × OpenUnit) (h : includePositive Z x ∈ range (P.tile S)) :
    x ∈ range (P.innerTile S) := by
  obtain ⟨⟨u, v⟩, e⟩ := h
  obtain ⟨i, j⟩ := (P.positive_tile S u v).1 (by rw [e]; exact toHalf_ne_zero _)
  obtain ⟨v, rfl⟩ := Band.exists_toHalf i; obtain ⟨u, rfl⟩ := (R.mem_inner_iff _).2 j
  exact ⟨(u, v), isOpenEmbedding_includePositive.injective ((P.map_innerTile S (u, v)).trans e)⟩

lemma innerTiles_cover (x : Z × OpenUnit) :
    x ∈ range (P.innerTile S) ∨ x ∈ range (P.swap.innerTile S.flip) :=
  (P.tiles_cover S (includePositive Z x)).imp (P.mem_innerTile S x) (P.swap.mem_innerTile S.flip x)

variable [T2Space X] [CompactSpace K.X]

omit [T2Space X] [CompactSpace K.X] in
lemma innerTile_collar (x : K.X) (u v : OpenUnit) : P.innerTile S (R.innerCollar (x, u), v) =
    (P.tube (x, (S.inner (u, v)).1), (S.inner (u, v)).2) := by
  apply isOpenEmbedding_includePositive.injective; rw [P.map_innerTile]

  exact calc
    P.tile S (R.inner.f (R.innerCollar (x, u)), toHalf v) = _ := congrArg (fun c => P.tile S (c, toHalf v)) (R.map_innerCollar _)
    _ = _ := P.tile_collar S x (toHalf u) (toHalf v)
    _ = _ := congrArg (fun w : Rect => (P.tube (x, w.1), w.2)) (S.map_inner (u, v)).symm

lemma innerTile_off (p : R.inner.domain.X) (v : OpenUnit) (h : R.inner.f p ∉ range R.collar.map) :
    P.innerTile S =ᶠ[𝓝 (p, v)] Prod.map (P.i ∘ R.inner.f) id := by
  let Q := Prod.map R.inner.f toHalf
  have K : Continuous Q := R.inner.open_emb.continuous.prodMap isOpenEmbedding_toHalf.continuous
  filter_upwards [K.continuousAt (x := (p, v)) (P.germ_far S (toHalf v) h)] with w hw
  exact isOpenEmbedding_includePositive.injective ((P.map_innerTile S w).trans hw)

theorem innerTile_local (A : SmoothStructure Z (n+1)) (D : P.Smooth A) :
    (R.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo (A.prod unitIntervalAtlas)
      (P.innerTile S) := by
  rintro ⟨x, v⟩
  by_cases h : R.inner.f x ∈ range R.collar.map
  · obtain ⟨⟨z, u⟩, e⟩ := h
    obtain ⟨u, rfl⟩ :=
      Band.exists_toHalf (show u ≠ 0 from fun H => R.inner_not_boundary x
          ⟨z, (congrArg (fun t => R.collar.map (z, t)) H.symm).trans e⟩)
    obtain rfl : R.innerCollar (z, u) = x :=
      R.inner.open_emb.injective ((R.map_innerCollar _).trans e)
    refine SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        (R.innerCollar_local (z, u)) (unitIntervalAtlas.id_local v)) ?_
    let α :=
      Diffeomorph.prodAssoc K.atlas.I unitIntervalAtlas.I unitIntervalAtlas.I K.X (OpenUnit : Type)
        (OpenUnit : Type) ∞
    let β :=
      (Diffeomorph.prodAssoc K.atlas.I bandAtlas.I unitIntervalAtlas.I K.X (Gluing.Band : Type)
          (OpenUnit : Type) ∞).symm
    let d :=
      α.trans (((Diffeomorph.refl K.atlas.I K.X ∞).prodCongr (show Diffeomorph
              (unitIntervalAtlas.I.prod unitIntervalAtlas.I) (bandAtlas.I.prod unitIntervalAtlas.I)
              (↥OpenUnit × ↥OpenUnit) (↥Gluing.Band × ↥OpenUnit) ∞ from S.inner)).trans β)
    have k :
        ((K.atlas.prod unitIntervalAtlas).prod unitIntervalAtlas).LocalDiffeo
          ((K.atlas.prod bandAtlas).prod unitIntervalAtlas) d :=
      d.isLocalDiffeomorph
    rw [show P.innerTile S ∘ Prod.map R.innerCollar id = Prod.map P.tube id ∘
        d from funext fun w => P.innerTile_collar ..]
    exact SmoothStructure.LocalDiffeo.comp k (SmoothStructure.LocalDiffeo.prod D.tube_local
        unitIntervalAtlas.id_local) _
  exact SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
    ((SmoothStructure.LocalDiffeo.prod D.red unitIntervalAtlas.id_local) (x, v))
    (P.innerTile_off S x v h).symm

end

end OAI.Geometry.Manifold.Gluing.CollarGluing

namespace OAI.Geometry.Manifold.Gluing

open Function _root_.Topology TopologicalSpace Set Filter _root_.Manifold
open scoped ContDiff
noncomputable section
namespace CollarGluing
open Rounding
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {n : ℕ}
variable {K : OpenManifold n} {R : CollaredManifold X K} {B : CollaredManifold Y K}
variable (P : CollarGluing R.collar B.collar Z) (S : CornerMap) [T2Space X] [CompactSpace K.X]
variable {A : SmoothStructure Z (n+1)}

abbrev WithBoundary (M : Type) [TopologicalSpace M] {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (A : SmoothStructure Z n) :=
  CollaredManifold M (OpenManifold.mk Z A)

def faceCollar (T : Collar Z M) : Collar X M where
  map := T.map ∘ P.tile S
  emb := T.emb.comp (P.isOpenEmbedding_tile S)
  closed := by
    rw [show (T.map ∘ P.tile S) ∘ zeroSection = T.boundary ∘ P.i from funext fun x => congrArg _
        (P.tile_zero S x)]
    exact (T.isClosedEmbedding_boundary.comp P.pushout.closed_left).isClosed_range

lemma faceCollar_boundary (T : Collar Z M) (x) :
    (P.faceCollar S T).boundary x = T.boundary (P.i x) :=
  congrArg _ (P.tile_zero S x)

lemma faceCollar_local (T : WithBoundary M A) (D : P.Smooth A) (k : InnerStrip R → T.inner.domain.X)
    (h : ∀ x,
    T.inner.f (k x) = (P.faceCollar S T.collar).map (R.inner.f x.1, toHalf x.2)) :
    (R.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo T.inner.domain.atlas k := by
  have hi : k = T.innerCollar ∘ P.innerTile S := by
    funext x; apply T.inner.open_emb.injective; rw [h]; apply Eq.symm
    exact (T.map_innerCollar (P.innerTile S x)).trans (congrArg T.collar.map (P.map_innerTile S x))
  rw [hi]; exact SmoothStructure.LocalDiffeo.comp (P.innerTile_local S A D) T.collar_local

variable [T2Space Y]

def cornerCollars (T : Collar Z M) : CornerCollars M R.collar B.collar where
  red := P.faceCollar S T
  blue := P.swap.faceCollar S.flip T
  overlap_iff x y t u := by
    change T.map _ = T.map _ ↔ _
    exact T.emb.injective.eq_iff.trans (P.tile_overlap_iff ..)

theorem faces_cornerCollars (T : Collar Z M) : (P.cornerCollars S T).faces = range T.boundary := by
  change range (P.faceCollar S T).boundary ∪ range (P.swap.faceCollar S.flip T).boundary = _
  rw [show (P.faceCollar S T).boundary = _ from (funext (P.faceCollar_boundary S T) : _ =
        T.boundary ∘ P.i),
    show (P.swap.faceCollar S.flip T).boundary =
      _ from (funext (P.swap.faceCollar_boundary S.flip T) : _ = T.boundary ∘ P.j),
    range_comp, range_comp, ← image_union,
    show range P.i ∪ range P.j = Set.univ from eq_univ_iff_forall.2 P.pushout.onto, image_univ]

def splitCorner (T : WithBoundary M A) (D : P.Smooth A) : Corner M R B where
  toCornerCollars := P.cornerCollars S T.collar
  inner := T.inner
  range_iff x := T.mem_inner_iff x |>.trans (by rw [P.faces_cornerCollars])
  red_local := P.faceCollar_local S T D _ (fun x => T.inner.map_pull ..)
  blue_local := P.swap.faceCollar_local S.flip T D.flip _ (fun x => T.inner.map_pull ..)

def rounding (L : Corner M R B) (x : Z × Half) : M := by
  classical
  exact if h : x ∈ range (P.tile S) then L.red.map h.choose else
    L.blue.map (((P.tiles_cover S x).resolve_left h).choose)

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma rounding_red (L : Corner M R B) (x : X × Half) :
    P.rounding S L (P.tile S x) = L.red.map x := by
  rw [rounding, dite_eq_left (mem_range_self _)]
  exact congrArg L.red.map (P.tile_inj S (mem_range_self _).choose_spec)

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma collar_eq_iff_tile_eq (L : Corner M R B) (x : X × Half) (y : Y × Half) :
    L.red.map x = L.blue.map y ↔ P.tile S x = P.swap.tile S.flip y :=
  (L.overlap_iff x.1 y.1 x.2 y.2).trans (P.tile_overlap_iff ..).symm

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma rounding_blue (L : Corner M R B) (x : Y × Half) :
    P.rounding S L (P.swap.tile S.flip x) = L.blue.map x := by
  by_cases k : P.swap.tile S.flip x ∈ range (P.tile S)
  · obtain ⟨a, H⟩ := k; rw [← H, P.rounding_red]; exact (P.collar_eq_iff_tile_eq ..).2 H
  rw [rounding, dite_eq_right k]
  exact congrArg L.blue.map (P.swap.tile_inj S.flip ((P.tiles_cover S _).resolve_left
        k).choose_spec)

lemma rounding_emb (L : Corner M R B) : IsOpenEmbedding (P.rounding S L) := by
  apply isOpenEmbedding_of_map_nhds
  · intro x y e; rcases P.tiles_cover S x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases P.tiles_cover S y with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [rounding_red,rounding_blue] at e
    · exact congrArg _ (L.red.emb.injective e)
    · exact (P.collar_eq_iff_tile_eq ..).1 e
    · exact ((P.collar_eq_iff_tile_eq ..).1 e.symm).symm
    exact congrArg _ (L.blue.emb.injective e)
  intro x; rcases P.tiles_cover S x with ⟨x,rfl⟩|⟨x,rfl⟩
  · apply map_nhds_of_comp (P.isOpenEmbedding_tile S) x
    rw [show P.rounding S L ∘ P.tile S = L.red.map from funext fun x => (P.rounding_red S L x),
        P.rounding_red]
    exact L.red.emb.map_nhds_eq _
  apply map_nhds_of_comp (P.swap.isOpenEmbedding_tile S.flip) x
  rw [show P.rounding S L ∘ P.swap.tile S.flip = L.blue.map from funext
      fun x => (P.rounding_blue S L x), P.rounding_blue]
  exact L.blue.emb.map_nhds_eq _

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma rounding_left_zero (L : Corner M R B) (x) : P.rounding S L (P.i x, 0) = L.red.boundary x := by
  rw [← P.tile_zero S x, P.rounding_red]; rfl

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma rounding_right_zero (L : Corner M R B) (x) :
    P.rounding S L (P.j x, 0) = L.blue.boundary x := by
  rw [← (show P.swap.tile S.flip (x, 0) = (P.j x, 0) from P.swap.tile_zero S.flip x), P.rounding_blue]; rfl

omit [T2Space X] [CompactSpace K.X] [T2Space Y] in
lemma range_boundary_rounding (L : Corner M R B) :
    range (P.rounding S L ∘ zeroSection) = L.toCornerCollars.faces := by
  ext x; constructor
  · rintro ⟨a,rfl⟩; rcases P.pushout.onto a with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact Or.inl ⟨_, (P.rounding_left_zero S L a).symm⟩
    · exact Or.inr ⟨_, (P.rounding_right_zero S L a).symm⟩
  rintro (⟨a,rfl⟩|⟨a,rfl⟩)
  · exact ⟨_, P.rounding_left_zero S L a⟩
  exact ⟨_, P.rounding_right_zero S L a⟩

def roundedCollar (L : Corner M R B) : Collar Z M :=
  ⟨P.rounding S L, P.rounding_emb S L, by rw [P.range_boundary_rounding]; exact L.toCornerCollars.isClosed_faces⟩

lemma mem_inner_rounded (L : Corner M R B) (x) :
    x ∈ range L.inner.f ↔ x ∉ range (P.roundedCollar S L).boundary := by
  rw [L.range_iff, ← P.range_boundary_rounding S L]; rfl

theorem roundedCollar_local (L : Corner M R B) (D : P.Smooth A)
    (k : Z × OpenUnit → L.inner.domain.X)
    (H : ∀ x, L.inner.f (k x) = (P.roundedCollar S L).inside x) :
    (A.prod unitIntervalAtlas).LocalDiffeo L.inner.domain.atlas k := by
  intro z; rcases P.innerTiles_cover S z with ⟨z,rfl⟩|⟨z,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (P.innerTile_local S A D z)
    rw [show k ∘ P.innerTile S = L.innerCollar by
      funext x
      apply L.inner.open_emb.injective
      change L.inner.f (k (P.innerTile S x)) = _
      rw [H]
      exact (congrArg (P.rounding S L) (P.map_innerTile S x)).trans ((P.rounding_red ..).trans (L.map_innerCollar x).symm)]
    exact L.local_innerCollar z
  apply SmoothStructure.LocalDiffeoAt.cancel_right (P.swap.innerTile_local S.flip A D.flip z)
  rw [show k ∘ P.swap.innerTile S.flip = L.swap.innerCollar by
    funext x; apply L.inner.open_emb.injective
    change L.inner.f (k (P.swap.innerTile S.flip x)) = _
    rw [H]
    exact (congrArg (P.rounding S L) (P.swap.map_innerTile S.flip x)).trans ((P.rounding_blue ..).trans (L.swap.map_innerCollar x).symm)]
  exact L.swap.local_innerCollar z

def roundCorner (L : Corner M R B) (A : SmoothStructure Z (n+1)) (D : P.Smooth A) :
    WithBoundary M A where
  collar := P.roundedCollar S L
  inner := L.inner
  mem_inner_iff := P.mem_inner_rounded S L
  collar_local := P.roundedCollar_local S L D _ (fun _ => L.inner.map_pull ..)

/-- Use the welded atlas to compute the output shape, and round as given. -/
def standardRounding (L : Corner M R B) : WithBoundary M (R.gluedAtlas B P.pushout) :=
  P.roundCorner standard L _ P.smooth_gluedAtlas

abbrev canonical (L : CollaredManifold X K) (R : CollaredManifold Y K) :
    CollarGluing L.collar R.collar (L.collar.span R.collar).Pushout :=
  ⟨(L.collar.span R.collar).inl, (L.collar.span R.collar).inr, (L.collar.span R.collar).isPushout⟩

end CollarGluing
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y Z X' Y' Z' : Type} [TopologicalSpace X] [TopologicalSpace X']
 [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] [TopologicalSpace Z']
 {n : ℕ}
variable {R : OpenManifold n} {B : CollaredManifold X R} {C : CollaredManifold Y R}
  {P : CollarGluing B.collar C.collar Z}
 {R' : OpenManifold n} {B' : CollaredManifold X' R'} {C' : CollaredManifold Y' R'}
   {P' : CollarGluing B'.collar C'.collar Z'}
 {e : R.atlas.Diffeo R'.atlas} {f : X ≃ₜ X'} {g : Y ≃ₜ Y'}

namespace CollaredManifold
/-- Diffeomorphic on interiors, preserving collar germ. -/
structure PreservesCollarGerm (B : CollaredManifold X R) (B' : CollaredManifold X' R')
    (e : R.atlas.Diffeo R'.atlas)
    (f : X ≃ₜ X') : Prop where
  map_collar_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x, f (B.collar.map (x, t)) = B'.collar.map (e x, t)
  exists_innerDiffeo : ∃ g : B.inner.domain.atlas.Diffeo B'.inner.domain.atlas, ∀ x, B'.inner.f (g x) = f (B.inner.f x)

namespace PreservesCollarGerm
variable (J : B.PreservesCollarGerm B' e f)
include J
lemma map_boundary (x) : f (B.collar.boundary x) = B'.collar.boundary (e x) :=
  J.map_collar_germ.self_of_nhds x

lemma symm : B'.PreservesCollarGerm B e.symm f.symm := by
  refine ⟨?_, ?_⟩
  · filter_upwards [J.map_collar_germ] with t ht x
    apply f.injective
    rw [Homeomorph.apply_symm_apply, ht, Diffeomorph.apply_symm_apply]
  obtain ⟨g, h⟩ := J.exists_innerDiffeo
  refine ⟨g.symm, fun x => f.injective ?_⟩
  rw [← h, Homeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

def innerDiffeo := J.exists_innerDiffeo.choose

lemma map_innerDiffeo (x) : B'.inner.f (J.innerDiffeo x) = f (B.inner.f x) :=
  J.exists_innerDiffeo.choose_spec _

end PreservesCollarGerm

lemma PreservesCollar.preservesGerm (h : B.PreservesCollar B' e f) : B.PreservesCollarGerm B' e f :=
  ⟨Eventually.of_forall fun _ _ => h.map_collar .., h.exists_innerDiffeo⟩

end CollaredManifold
namespace CollarGluing
variable (P P') (L : B.PreservesCollarGerm B' e f) (U : C.PreservesCollarGerm C' e g)
include L U
private theorem compat_boundary (x : R.X) :
    P'.i (f (B.collar.boundary x)) = P'.j (g (C.collar.boundary x)) := by
 rw [L.map_boundary, U.map_boundary]; exact P'.pushout.commutes (e x)

private def glueMap : Z → Z' := P.pushout.desc (P'.i ∘ f) (P'.j ∘ g)

omit L U in
private theorem glueMap_left (x) : glueMap (f := f) (g := g) P P' (P.i x) = P'.i (f x) :=
  P.pushout.desc_left _

private theorem glueMap_right (x) : glueMap (f := f) (g := g) P P' (P.j x) = P'.j (g x) :=
  P.pushout.desc_right (compat_boundary (P' := P') L U) _

private theorem glueMap_bijective : Bijective (glueMap (f := f) (g := g) P P') := by
  let t := glueMap (f := f.symm) (g := g.symm) P' P
  have ti (x) : t (P'.i x) = P.i (f.symm x) := glueMap_left ..
  have tj (x) : t (P'.j x) = P.j (g.symm x) := glueMap_right P' P L.symm U.symm x
  constructor
  · refine LeftInverse.injective (g := t) ?_
    intro x
    rcases P.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [glueMap_left, ti, Homeomorph.symm_apply_apply]
    · rw [glueMap_right P P' L U, tj, Homeomorph.symm_apply_apply]
  intro x; rcases P'.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact ⟨P.i (f.symm x), (glueMap_left P P' _).trans (congrArg P'.i (f.apply_symm_apply x))⟩
  · exact ⟨P.j (g.symm x), (glueMap_right P P' L U _).trans (congrArg P'.j (g.apply_symm_apply x))⟩

omit L U in
private def absHeight (t : Band) : Half := ⟨|t.val|, abs_nonneg _, abs_lt.mpr t.2⟩

omit L U in
private lemma absHeight_pos (t : Half) : absHeight (Band.pos t) = t :=
  Subtype.ext (abs_of_nonneg t.2.1)

omit L U in
private lemma absHeight_neg (t : Half) : absHeight (Band.neg t) = t :=
  Subtype.ext ((abs_neg t.val).trans (abs_of_nonneg t.2.1))

private theorem glueMap_tube_germ (x : R.X) :
    glueMap (f := f) (g := g) P P' ∘ P.tube =ᶠ[𝓝 (x, (0 : Band))] P'.tube ∘ Prod.map e id := by
  have ct : Continuous (absHeight ∘ Prod.snd : R.X × Band → Half) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd |>.abs) _
  have nt : Tendsto (absHeight ∘ Prod.snd) (𝓝 (x, (0 : Band))) (𝓝 (0 : Half)) := by
    have h := ct.continuousAt (x := (x, (0 : Band)))
    change Tendsto _ _ (𝓝 (absHeight (Band.pos 0))) at h
    rwa [absHeight_pos] at h
  filter_upwards [nt.eventually L.map_collar_germ, nt.eventually U.map_collar_germ] with y hl hu
  rcases y with ⟨y, t⟩
  change glueMap (f := f) (g := g) P P' (P.tube (y, t)) = P'.tube (e y, t)
  change ∀ z, f (B.collar.map (z, absHeight t)) = B'.collar.map (e z, absHeight t) at hl
  change ∀ z, g (C.collar.map (z, absHeight t)) = C'.collar.map (e z, absHeight t) at hu
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [absHeight_pos] at hu
    rw [P.tube_pos, glueMap_right P P' L U, hu, P'.tube_pos]
  rw [absHeight_neg] at hl
  rw [P.tube_neg, glueMap_left, hl, P'.tube_neg]

variable {A : SmoothStructure Z (n+1)} {A' : SmoothStructure Z' (n+1)} (h : P.Smooth A)
  (h' : P'.Smooth A')
include h h'
private theorem glueMap_local : A.LocalDiffeo A' (glueMap (f := f) (g := g) P P') := by
  intro z
  by_cases K : ∃ x, (P.i ∘ B.inner.f) x = z
  · obtain ⟨x, rfl⟩ := K
    change A.LocalDiffeoAt A' _ ((P.i ∘ B.inner.f) x)
    apply SmoothStructure.LocalDiffeoAt.cancel_right (h.red x)
    have w : glueMap (f := f) (g := g) P P' ∘ (P.i ∘ B.inner.f) =
        (P'.i ∘ B'.inner.f) ∘ L.innerDiffeo := by
      funext x; change glueMap P P' (P.i (B.inner.f x)) = P'.i (B'.inner.f (L.innerDiffeo x)); rw [glueMap_left, L.map_innerDiffeo]
    rw [w]
    exact SmoothStructure.LocalDiffeo.comp L.innerDiffeo.isLocalDiffeomorph h'.red x
  by_cases Q : ∃ x, (P.j ∘ C.inner.f) x = z
  · obtain ⟨x, rfl⟩ := Q
    change A.LocalDiffeoAt A' _ ((P.j ∘ C.inner.f) x)
    apply SmoothStructure.LocalDiffeoAt.cancel_right (h.blue x)
    have w : glueMap (f := f) (g := g) P P' ∘ (P.j ∘ C.inner.f) =
        (P'.j ∘ C'.inner.f) ∘ U.innerDiffeo := by
      funext x; change glueMap P P' (P.j (C.inner.f x)) = P'.j (C'.inner.f (U.innerDiffeo x)); rw [glueMap_right P P' L U, U.map_innerDiffeo]
    rw [w]
    exact SmoothStructure.LocalDiffeo.comp U.innerDiffeo.isLocalDiffeomorph h'.blue x
  have rz : ∃ x : R.X, P.tube (x, 0) = z := by
    rcases P.pushout.onto z with ⟨b,rfl⟩|⟨c,rfl⟩
    · rcases B.inner_or_boundary b with ⟨u,rfl⟩|⟨x,rfl⟩
      · exact (K ⟨u, rfl⟩).elim
      exact ⟨_, P.tube_zero _⟩
    rcases C.inner_or_boundary c with ⟨u,rfl⟩|⟨x,rfl⟩
    · exact (Q ⟨u, rfl⟩).elim
    exact ⟨_, (P.tube_zero _).trans (P.pushout.commutes x)⟩
  obtain ⟨x, rfl⟩ := rz
  apply SmoothStructure.LocalDiffeoAt.cancel_right (h.tube_local (x, 0))
  exact SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.prod e.isLocalDiffeomorph bandAtlas.id_local) h'.tube_local
      (x, 0))
    (glueMap_tube_germ P P' L U x).symm

def glueDiffeo : A.Diffeo A' := IsLocalDiffeomorph.diffeomorphOfBijective
  (glueMap_local P P' L U h h') (glueMap_bijective P P' L U)

theorem glueDiffeo_left (x) : glueDiffeo P P' L U h h' (P.i x) = P'.i (f x) := glueMap_left ..

theorem glueDiffeo_right (x) : glueDiffeo P P' L U h h' (P.j x) = P'.j (g x) :=
  glueMap_right P P' L U x

end CollarGluing
end

end OAI.Geometry.Manifold.Gluing
