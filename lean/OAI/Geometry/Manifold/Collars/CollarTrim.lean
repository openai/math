import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
Trimming along an open part of the boundary gives a collared piece. A shortening of collar depth
realizes the compression of its interior.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting TangentOrientation
open Set Function Filter _root_.Topology

variable {n : ℕ}

/-- A placement respecting a cuff chart on a full positive width. -/
structure ProductEmbedding (M N : CollaredPiece n) where
  point : M.X → N.X
  inside : M.inside.X → N.inside.X
  cuff : M.bd.X → N.bd.X
  inj : Injective point
  pos : Orientation.PreservesOrientation M.inside.orientation N.inside.orientation inside
  read : ∀ x, point (M.interiorInclusion x) = N.interiorInclusion (inside x)
  loc : M.bd.atlas.LocalDiffeo N.bd.atlas cuff
  meets : ∃ d : Half, 0 < d ∧ ∀ x y t, t ≤ d →
    (point x = N.collar y t ↔ ∃ z, x = M.collar z t ∧ y = cuff z)

namespace ProductEmbedding
variable {M N : CollaredPiece n} (p : ProductEmbedding M N)

lemma inside_inj : Injective p.inside := by
  intro x y e
  apply M.body.inner.open_emb.injective
  exact p.inj ((p.read x).trans ((congrArg N.interiorInclusion e).trans (p.read y).symm))

lemma map_boundary (x) :
    p.point (M.body.collar.boundary x) = N.body.collar.boundary (p.cuff x) :=
  let ⟨_, d, h⟩ := p.meets
  (h _ _ 0 d.le).mpr ⟨x, rfl, rfl⟩

lemma cuff_inj : Injective p.cuff := by
  intro x y e
  apply M.body.collar.isClosedEmbedding_boundary.injective
  apply p.inj
  rw [p.map_boundary, p.map_boundary, e]

lemma cuff_pos :
    Orientation.PreservesOrientation M.orientedBoundary.orientation N.orientedBoundary.orientation
      p.cuff := by
  obtain ⟨d, hd, h⟩ := p.meets
  obtain ⟨u, hu, l⟩ := exists_between (show 0 < d.val from hd)
  let t : OpenUnit := ⟨u, hu, l.trans d.2.2⟩
  refine Orientation.positive_of fun x => Orientation.positiveAt_boundary M.cell.toRegionOver
    N.cell.toRegionOver
    (t := t) (p.loc x) (p.pos.pointwise _) ?_
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt
    (gt_mem_nhds l)] with ⟨y, v⟩ hv
  change p.inside (M.body.innerCollar _) = N.body.innerCollar _
  apply N.body.inner.open_emb.injective
  refine (p.read _).symm.trans ?_
  unfold CollaredPiece.interiorInclusion
  rw [M.body.map_innerCollar, N.body.map_innerCollar]
  exact (h _ _ (toHalf v) (le_of_lt hv)).mpr ⟨y, rfl, rfl⟩

lemma emb : IsOpenEmbedding p.point := by
  suffices e : ∀ x, Filter.map p.point (𝓝 x) = 𝓝 (p.point x) from
    .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.mpr fun x => (e x).le) p.inj
      (isOpenMap_iff_nhds_le.mpr fun x => (e x).ge)
  intro x
  rcases M.body.inner_or_boundary x with ⟨u,rfl⟩ | ⟨y,rfl⟩
  · have e : p.point ∘ M.body.inner.f = N.body.inner.f ∘ p.inside :=
      funext p.read
    rw [← M.body.inner.open_emb.map_nhds_eq u, Filter.map_map, e]
    exact ((N.body.inner.open_emb.comp
      (SmoothStructure.LocalDiffeo.isOpenEmbedding p.pos.regular p.inside_inj)).map_nhds_eq u).trans
      (congrArg nhds (p.read u).symm)
  · obtain ⟨d, l, h⟩ := p.meets
    have e : p.point ∘ M.body.collar.map =ᶠ[𝓝 (y, 0)]
        N.body.collar.map ∘ Prod.map p.cuff id := by
      filter_upwards [continuous_snd.continuousAt (gt_mem_nhds l)] with ⟨z, t⟩ ht
      exact (h _ _ _ (le_of_lt ht)).mpr ⟨z, rfl, rfl⟩
    rw [p.map_boundary]
    change Filter.map p.point (𝓝 (M.body.collar.map (y, 0))) = _
    rw [← M.body.collar.emb.map_nhds_eq, Filter.map_map, Filter.map_congr e]
    exact (N.body.collar.emb.comp
      ((SmoothStructure.LocalDiffeo.isOpenEmbedding p.loc p.cuff_inj).prodMap IsOpenEmbedding.id)).map_nhds_eq ..

def level : CollarEmbedding M N where
  f := p.point
  inside := ⟨p.inside, p.pos, p.inside_inj⟩
  boundaryEmbedding := ⟨p.cuff, p.cuff_pos, p.cuff_inj⟩
  embedding := p.emb
  interior := funext p.read
  meets := p.meets

end ProductEmbedding

end

end OAI.Geometry.Manifold.Collars

/-! ## Shortening collar scale -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting TangentOrientation
open Set Function Filter _root_.Topology

structure CollarProfile extends IncreasingDiffeo where
  apply_one_le_one : fn 1 ≤ 1
  zero : fn 0 = 0
  near : ∃ a : ℝ, 0 < a ∧ ∀ x ≤ a, fn x = x

namespace CollarProfile
variable (p : CollarProfile)

def full : CollarProfile where
  toIncreasingDiffeo := .refl
  apply_one_le_one := le_rfl
  zero := rfl
  near := ⟨1, by norm_num, fun _ _ => rfl⟩

lemma shortening (d : Half) (h : 0 < d) :
    ∃ p : CollarProfile, p.fn 1 = d.val := by
  obtain ⟨a, l, r⟩ := exists_between (show 0 < d.val from h)
  obtain ⟨p, lo, hi⟩ := IncreasingDiffeo.refl.splice' (IncreasingDiffeo.translate (d.val - 1))
    (r.trans d.2.2) (by change a < 1 + (d.val - 1); linarith)
  have hd : p 1 = d.val := (hi 1 le_rfl).trans (by change 1 + _ = _; ring)
  exact ⟨⟨p, le_trans hd.le d.2.2.le, lo _ l.le, a, l, lo⟩, hd⟩

def scale (t : Half) : Half :=
  ⟨p.fn t.val,
    (p.zero.ge.trans (p.toIncreasingDiffeo.mono t.2.1)),
    (p.toIncreasingDiffeo.strict t.2.2).trans_le p.apply_one_le_one⟩

lemma scale_zero : p.scale 0 = 0 := Subtype.ext p.zero

lemma strict : StrictMono p.scale :=
  fun _ _ h => p.toIncreasingDiffeo.strict h

lemma range_scale (t : Half) :
    t ∈ range p.scale ↔ t.val < p.fn 1 := by
  refine ⟨by rintro ⟨t, rfl⟩; exact p.toIncreasingDiffeo.strict t.2.2, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := p.toIncreasingDiffeo.onto t.val
  have l := p.toIncreasingDiffeo.strict.le_iff_le.mp ((p.zero.le.trans t.2.1).trans hu.ge)
  rw [← hu] at h
  exact ⟨⟨u, l, p.toIncreasingDiffeo.strict.lt_iff_lt.mp h⟩, Subtype.ext hu⟩

lemma emb : IsOpenEmbedding p.scale := by
  have e : IsEmbedding p.scale :=
    IsEmbedding.of_comp
      ((p.toIncreasingDiffeo.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
      (p.toIncreasingDiffeo.iso.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  refine ⟨e, ?_⟩
  rw [show range p.scale = {t | t.val < p.fn 1} from Set.ext p.range_scale]
  exact isOpen_lt continuous_subtype_val continuous_const

lemma depth (d : Half) (hd : 0 < d) :
    ∃ b, 0 < b ∧ b ≤ d ∧ ∀ t ≤ b, p.scale t = t := by
  obtain ⟨a, ha, h⟩ := p.near
  refine ⟨⟨min a d.val, le_min ha.le d.2.1, lt_of_le_of_lt (min_le_right ..) d.2.2⟩,
    lt_min ha hd, min_le_right a d.val, ?_⟩
  intro t ht
  exact Subtype.ext (h _ (le_trans (show t.val ≤ _ from ht) (min_le_left a d.val)))

def pos (t : OpenUnit) : OpenUnit :=
  ⟨p.fn t.val, p.zero.ge.trans_lt (p.toIncreasingDiffeo.strict t.2.1),
    (p.toIncreasingDiffeo.strict t.2.2).trans_le p.apply_one_le_one⟩

lemma loc : unitIntervalAtlas.LocalDiffeo unitIntervalAtlas p.pos :=
  fun t => SmoothStructure.cancel_left (localDiffeo_val _ _ (p.pos t)) Subtype.val_injective
    (SmoothStructure.LocalDiffeo.comp (localDiffeo_val 0 1) p.toIncreasingDiffeo.positive.regular t)

end CollarProfile

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting TangentOrientation
open Set Function Filter _root_.Topology

variable {n : ℕ}

structure CollarTrim (A : OpenManifold n) (M : CollaredPiece n) where
  boundaryMap : A.X → M.bd.X
  loc : A.atlas.LocalDiffeo M.bd.atlas boundaryMap
  inj : Injective boundaryMap
  depth : Half
  depth_pos : 0 < depth
  profile : CollarProfile
  fit : profile.fn 1 ≤ depth.val ∨ IsClosed (range boundaryMap)

namespace CollarTrim
variable {A : OpenManifold n} {M : CollaredPiece n} (p : CollarTrim A M)

lemma boundaryMapEmb : IsOpenEmbedding p.boundaryMap :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding p.loc p.inj

def retained : Set M.X :=
  {x | ∀ y t, x = M.collar y t → t ≤ p.depth → y ∈ range p.boundaryMap}

lemma retained_iff (y u) :
    M.collar y u ∈ p.retained ↔ (u ≤ p.depth → y ∈ range p.boundaryMap) := by
  constructor
  · exact fun h => h y u rfl
  · intro h z t e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.body.collar.emb.injective e)
    exact h

lemma closed {s : Set M.bd.X} (hs : IsClosed s) (u : Half) :
    IsClosed (M.body.collar.map '' (s ×ˢ Iic u)) := by
  suffices M.body.collar.map '' (s ×ˢ Iic u) =
      (M.body.collar.map '' {q | q.2.val ≤ u.val}) \
        (M.body.collar.map '' (sᶜ ×ˢ univ)) by
    rw [this]
    exact (M.cell.proper u).inter
      (M.body.collar.emb.isOpenMap _ (hs.isOpen_compl.prod isOpen_univ)).isClosed_compl
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact ⟨⟨_, ht, rfl⟩, by rw [M.body.collar.emb.injective.mem_set_image]; exact fun h => h.1 hy⟩
  · rintro ⟨⟨⟨y, t⟩, ht, rfl⟩, n⟩
    exact ⟨_, ⟨by_contra fun hy => n ⟨_, ⟨hy, trivial⟩, rfl⟩, ht⟩, rfl⟩

lemma openRetained : IsOpen p.retained := by
  suffices p.retained = (M.body.collar.map '' ((range p.boundaryMap)ᶜ ×ˢ Iic p.depth))ᶜ by
    rw [this]; exact (closed (p.boundaryMapEmb.isOpen_range.isClosed_compl) p.depth).isOpen_compl
  ext x
  constructor
  · rintro h ⟨⟨y, t⟩, ⟨ny, ht⟩, rfl⟩
    exact ny (h y t rfl ht)
  · exact fun h y t e ht => by_contra fun ny => h ⟨(y, t), ⟨ny, ht⟩, e.symm⟩

def collar (z : A.X × Half) : p.retained :=
  ⟨M.collar (p.boundaryMap z.1) (p.profile.scale z.2),
    (p.retained_iff ..).mpr fun _ => mem_range_self _⟩

lemma collarEmb : IsOpenEmbedding p.collar :=
  (IsOpenEmbedding.of_comp_iff _ p.openRetained.isOpenEmbedding_subtypeVal).mp
    (M.body.collar.emb.comp (p.boundaryMapEmb.prodMap p.profile.emb))

lemma proper : ClosedSubcollars p.collar := by
  intro u
  suffices ∃ s, IsClosed s ∧ range p.boundaryMap ⊆ s ∧
      (p.profile.scale u ≤ p.depth ∨ s = range p.boundaryMap) by
    obtain ⟨s, c, h, j⟩ := this
    have e : p.collar '' {q | q.2.val ≤ u.val} =
        Subtype.val ⁻¹' (M.body.collar.map '' (s ×ˢ Iic (p.profile.scale u))) := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ht, rfl⟩
        exact ⟨(p.boundaryMap y, p.profile.scale t), ⟨h (mem_range_self y),
              p.profile.strict.monotone ht⟩, rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, e⟩
        have hy' : y ∈ range p.boundaryMap :=
          j.elim (fun h => x.prop y t e.symm (le_trans ht h))
            (fun h => h ▸ hy)
        obtain ⟨z, rfl⟩ := hy'
        obtain ⟨v, rfl⟩ := (p.profile.range_scale t).mpr
          (lt_of_le_of_lt ht (p.profile.toIncreasingDiffeo.strict u.2.2))
        exact ⟨(z, v), p.profile.strict.le_iff_le.mp ht, Subtype.ext e⟩
    rw [e]; exact (closed c _).preimage continuous_subtype_val
  rcases p.fit with h | h
  · exact ⟨univ, isClosed_univ, subset_univ _,
        .inl ((p.profile.toIncreasingDiffeo.strict u.2.2).le.trans h)⟩
  · exact ⟨_, h, Subset.rfl, .inr rfl⟩

lemma mem_boundary_iff (x : p.retained) :
    x ∈ range (fun y => p.collar (y, 0)) ↔
      x.val ∈ range M.body.collar.boundary := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨p.boundaryMap y, ?_⟩
    exact congrArg (M.collar _) p.profile.scale_zero.symm
  · rintro ⟨y, e⟩
    obtain ⟨z, rfl⟩ := x.prop y 0 e.symm p.depth_pos.le
    exact ⟨z, Subtype.ext ((congrArg (M.collar _) p.profile.scale_zero).trans e)⟩

def strap : Collar A.X p.retained where
  map := p.collar
  emb := p.collarEmb
  closed := by
    change IsClosed (range (fun y => p.collar (y, 0)))
    rw [show range _ = Subtype.val ⁻¹' range M.body.collar.boundary from Set.ext p.mem_boundary_iff]
    exact M.body.collar.closed.preimage continuous_subtype_val

def inside : TopologicalSpace.Opens M.inside.X :=
  ⟨M.interiorInclusion ⁻¹' p.retained, p.openRetained.preimage M.body.inner.open_emb.continuous⟩

def trimDomain : Patch p.retained (n+1) where
  domain := ⟨p.inside, M.inside.atlas.restrict p.inside⟩
  f x := ⟨M.interiorInclusion x.val, x.prop⟩
  open_emb := (IsOpenEmbedding.of_comp_iff _ p.openRetained.isOpenEmbedding_subtypeVal).mp
    (M.body.inner.open_emb.comp (p.inside.isOpen.isOpenEmbedding_subtypeVal))

lemma locInside : p.trimDomain.domain.atlas.LocalDiffeo M.inside.atlas Subtype.val :=
  SmoothStructure.localDiffeoAt_inclusion p.inside

def body : CollaredManifold p.retained A where
  collar := p.strap
  inner := p.trimDomain
  mem_inner_iff x := by
    refine Iff.trans ?_ ((M.body.mem_inner_iff x.val).trans (not_congr (p.mem_boundary_iff x).symm))
    constructor
    · rintro ⟨y, rfl⟩; exact mem_range_self _
    · rintro ⟨y, e⟩
      exact ⟨⟨y, show M.body.inner.f y ∈ p.retained from e.symm ▸ x.prop⟩, Subtype.ext e⟩
  collar_local := by
    intro z
    apply SmoothStructure.cancel_left (p.locInside _) Subtype.val_injective
    convert SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod p.loc p.profile.loc)
      M.body.innerCollar_local z using 1
    funext x
    apply M.body.inner.open_emb.injective
    rw [comp_apply, comp_apply, M.body.map_innerCollar]
    exact congrArg Subtype.val (p.trimDomain.map_pull _ x)

def cell : OrientedBody A where
  X := p.retained
  manifold := p.body
  proper := p.proper
  orientation := Orientation.pullOrientation p.locInside M.inside.orientation

abbrev chamber : CollaredPiece n := ⟨A, p.cell⟩

def productEmbedding : ProductEmbedding p.chamber M where
  point := Subtype.val
  inside := Subtype.val
  cuff := p.boundaryMap
  inj := Subtype.val_injective
  pos := Orientation.positive_pullOrientation p.locInside M.inside.orientation
  read _ := rfl
  loc := p.loc
  meets := by
    obtain ⟨b, l, r, h⟩ := p.profile.depth p.depth p.depth_pos
    refine ⟨b, l, ?_⟩
    intro x y t ht
    constructor
    · intro e
      obtain ⟨z, rfl⟩ := x.prop y t e (ht.trans r)
      exact ⟨z, Subtype.ext (e.trans (congrArg (M.collar _) (h t ht).symm)), rfl⟩
    · rintro ⟨z, rfl, rfl⟩
      exact congrArg (M.collar _) (h t ht)

def incl : CollarEmbedding p.chamber M := p.productEmbedding.level

lemma rise_val (x : A.X) (t : OpenUnit) :
    (p.body.innerCollar (x, t)).val = M.body.innerCollar (p.boundaryMap x, p.profile.pos t) := by
  apply M.body.inner.open_emb.injective
  rw [M.body.map_innerCollar]
  exact congrArg Subtype.val (p.body.map_innerCollar (x, t))

end CollarTrim

end

end OAI.Geometry.Manifold.Collars
