import OAI.Geometry.Manifold.Cutting.ProperCut
import OAI.Geometry.Manifold.SmoothJordanCurves

/-!
Smooth Schoenflies gives a plane diffeomorphism matching two proper collar charts as germs at
infinity.
-/

/-!
## Extension across plane ends

Two proper plane collar charts at infinity match by a plane diffeomorphism as germs at
infinity (smooth Schoenflies).
-/

namespace OAI.Geometry.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff

namespace PlanarIsotopy
open Metric

theorem extend_end (f : Topology.Schoenflies.SmoothCurves.PlaneChart) (src : f.source ∈ cocompact ℂ)
    (t : Tendsto f (cocompact ℂ) (cocompact ℂ)) :
    ∃ a : Topology.Schoenflies.PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[cocompact ℂ] f := by
  classical
  obtain ⟨K, c, away⟩ := mem_cocompact.mp src
  obtain ⟨r, pos, encl⟩ : ∃ r : ℝ, 0 < r ∧ K ⊆ ball 0 r := by
    obtain ⟨d, h⟩ := c.isBounded.subset_ball 0
    exact ⟨_, lt_max_of_lt_left zero_lt_one, h.trans (ball_subset_ball (le_max_right ..))⟩
  let s := sphere (0 : ℂ) r
  have h : SmoothJordanCurve s := sphere_smoothJordanCurve 0 pos
  have src' : s ⊆ f.source := fun x hx => away
    (fun hx' => (mem_ball.mp (encl hx')).ne hx)
  have outside : outerRegion s ⊆ f.source := by
    rw [outerRegion, sphere_closedRegion 0 pos]
    exact (compl_subset_compl.mpr (encl.trans ball_subset_closedBall)).trans away
  have d := h.compact_closedRegion.compl_mem_cocompact
  have ho := h.chart f src'
  have maps : f '' outerRegion s ⊆ outerRegion (f '' s) := by
    apply ho.in_outerRegion
    · exact h.connected_outerRegion.isPreconnected.image _
        (f.toOpenPartialHomeomorph.continuousOn.mono outside)
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      obtain rfl := f.injOn_source (src' hy) (outside hx) e
      exact h.avoids hx hy
    · obtain ⟨x, hx, v⟩ :=
        Filter.nonempty_of_mem (inter_mem d (t ho.compact_closedRegion.compl_mem_cocompact))
      exact ⟨_, mem_image_of_mem f hx, v⟩
  obtain ⟨x, hx⟩ := h.connected.nonempty
  obtain ⟨a, e⟩ := h.extend_of_exterior f src'
    (((mem_closure_iff_frequently.mp (h.subset_closure_outerRegion hx)).filter_mono
      (nhds_le_nhdsSet hx)).mono fun y hy => ⟨hy, maps (mem_image_of_mem f hy)⟩)
  let g := (closedRegion s).piecewise a f
  have dry : EqOn g a (closedRegion s) := piecewise_eqOn ..
  have wet : EqOn g f (outerRegion s) := piecewise_eqOn_compl ..
  have near (z) (hz : z ∈ s) := e.filter_mono (nhds_le_nhdsSet hz)
  have eq : g =ᶠ[cocompact ℂ] f := eventually_of_mem d wet
  have l : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    intro z
    by_cases z' : z ∈ closedRegion s
    · apply IsLocalDiffeomorphAt.congr (a.isLocalDiffeomorph z)
      by_cases z'' : z ∈ s
      · filter_upwards [near z z''] with y ey
        exact (em (y ∈ closedRegion s)).elim (fun y' => dry y') (fun y' => (wet y').trans ey.symm)
      exact eventually_of_mem (h.open_innerRegion.mem_nhds ⟨z', z''⟩) fun _ hy => dry hy.1
    exact IsLocalDiffeomorphAt.congr (f.isLocalDiffeomorphAt _ _ _ (outside z'))
      (eventually_of_mem (h.open_outerRegion.mem_nhds z') wet)
  have proper : IsProperMap g :=
    isProperMap_iff_tendsto_cocompact.mpr
      ⟨l.contMDiff.continuous, t.congr' eq.symm⟩
  have surj : Surjective g := range_eq_univ.mp (IsClopen.eq_univ
    ⟨proper.isClosedMap.isClosed_range, l.isLocalHomeomorph.isOpenMap.isOpen_range⟩
    (range_nonempty _))
  have test (y) : y ∈ closedRegion s ↔ g y ∈ closedRegion (f '' s) := by
    constructor
    · intro hy
      rw [dry hy, ← show a '' s = f '' s from
        image_congr (fun z hz => (near z hz).eq_of_nhds),
        ← diffeo_closedRegion]
      exact mem_image_of_mem a hy
    · contrapose; intro hy
      rw [wet hy]
      exact maps (mem_image_of_mem f hy)
  have inj : Injective g := by
    intro y z p
    have iff' : y ∈ closedRegion s ↔ z ∈ closedRegion s := by rw [test,p, ← test]
    by_cases hy : y ∈ closedRegion s
    · exact a.injective ((dry hy).symm.trans (p.trans (dry (iff'.mp hy))))
    have hz := iff'.not.mp hy
    exact f.injOn_source (outside hy) (outside hz) ((wet hy).symm.trans (p.trans (wet hz)))
  exact ⟨l.diffeomorphOfBijective ⟨inj, surj⟩, eq⟩

end PlanarIsotopy

namespace Collars.InteriorModel
open Gluing Cutting Surface PlanarIsotopy

variable {m n : ℕ}

/-- A submersion covering infinity. -/
structure Covers (A : OpenManifold m) (l : Filter A.X)
    (B : OpenManifold n) (f : A.X → B.X) : Prop where
  smooth : ContMDiff A.atlas.I B.atlas.I ∞ f
  reflectsSmoothness (g : B.X → ℂ) (x : A.X) :
    ContMDiffAt A.atlas.I planeStructure.I ∞ (g ∘ f) x →
    ContMDiffAt B.atlas.I planeStructure.I ∞ g (f x)
  outward : IsOpenMap f
  reach : map f l = cocompact _

lemma Covers.trans {A : OpenManifold m} {B : OpenManifold n} {k : ℕ} {C : OpenManifold k}
    {l : Filter A.X} {f : A.X → B.X} {g : B.X → C.X}
    (h : Covers A l B f) (j : Covers B (cocompact _) C g) :
    Covers A l C (g ∘ f) :=
  ⟨j.smooth.comp h.smooth,
    fun u x p => j.reflectsSmoothness u _ (h.reflectsSmoothness (u ∘ g) x p),
    j.outward.comp h.outward,
    by rw [← map_map,h.reach,j.reach]⟩

abbrev complexPlane : OpenManifold 2 := ⟨ℂ, planeStructure⟩

theorem matchEnds {A : OpenManifold m} {l : Filter A.X}
    {p q : A.X → ℂ} (u : Covers A l complexPlane p) (v : Covers A l complexPlane q)
    (fib : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ a : Topology.Schoenflies.PlaneDiffeomorph, ∀ᶠ x in l, a (p x) = q x := by
  let f := Function.extend p q id
  let g := Function.extend q p id
  have h (x) : f (p x) = q x := FactorsThrough.extend_apply (fun x y => (fib x y).mp) _ _
  have k (x) : g (q x) = p x := FactorsThrough.extend_apply (fun x y => (fib x y).mpr) _ _
  let c : Topology.Schoenflies.SmoothCurves.PlaneChart := {
    toFun := f
    invFun := g
    source := range p
    target := range q
    map_source' := by rintro _ ⟨x,rfl⟩; exact ⟨_,(h x).symm⟩
    map_target' := by rintro _ ⟨x,rfl⟩; exact ⟨_,(k x).symm⟩
    left_inv' := by rintro _ ⟨x,rfl⟩; rw [h,k]
    right_inv' := by rintro _ ⟨x,rfl⟩; rw [k,h]
    open_source := u.outward.isOpen_range
    open_target := v.outward.isOpen_range
    contMDiffOn_toFun := by
      rintro _ ⟨x, rfl⟩
      exact (u.reflectsSmoothness f x ((show f ∘ p = q from funext h).symm ▸ v.smooth
            x)).contMDiffWithinAt
    contMDiffOn_invFun := by
      rintro _ ⟨x, rfl⟩
      exact (v.reflectsSmoothness g x ((show g ∘ q = p from funext k).symm ▸ u.smooth x)).contMDiffWithinAt }
  have src : range p ∈ cocompact ℂ := by rw [← u.reach]; exact range_mem_map
  have tends : Tendsto f (cocompact ℂ) (cocompact ℂ) := by
    unfold Tendsto
    conv_lhs => rw [← u.reach, map_map, show f ∘ p = q from funext h]
    exact v.reach.le
  obtain ⟨a, e⟩ := extend_end c src tends
  rw [← u.reach] at e
  exact ⟨a, (eventually_map.mp e).mono fun x hx => hx.trans (h x)⟩

lemma cover_snd (A : OpenManifold m) (B : OpenManifold n)
    [CompactSpace A.X] [Nonempty A.X] :
    Covers (A.prod B) (cocompact _) B Prod.snd := by
  refine ⟨contMDiff_snd, fun g x v =>
    show ContMDiffAt _ _ _ ((g ∘ Prod.snd) ∘ Prod.mk x.1) x.2 from
    v.comp x.2 ((contMDiffAt_const (c := x.1)).prodMk contMDiffAt_id),
    isOpenMap_snd, ?_⟩
  ext s
  rw [mem_map, mem_cocompact, mem_cocompact]
  constructor
  · rintro ⟨K, h, k⟩
    exact ⟨_, h.image continuous_snd, fun y hy =>
      k (show (Classical.ofNonempty, y) ∈ Kᶜ from fun e => hy ⟨_, e, rfl⟩)⟩
  · rintro ⟨K, h, k⟩
    exact ⟨_, isCompact_univ.prod h, fun x hx => k (fun e => hx ⟨trivial, e⟩)⟩

lemma cover_local {A : OpenManifold m} {l} {B : OpenManifold n} {f : A.X → B.X}
    (h : A.atlas.LocalDiffeo B.atlas f) (t : map f l = cocompact _) :
    Covers A l B f := by
  refine ⟨h.contMDiff, fun g x k => ?_, h.isLocalHomeomorph.isOpenMap, t⟩
  obtain ⟨e, m, r⟩ := h x
  rw [r m]
  have v := e.map_source m
  apply ((show ContMDiffAt A.atlas.I planeStructure.I ∞ (g ∘ f) (e.symm (e x)) by erw [e.left_inv m]; exact k).comp
    (e x) ((e.symm.contMDiffOn_toFun _ v).contMDiffAt (e.open_target.mem_nhds v))).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds v] with y hy
  erw [comp_apply, comp_apply, r (e.symm.map_source hy), e.right_inv hy]

lemma cover_equiv {A : OpenManifold m} {B : OpenManifold n} (e : A.atlas.Diffeo B.atlas) :
    Covers A (cocompact _) B e :=
  cover_local e.isLocalDiffeomorph e.toHomeomorph.map_cocompact

variable {A : OpenManifold m}

abbrev boundaryFilter (A : OpenManifold m) := comap (toHalf ∘ (Prod.snd : A.X × OpenUnit → _)) (𝓝 0)

lemma cover_innerCollar (M : RegionOver A) [CompactSpace M.X] :
    Covers (A.prod openUnitInterval) (boundaryFilter A) M.manifold.inner.domain
      M.manifold.innerCollar := by
  apply cover_local M.manifold.innerCollar_local
  have : CompactSpace A.X :=
    ⟨M.manifold.collar.isClosedEmbedding_boundary.isEmbedding.isCompact_iff.mpr
      (by rw [image_univ]; exact M.manifold.collar.isClosedEmbedding_boundary.isClosed_range.isCompact)⟩
  ext s
  rw [mem_map, mem_cocompact]
  constructor
  · rintro ⟨v, h, k⟩
    obtain ⟨w, sub, o, z⟩ := mem_nhds_iff.mp h
    let u := M.manifold.collar.map '' (Prod.snd ⁻¹' w)
    have p := M.manifold.collar.emb.isOpenMap _ (o.preimage continuous_snd)
    refine ⟨M.manifold.inner.f ⁻¹' uᶜ, M.manifold.inner.open_emb.isEmbedding.isCompact_iff.mpr ?_,
        ?_⟩
    · have i : uᶜ ⊆ range M.manifold.inner.f :=
        fun _ x => (M.manifold.mem_inner_iff _).mpr (by
          rintro ⟨y, rfl⟩; exact x ⟨(y, 0), z, rfl⟩)
      rw [image_preimage_eq_of_subset i]
      exact p.isClosed_compl.isCompact
    · rw [preimage_compl, compl_compl]
      rintro x ⟨⟨a, t⟩, ht, e⟩
      obtain ⟨t, rfl⟩ := Band.exists_toHalf (t := t) (by
        intro r; subst t; exact M.manifold.inner_not_boundary x ⟨_, e⟩)
      obtain rfl : M.manifold.innerCollar (a, t) = x :=
        M.manifold.inner.open_emb.injective ((M.manifold.map_innerCollar (a, t)).trans e)
      exact @k (a, t) (sub ht)
  · rintro ⟨K, c, k⟩
    have i := (c.image M.manifold.inner.open_emb.continuous).isClosed.isOpen_compl
    obtain ⟨u, v, _, o, w, z, h⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : Half))) (i.preimage M.manifold.collar.emb.continuous)
      (by
        rintro ⟨a, t⟩ ⟨-, rfl : t = 0⟩ ⟨y, -, e⟩
        exact M.manifold.inner_not_boundary y ⟨_, e.symm⟩)
    refine ⟨v, o.mem_nhds (z rfl), ?_⟩
    rintro ⟨a, t⟩ ht
    exact k fun e => @h (a, toHalf t) ⟨w trivial, ht⟩ ⟨_, e, M.manifold.map_innerCollar (a, t)⟩

def pair (M : RegionOver A) : A.X ⊕ M.manifold.inner.domain.X ≃ M.X :=
  Equiv.ofBijective (Sum.elim M.manifold.collar.boundary M.manifold.inner.f) (by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg _ (M.manifold.collar.isClosedEmbedding_boundary.injective h)
      · exact (M.manifold.inner_not_boundary y ⟨_, h⟩).elim
      · exact (M.manifold.inner_not_boundary x ⟨_, h.symm⟩).elim
      · exact congrArg _ (M.manifold.inner.open_emb.injective h)
    intro x
    rcases M.manifold.inner_or_boundary x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
    · exact ⟨Sum.inl y, rfl⟩)

theorem ofInner (M N : RegionOver A) [CompactSpace M.X]
    (d : M.manifold.inner.domain.atlas.Diffeo N.manifold.inner.domain.atlas)
    (e : ∀ᶠ x in boundaryFilter A, d (M.manifold.innerCollar x) = N.manifold.innerCollar x) :
    ∃ c : CollaredEquiv M N, (∀ x, c.boundaryMap x = x) ∧
      ∀ y, c.homeomorph (M.manifold.inner.f y) = N.manifold.inner.f (d y) := by
  let g := (Equiv.sumCongr (Equiv.refl A.X) d.toEquiv).trans (pair N)
  let f := (pair M).symm.trans g
  have k (x) : f ((pair M) x) = g x := congrArg g ((pair M).symm_apply_apply x)
  have r (y) : f (M.manifold.inner.f y) = N.manifold.inner.f (d y) := k (Sum.inr y)
  have w : ∀ᶠ t : Half in 𝓝 0, ∀ x,
      f (M.manifold.collar.map (x, t)) = N.manifold.collar.map (x, t) := by
    obtain ⟨v, o, h⟩ := e
    filter_upwards [o] with t ht x
    by_cases p : t = 0
    · subst t; exact k (Sum.inl x)
    obtain ⟨t, rfl⟩ := Band.exists_toHalf p
    rw [show M.manifold.collar.map (x, toHalf t) = _ from (M.manifold.map_innerCollar (x, t)).symm,
      r, show d _ = _ from @h (x, t) ht]
    exact N.manifold.map_innerCollar (x, t)
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases M.manifold.inner_or_boundary z with ⟨y,rfl⟩|⟨x,rfl⟩
    · apply M.manifold.inner.open_emb.continuousAt_iff.mp
      rw [show f ∘ M.manifold.inner.f = N.manifold.inner.f ∘ d from funext r]
      exact (N.manifold.inner.open_emb.continuous.comp d.continuous).continuousAt
    apply (M.manifold.collar.emb.continuousAt_iff (x := (x, 0))).mp
    exact N.manifold.collar.emb.continuous.continuousAt.congr
      (eventually_of_mem (continuousAt_snd w) fun _ h => (h _).symm)
  exact ⟨⟨cf.homeoOfEquivCompactToT2, Diffeomorph.refl .., w, d, fun y => (r y).symm⟩,
    fun _ => rfl, r⟩

abbrev Model (M : RegionOver A) {k} (B : OpenManifold k) :=
  M.manifold.inner.domain.atlas.Diffeo B.atlas

lemma innerCollar_injective (M : RegionOver A) : Injective M.manifold.innerCollar := by
  intro x y p
  have e := M.manifold.collar.emb.injective
    (((M.manifold.map_innerCollar x).symm.trans (congrArg _ p)).trans (M.manifold.map_innerCollar y))
  exact Prod.ext (congrArg (fun z : A.X × Half => z.1) e)
    (Subtype.ext (congrArg (fun z : A.X × Half => z.2.val) e))

structure ProductModel {S : OpenManifold m} {B : OpenManifold n} (M : RegionOver (S.prod B)) where
  model : Model M (S.prod complexPlane)
  trace : B.X × OpenUnit → ℂ
  collar_eq (z : S.X) (x : B.X) (t : OpenUnit) :
    model (M.manifold.innerCollar ((z, x), t)) = (z, trace (x, t))

variable {S : OpenManifold m} {B : OpenManifold n} {M N : RegionOver (S.prod B)}

lemma ProductModel.inj (s : ProductModel M) [Nonempty S.X] : Injective s.trace := by
  obtain ⟨z⟩ : Nonempty S.X := inferInstance
  rintro ⟨x, t⟩ ⟨y, u⟩ e
  have h : ((z, x), t) = ((z, y), u) :=
    innerCollar_injective M (s.model.injective (by change s.model _ = s.model _; rw [s.collar_eq, s.collar_eq, e]))
  exact (Prod.mk.inj h).elim fun p q => Prod.ext (Prod.mk.inj p).2 q

abbrev ProductModel.param (s : ProductModel M) :=
  M.manifold.inner.f ∘ s.model.symm

/-- Stable disk comparison, preserving mark and independent of parameter. -/
theorem ProductModel.fill [Nonempty S.X] [CompactSpace S.X]
    [CompactSpace M.X] [CompactSpace N.X] (s : ProductModel M) (p : ProductModel N) :
    ∃ (c : CollaredEquiv M N) (a : Topology.Schoenflies.PlaneDiffeomorph),
      (∀ x, c.boundaryMap x = x) ∧ ∀ z v, c.homeomorph (s.param (z, v)) = p.param (z, a v) := by
  obtain ⟨a, r⟩ := matchEnds
    ((cover_innerCollar M).trans ((cover_equiv s.model).trans (cover_snd ..)))
    ((cover_innerCollar N).trans ((cover_equiv p.model).trans (cover_snd ..)))
    (by
      rintro ⟨⟨z, x⟩, t⟩ ⟨⟨z', y⟩, u⟩
      simp only [comp_apply, s.collar_eq, p.collar_eq]
      exact s.inj.eq_iff.trans p.inj.eq_iff.symm)
  let b : (S.prod complexPlane).atlas.Diffeo (S.prod complexPlane).atlas := Diffeomorph.prodCongr
    (Diffeomorph.refl ..) a
  let d := s.model.trans (b.trans p.model.symm)
  have k := ofInner M N d (by
    filter_upwards [r] with x hx
    have eq : b (s.model (M.manifold.innerCollar x)) = p.model (N.manifold.innerCollar x) :=
      Prod.ext (by rcases x with ⟨⟨_, _⟩, _⟩; rw [s.collar_eq, p.collar_eq]; rfl) hx
    exact (congrArg p.model.symm eq).trans (p.model.symm_apply_apply _))
  obtain ⟨c, w, q⟩ := k
  refine ⟨c, a, w, fun z v => ?_⟩
  rw [param, comp_apply, q]
  exact congrArg (p.param ∘ b) (s.model.apply_symm_apply (z, v))

end Collars.InteriorModel

end

end OAI.Geometry.Manifold
