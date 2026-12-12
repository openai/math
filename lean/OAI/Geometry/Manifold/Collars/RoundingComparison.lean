import OAI.Geometry.Manifold.Collars.CollarCoordinate
import OAI.Geometry.Manifold.Gluing.CollarStraightening
import OAI.Geometry.Manifold.Gluing.OctantHeights

/-!
The two orders of rounding a triple corner are compared in an octant chart. The change of
coordinates preserves prescribed collar data away from the corner.
-/

/-!
## Freeze a height match

If a map matches collar heights, turn it into a genuine `CollaredEquiv`.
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

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma Rounding.collarCoord_small (a : Collar Y X) (x) (t : Half) (s : t.val < 1/2)
    (h : (Rounding.collarCoord a).depth x = t) :
    ∃ y, x = a.map (y, t) := by
  by_cases g : x ∈ range a.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := g
    rw [Rounding.collarCoord_at] at h
    exact ⟨y, h ▸ rfl⟩
  rw [← h] at s
  simp [Rounding.collarCoord, g] at s

variable {n : ℕ}

structure InteriorEquiv (M N : Region n) where
  point : M.X ≃ₜ N.X
  core : M.manifold.inner.domain.X → N.manifold.inner.domain.X
  mem_boundary_iff : ∀ x, point x ∈ range N.manifold.collar.boundary ↔ x ∈ range M.manifold.collar.boundary
  interior_eq : ∀ x, N.manifold.inner.f (core x) = point (M.manifold.inner.f x)
  loc : M.manifold.inner.domain.atlas.LocalDiffeo N.manifold.inner.domain.atlas core

abbrev Rounding.collarOf (M : Region n) := Rounding.collarCoord M.manifold.collar

variable {M N P : Region n}

def InteriorEquiv.trans (f : InteriorEquiv M N) (g : InteriorEquiv N P) : InteriorEquiv M P where
  point := f.point.trans g.point
  core := g.core ∘ f.core
  mem_boundary_iff _ := (g.mem_boundary_iff _).trans (f.mem_boundary_iff _)
  interior_eq _ := (g.interior_eq _).trans (congrArg _ (f.interior_eq _))
  loc := SmoothStructure.LocalDiffeo.comp f.loc g.loc

structure PreservesCollarAlong (f : InteriorEquiv M N) (K : Set M.X) : Prop where
  closed : IsClosed K
  preservesCollar : ∀ x, PreservesCollar (x ∈ K) (Rounding.collarOf M) (Rounding.collarOf N) f.point x

namespace PreservesCollarAlong
variable {f : InteriorEquiv M N} {K : Set M.X} (g : PreservesCollarAlong f K)

include g
lemma back_preservesCollar (y) :
    PreservesCollar (f.point.symm y ∈ K) (Rounding.collarOf N) (Rounding.collarOf M) f.point.symm
      y :=
  (g.preservesCollar (f.point.symm y)).leave f.point.symm.continuous.continuousAt
    f.point.injective (by
      rw [show (⇑f.point) ∘ (⇑f.point.symm) = id from
        funext f.point.apply_symm_apply]
      exact .identity)
omit g

lemma sends [CompactSpace M.boundary.X] (u : M.X → Prop) (q : M.X → N.X)
    (h : ∀ x, PreservesCollar (u x) (Rounding.collarOf M) (Rounding.collarOf N) q x) :
    ∀ᶠ t in 𝓝 0, ∀ y, ∃ z, q (M.manifold.collar.map (y, t)) = N.manifold.collar.map (z, t) := by
  have b : ∀ᶠ t in 𝓝 0, ∀ y ∈ (univ : Set M.boundary.X),
      (Rounding.collarOf N).depth (q (M.manifold.collar.map (y, t))) = t := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    filter_upwards [((M.manifold.collar.emb.continuous.comp continuous_swap).continuousAt
      (x := ((0 : Half), x))).eventually ((h _).time (Rounding.collarCoord_zero_boundary _ x))]
      with ⟨t, y⟩ e using e.trans (Rounding.collarCoord_at ..)
  filter_upwards [b, continuous_subtype_val.continuousAt
    (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t h s y using
    Rounding.collarCoord_small _ _ t s (h y trivial)

include g
lemma uniform_rescaling [CompactSpace M.boundary.X] :
    ∀ᶠ t in 𝓝 0, ∀ y ∈ M.manifold.collar.boundary ⁻¹' K,
      (Rounding.collarOf N).setDepth (f.point (M.manifold.collar.boundary y)) t =
        f.point (M.manifold.collar.map (y, t)) := by
  refine (g.closed.preimage
      M.manifold.collar.isClosedEmbedding_boundary.continuous).isCompact.eventually_forall_of_forall_eventually
    (fun x hx => ?_)
  filter_upwards [(((M.manifold.collar.isClosedEmbedding_boundary.continuous.prodMap
          continuous_id).comp
    continuous_swap).continuousAt (x := ((0 : Half), x))).eventually
      ((g.preservesCollar _).rescaling hx (Rounding.collarCoord_zero_boundary _ x))]
    with ⟨t, y⟩ e using e.trans (congrArg _ (Rounding.collarCoord_set_boundary ..))

open Gluing.TransverseCut Gluing.TransverseCut.HeightPreserving Gluing.TransverseCut.Straightening
  Gluing.TransverseCut.Straightening.CollarGerm

omit g in
lemma exists_uniform_width {p : Half → Prop} (a : ∀ᶠ t in 𝓝 0, p t) :
    ∃ h : OpenUnit, ∀ d, p (toHalf (incl h d)) := by
  obtain ⟨r, pr, j⟩ := Metric.mem_nhds_iff.mp a
  obtain ⟨b, k, h⟩ := exists_between (lt_min pr zero_lt_one)
  refine ⟨⟨b, k, (lt_min_iff.mp h).2⟩, fun t => j ?_⟩
  change |t.val-0| < r
  rw [sub_zero, abs_of_pos t.prop.1]
  exact t.prop.2.trans (lt_min_iff.mp h).1

theorem preservesAlong [CompactSpace M.boundary.X] [CompactSpace N.boundary.X] :
    ∃ F : CollaredEquiv M.overBoundary N.overBoundary,
      ∀ x ∈ K, x ∈ range M.manifold.collar.boundary → F.homeomorph x = f.point x := by
  obtain ⟨r, h⟩ := exists_uniform_width (((sends _ _ g.preservesCollar).and
    (sends _ _ g.back_preservesCollar)).and g.uniform_rescaling)
  let a : ManifoldEquiv M.manifold N.manifold r := {
    f := f.point
    innerMap := f.core
    map_innerMap := f.interior_eq
    innerMap_local := f.loc
    inner_onto := by
      intro y
      obtain ⟨x, j⟩ := f.point.surjective (N.manifold.inner.f y)
      have : x ∈ range M.manifold.inner.f := by
        rw [M.manifold.mem_inner_iff, ← f.mem_boundary_iff, j]; exact N.manifold.inner_not_boundary y
      obtain ⟨x, rfl⟩ := this
      exact ⟨x, j⟩
    map_level := fun x => (h x.2).1.1 x.1
    symm_map_level := fun y => (h y.2).1.2 y.1 }
  let F : CollaredEquiv M.overBoundary N.overBoundary := ⟨_, _, a.preservesGerm⟩
  refine ⟨F, ?_⟩
  rintro _ hx ⟨x, rfl⟩
  obtain ⟨y, e⟩ := (f.mem_boundary_iff _).mpr (mem_range_self x)
  have sh := (h (mid r)).2 x hx
  rw [← e] at sh
  erw [Rounding.collarCoord_set_boundary] at sh
  rw [F.map_boundary, ← e]
  refine congrArg _ ((a.toInnerEquiv.characterize x y).mp
    (N.manifold.inner.open_emb.injective ?_))
  exact ((a.map_innerDiffeo _).trans (congrArg _ (M.manifold.map_innerCollar
          (x, incl r (mid r))))).trans
    (sh.symm.trans (N.manifold.map_innerCollar (y, incl r (mid r))).symm)

end PreservesCollarAlong

end

end OAI.Geometry.Manifold.Collars

/-! ## Sweep the triple cube -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open CollarCoordinate Gluing.Rounding Gluing.OctantChart

variable {n m : ℕ} {M N : Region n} {T : OpenManifold m}

structure TripleCornerChart (T : OpenManifold m) (N : Region n) where
  base : T.X × Octant → N.X
  emb : IsOpenEmbedding base
  atlas : OctantChart.InnerChart N.manifold T.atlas base

/- `a` = seam, `b` = horizontal wall, `c` = vertical wall. -/
def Rounding.roundFirstPair (x : Octant) := height (height x.1 x.2.1) x.2.2

def Rounding.roundLastPair (x : Octant) := height x.1 (height x.2.1 x.2.2)

def Rounding.roundingChange : OctantChart.HeightCorrection Rounding.roundFirstPair roundLastPair :=
  Rescale.correction OctantHeights.DerivativeEstimates.heightMatch

namespace TripleCornerChart
variable [CompactSpace T.X] (b : TripleCornerChart T N)

def reparametrization := Rounding.roundingChange.extendedHomeomorph b.emb

lemma action (x y) :
    b.reparametrization (b.base (x, y)) = b.base (x, Rounding.roundingChange.homeomorph y) :=
  Rounding.roundingChange.forward_apply b.emb x y

lemma outside {x} (h : x ∉ range b.base) :
    b.reparametrization =ᶠ[𝓝 x] id :=
  OctantChart.HeightCorrection.extend_germ b.emb Rounding.roundingChange.homeomorph
    Rounding.roundingChange.supportBound.2
    (fun ⟨z, _, e⟩ => h ⟨z, e⟩)

lemma inside (x) :
    b.reparametrization x ∈ range N.manifold.inner.f ↔ x ∈ range N.manifold.inner.f := by
  by_cases h : x ∈ range b.base
  swap
  · rw [(b.outside h).eq_of_nhds]; rfl
  obtain ⟨⟨x, y⟩, rfl⟩ := h
  rw [action, b.atlas.mem_inner_iff, b.atlas.mem_inner_iff]
  change Rounding.roundingChange.homeomorph y ∈ range includeInterior ↔ y ∈ range includeInterior
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨z, rfl⟩ := Rounding.roundingChange.innerDiffeo.surjective z
    change includeInterior (Rounding.roundingChange.innerDiffeo z) = _ at h
    rw [Rounding.roundingChange.map_innerDiffeo] at h
    exact ⟨z, Rounding.roundingChange.homeomorph.injective h⟩
  rintro ⟨z, rfl⟩; exact ⟨_, Rounding.roundingChange.map_innerDiffeo z⟩

def lifted := N.manifold.inner.pull _ fun x =>
  (b.inside _).mpr (mem_range_self x)

lemma lifted_core (x) :
    N.manifold.inner.f (b.lifted x) = b.reparametrization (N.manifold.inner.f x) :=
  N.manifold.inner.map_pull _ _

lemma liftedLoc :
    N.manifold.inner.domain.atlas.LocalDiffeo N.manifold.inner.domain.atlas b.lifted := by
  intro x
  by_cases h : N.manifold.inner.f x ∈ range b.base
  · obtain ⟨⟨z, y⟩, h⟩ := h
    obtain ⟨u, hu⟩ := (b.atlas.mem_inner_iff (z, y)).mp ⟨x, h.symm⟩
    have : b.atlas.chart (z, u) = x := N.manifold.inner.open_emb.injective
      ((b.atlas.map_chart (z, u)).trans ((congrArg b.base (congrArg (Prod.mk z) hu)).trans h))
    subst x
    apply SmoothStructure.LocalDiffeoAt.cancel_right (b.atlas.localDiffeo _)
    rw [show b.lifted ∘ b.atlas.chart =
       b.atlas.chart ∘ Prod.map id Rounding.roundingChange.innerDiffeo from ?_]
    · exact SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.LocalDiffeo.prod T.atlas.id_local Rounding.roundingChange.innerDiffeo.isLocalDiffeomorph)
        b.atlas.localDiffeo _
    funext ⟨z, u⟩
    apply N.manifold.inner.open_emb.injective
    rw [comp_apply, lifted_core, b.atlas.map_chart, action, comp_apply, b.atlas.map_chart]
    exact congrArg (fun x => b.base (z, x)) (Rounding.roundingChange.map_innerDiffeo u).symm
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
    (N.manifold.inner.domain.atlas.id_local x) ?_
  filter_upwards [N.manifold.inner.open_emb.continuous.continuousAt.eventually
    (b.outside h)] with y e
  exact N.manifold.inner.open_emb.injective ((b.lifted_core y).trans e).symm

def interiorEquiv : InteriorEquiv N N where
  point := b.reparametrization
  core := b.lifted
  mem_boundary_iff x := by
    have h := b.inside x
    rw [N.manifold.mem_inner_iff, N.manifold.mem_inner_iff] at h
    exact not_iff_not.mp h
  interior_eq := b.lifted_core
  loc := b.liftedLoc

end TripleCornerChart

variable {f : InteriorEquiv M N}

def InteriorEquiv.transportedDepth (f : InteriorEquiv M N) :=
  (Rounding.collarOf M).depth ∘ f.point.symm

structure ChangeOfRounding (f : InteriorEquiv M N) (K : Set M.X) (b : TripleCornerChart T N) :
    Prop where
  start (x) : AgreeNearZero (f.transportedDepth ∘ b.base) (Rounding.roundFirstPair ∘ Prod.snd) x
  finish (x) : AgreeNearZero ((Rounding.collarOf N).depth ∘ b.base) (Rounding.roundLastPair ∘ Prod.snd) x
  off (x) : f.point x ∉ range b.base →
    PreservesCollar (x ∈ K) (Rounding.collarOf M) (Rounding.collarOf N) f.point x
  closed : IsClosed K
  apart (x) : x ∈ K → f.point x ∉ range b.base

lemma Rounding.roundingChange_agreesNearZero (x) :
    AgreeNearZero (Rounding.roundLastPair ∘ Rounding.roundingChange.homeomorph)
      Rounding.roundFirstPair x := by
  have g : Continuous (fun x : Octant => (x.1, x.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have s := height_con.comp ((height_con.comp g).prodMk continuous_snd.snd)
  have c : Continuous roundFirstPair := s
  have h := Rounding.roundingChange.preserves_levels.self_of_nhds x
  refine ⟨h, fun hx => ?_⟩
  have t : Tendsto Rounding.roundFirstPair (𝓝 x) (𝓝 0) := by rw [← h.mp hx]; exact c.continuousAt
  filter_upwards [t.eventually Rounding.roundingChange.preserves_levels] with z e
  exact (e z).mpr rfl

namespace ChangeOfRounding
variable [CompactSpace T.X] {K : Set M.X} {b : TripleCornerChart T N}
  (r : ChangeOfRounding f K b)

include r

lemma sewn (x) :
    AgreeNearZero ((Rounding.collarOf N).depth ∘ b.reparametrization) f.transportedDepth
      (b.base x) := by
  refine AgreeNearZero.of_comp ?_ (b.emb.isOpenMap.nhds_le x)
  rw [comp_assoc, show b.reparametrization ∘ b.base = b.base ∘
      Prod.map id Rounding.roundingChange.homeomorph
    from funext fun _ => b.action ..]
  exact ((r.finish _).comp
    (continuous_id.prodMap Rounding.roundingChange.homeomorph.continuous).continuousAt).trans
      (((Rounding.roundingChange_agreesNearZero _).comp continuousAt_snd).trans (r.start x).symm)

lemma rectified : PreservesCollarAlong (f.trans b.interiorEquiv) K where
  closed := r.closed
  preservesCollar x := by
    by_cases h : f.point x ∈ range b.base
    swap
    · exact (r.off x h).cong
        (f.point.continuous.continuousAt.eventually (b.outside h).symm) (Rounding.collarCoord_good _)
    obtain ⟨y, eq⟩ := h
    have l := r.sewn y
    rw [eq] at l
    have e := l.comp f.point.continuous.continuousAt
    rw [show f.transportedDepth ∘ f.point = (Rounding.collarOf M).depth from
      funext fun x => congrArg _ (f.point.symm_apply_apply x)] at e
    apply AgreeNearZero.preservesCollar e (f.trans b.interiorEquiv).point.continuous.continuousAt
    exact fun a => r.apart x a ⟨y, eq⟩

theorem preservesAlong [CompactSpace M.boundary.X] [CompactSpace N.boundary.X] :
    ∃ F : CollaredEquiv M.overBoundary N.overBoundary,
      ∀ x ∈ K, x ∈ range M.manifold.collar.boundary → F.homeomorph x = f.point x := by
  obtain ⟨F, h⟩ := r.rectified.preservesAlong
  refine ⟨F, fun x hx y => (h x hx y).trans ?_⟩
  exact (b.outside (r.apart x hx)).eq_of_nhds

end ChangeOfRounding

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

variable {n : ℕ}

structure RoundingComparison (L T M : Region n) where
  f : L.X ≃ₜ T.X
  i : T.X → M.X
  inj : Injective i
  radialCoord : CollarCoordinate L.X
  pageCoord : CollarCoordinate L.X
  seamCoord : CollarCoordinate T.X
  outerCoord : CollarCoordinate T.X
  horizontalCoord : CollarCoordinate M.X
  verticalCoord : CollarCoordinate M.X
  fixedSet : Set L.X
  closed : IsClosed fixedSet
  prism : RoundsPair radialCoord pageCoord (Rounding.collarOf L)
  side : RoundsPair seamCoord outerCoord (Rounding.collarOf T)
  ambient : RoundsPair horizontalCoord verticalCoord (Rounding.collarOf M)
  include_outer {w} (y) : PreservesCollar w outerCoord (Rounding.collarOf M) i y
  page (x) : PreservesCollar (x ∈ fixedSet) pageCoord verticalCoord (i ∘ f) x
  horizontal (x) : ¬ seamCoord.IsZero (f x) → PreservesCollar (x ∈ fixedSet) radialCoord horizontalCoord (i ∘ f) x
  preserves_seam_depth (x) : ¬ horizontalCoord.IsZero (i (f x)) → PreservesCollar (x ∈ fixedSet) radialCoord seamCoord f x
  tripleCorner (x) : seamCoord.IsZero (f x) → horizontalCoord.IsZero (i (f x)) → x ∉ fixedSet ∧
    ∀ᶠ z in 𝓝 x, radialCoord.depth z = height (seamCoord.depth (f z)) (horizontalCoord.depth (i (f z)))

namespace RoundingComparison
variable {L T M : Region n} (s : RoundingComparison L T M)

lemma cont : Continuous s.i :=
  continuous_iff_continuousAt.mpr fun y => (s.include_outer (w := False) y).cont

def Triple (y : T.X) : Prop :=
  s.seamCoord.IsZero y ∧ s.horizontalCoord.IsZero (s.i y) ∧ s.verticalCoord.IsZero (s.i y)

lemma radialEdge (x) :
    s.radialCoord.IsZero x ↔ s.seamCoord.IsZero (s.f x) ∨ s.horizontalCoord.IsZero
      (s.i (s.f x)) := by
  by_cases a : s.seamCoord.IsZero (s.f x)
  swap
  · rw [or_iff_right a]; exact (s.horizontal x a).zero_iff.symm
  by_cases h : s.horizontalCoord.IsZero (s.i (s.f x))
  swap
  · rw [or_iff_left h]; exact (s.preserves_seam_depth x h).zero_iff.symm
  rw [IsZero, (s.tripleCorner x a h).2.self_of_nhds, height_zero]

lemma both (x) :
    s.f x ∈ range T.manifold.collar.boundary ↔ x ∈ range L.manifold.collar.boundary := by
  rw [← Rounding.collarCoord_hit, ← Rounding.collarCoord_hit]
  change (Rounding.collarOf T).IsZero (s.f x) ↔ (Rounding.collarOf L).IsZero x
  rw [s.side.zero_iff, ← (s.include_outer (w := False) _).zero_iff, s.ambient.zero_iff,
      s.prism.zero_iff,
    s.radialEdge, ← (s.page x).zero_iff, or_assoc]
  rfl

lemma off (x) (safe : ¬ s.Triple (s.f x)) :
    PreservesCollar (x ∈ s.fixedSet) (Rounding.collarOf L) (Rounding.collarOf T) s.f x := by
  by_cases a : s.seamCoord.IsZero (s.f x)
  swap
  ·
    exact ((s.include_outer _).leave s.f.continuous.continuousAt s.inj
      (s.prism.preservesCollar s.ambient (s.horizontal x a) (s.page x))).trans (s.side.right_only a)
  by_cases h : s.horizontalCoord.IsZero (s.i (s.f x))
  swap
  ·
    exact s.prism.preservesCollar s.side (s.preserves_seam_depth x h)
      ((s.include_outer _).leave s.f.continuous.continuousAt s.inj
        ((s.page x).trans (s.ambient.right_only h)))

  have v : ¬ s.verticalCoord.IsZero (s.i (s.f x)) := fun hv => safe ⟨a, h, hv⟩
  have e : PreservesCollar False s.outerCoord s.horizontalCoord s.i (s.f x) :=
    (s.include_outer _).trans (s.ambient.left_only v).flip
  have b := e.zero_iff.mp h
  have r :
      PreservesCollar (x ∈ s.fixedSet) s.radialCoord (roundPair s.seamCoord s.outerCoord) s.f
        x := by
    obtain ⟨no, eq⟩ := s.tripleCorner x a h
    refine .off s.f.continuous.continuousAt no ?_
    filter_upwards [eq, s.f.continuous.continuousAt.eventually (e.time b)]
      with z hz he
    rw [hz, he]
    rfl
  exact (s.prism.left_only (mt (s.page x).zero_iff.mpr v)).flip.trans
    (r.trans (s.side.pair a b))

variable {X : Type} [TopologicalSpace X]

lemma radial_agreesNearZero {g : X → L.X} {x : X} {a h : X → Half}
    (cg : ContinuousAt g x) (ca : ContinuousAt a x) (ch : ContinuousAt h x)
    (ea : AgreeNearZero (s.seamCoord.depth ∘ (s.f ∘ g)) a x)
    (eh : AgreeNearZero (s.horizontalCoord.depth ∘ s.i ∘ (s.f ∘ g)) h x) :
    AgreeNearZero (s.radialCoord.depth ∘ g) (fun z => height (a z) (h z)) x := by
  by_cases u : a x = 0
  swap
  · exact (((s.horizontal _ (mt ea.zero_iff.mp u)).agreesNearZero.comp cg).symm.trans eh).trans
      (AgreeNearZero.single ch ca u).2.symm
  by_cases v : h x = 0
  swap
  · exact (((s.preserves_seam_depth _ (mt eh.zero_iff.mp v)).agreesNearZero.comp cg).symm.trans
        ea).trans
      (AgreeNearZero.single ca ch v).1.symm
  have e := ea.zero_iff.mpr u
  have d := eh.zero_iff.mpr v
  refine AgreeNearZero.ofEq ?_
  filter_upwards [ea.germ e, eh.germ d, cg.eventually (s.tripleCorner _ e d).2]
    with z A H r using r.trans (congrArg₂ height A H)

open Gluing.Rounding Gluing.OctantChart
variable {m : ℕ} {J : OpenManifold m}

structure AdaptedChart (b : TripleCornerChart J T) : Prop where
  seamCoord (x) : AgreeNearZero (s.seamCoord.depth ∘ b.base) (fun z => z.2.1) x
  horizontalCoord (x) : AgreeNearZero (s.horizontalCoord.depth ∘ s.i ∘ b.base) (fun z => z.2.2.1) x
  verticalCoord (x) : AgreeNearZero (s.verticalCoord.depth ∘ s.i ∘ b.base) (fun z => z.2.2.2) x
  fit (y) : s.Triple y → ∃ x, b.base (x, (0, 0, 0)) = y

namespace AdaptedChart
variable {s} {b : TripleCornerChart J T} (p : s.AdaptedChart b)
include p

lemma start (x) :
    AgreeNearZero ((Rounding.collarOf L).depth ∘ (s.f.symm ∘ b.base)) (Rounding.roundFirstPair ∘
        Prod.snd) x := by
  let g := s.f.symm ∘ b.base
  have cg : Continuous g := s.f.symm.continuous.comp b.emb.continuous
  have eq : s.f ∘ g = b.base := funext fun _ => s.f.apply_symm_apply _
  refine s.prism.agreesNearZero cg.continuousAt
    (height_con.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).continuousAt
    continuous_snd.snd.snd.continuousAt
    (s.radial_agreesNearZero cg.continuousAt continuous_snd.fst.continuousAt
      continuous_snd.snd.fst.continuousAt (by rw [eq]; exact p.seamCoord x) (by rw [eq]; exact p.horizontalCoord x)) ?_
  have h := p.verticalCoord x
  rw [← eq] at h
  exact ((s.page _).agreesNearZero.comp cg.continuousAt).symm.trans h

lemma finish (x) :
    AgreeNearZero ((Rounding.collarOf T).depth ∘ b.base) (Rounding.roundLastPair ∘ Prod.snd) x :=
  s.side.agreesNearZero b.emb.continuous.continuousAt continuous_snd.fst.continuousAt
    (height_con.comp continuous_snd.snd).continuousAt (p.seamCoord x)
    (((s.include_outer (w := False) _).agreesNearZero.comp b.emb.continuous.continuousAt).symm.trans
      (s.ambient.agreesNearZero (s.cont.comp b.emb.continuous).continuousAt
        continuous_snd.snd.fst.continuousAt continuous_snd.snd.snd.continuousAt
        (p.horizontalCoord x) (p.verticalCoord x)))

lemma tripleCorner (x) : s.f.symm (b.base (x, (0, 0, 0))) ∉ s.fixedSet := by
  apply (s.tripleCorner _ ?_ ?_).1
  · rw [s.f.apply_symm_apply]; exact (p.seamCoord _).zero_iff.mpr rfl
  rw [s.f.apply_symm_apply]; exact (p.horizontalCoord _).zero_iff.mpr rfl

lemma avoid [CompactSpace J.X] :
    ∀ᶠ t in 𝓝 (0, 0, 0), ∀ x ∈ univ, s.f.symm (b.base (x, t)) ∉ s.fixedSet :=
  isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
    ((s.f.symm.continuous.comp b.emb.continuous).comp continuous_swap).continuousAt
      (x := ((0, 0, 0), x)) (s.closed.isOpen_compl.mem_nhds (p.tripleCorner x))

end AdaptedChart
end RoundingComparison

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
open CollarCoordinate Gluing.OctantChart

variable {m n : ℕ} {L T M : Region n} {J : OpenManifold m} (e : CollarRescaling)

lemma Rounding.mem_range_positiveIncl (t : Half) : t ∈ range toHalf ↔ t ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩; exact ne_of_gt (show 0 < toHalf u from u.prop.1)
  intro h
  have a : 0 < t := lt_of_le_of_ne t.prop.1 (Ne.symm h)
  exact ⟨⟨t.val, a, t.prop.2⟩, rfl⟩

lemma Rounding.mem_range_openOctant (x : Octant) :
    x ∈ range includeInterior ↔ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 := by
  rw [← Rounding.mem_range_positiveIncl, ← Rounding.mem_range_positiveIncl,
      ← Rounding.mem_range_positiveIncl]
  change x ∈ range (Prod.map toHalf (Prod.map toHalf toHalf)) ↔ _
  rw [range_prodMap, range_prodMap]
  rfl

lemma Rounding.half_zero (t) : e.half t = 0 ↔ t = 0 :=
  ⟨fun h => e.isOpenEmbedding_half.injective (h.trans e.half_zero.symm),
      fun h => by rw [h, e.half_zero]⟩

lemma Rounding.half_agreesNearZero {X : Type} [TopologicalSpace X] {f : X → Half} {x : X}
    (c : ContinuousAt f x) : AgreeNearZero (e.half ∘ f) f x := by
  refine ⟨Rounding.half_zero e _, fun h => ?_⟩
  have u := e.half_germ
  rw [← (Rounding.half_zero e _).mp h] at u
  exact c.eventually u

def Rounding.shortenOctant : Octant → Octant := Prod.map e.half (Prod.map e.half e.half)

lemma Rounding.shortenOctantOpen : IsOpenEmbedding (Rounding.shortenOctant e) :=
  e.isOpenEmbedding_half.prodMap (e.isOpenEmbedding_half.prodMap e.isOpenEmbedding_half)

lemma Rounding.shortenOctant_mem_interior (x) :
    Rounding.shortenOctant e x ∈ range includeInterior ↔ x ∈ range includeInterior := by
  simp only [Rounding.mem_range_openOctant, Rounding.shortenOctant, Prod.map_fst, Prod.map_snd, Ne,
      Rounding.half_zero]

lemma Rounding.tighten {P : Octant → Prop} (h : ∀ᶠ t in 𝓝 (0, 0, 0), P t) :
    ∃ e, ∀ t, P (Rounding.shortenOctant e t) := by
  rw [nhds_prod_eq, nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, u⟩ := mem_prod_iff.mp h
  obtain ⟨a, ha, b, hb, g⟩ := mem_prod_iff.mp ht
  obtain ⟨e, w⟩ := CollarRescaling.exists_range_subset (inter_mem hs (inter_mem ha hb))
  exact ⟨e, fun z => u ⟨(w z.1).1, g ⟨(w z.2.1).2.1, (w z.2.2).2.2⟩⟩⟩

def TripleCornerChart.restrictWidth (b : TripleCornerChart J T) : TripleCornerChart J T where
  base := b.base ∘ Prod.map id (Rounding.shortenOctant e)
  emb := b.emb.comp (IsOpenEmbedding.id.prodMap (Rounding.shortenOctantOpen e))
  atlas := {
    chart := b.atlas.chart ∘ Prod.map id (Prod.map e.pos (Prod.map e.pos e.pos))
    localDiffeo := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod J.atlas.id_local
      (SmoothStructure.LocalDiffeo.prod e.pos_local (SmoothStructure.LocalDiffeo.prod e.pos_local e.pos_local))) b.atlas.localDiffeo
    map_chart _ := b.atlas.map_chart _
    mem_inner_iff _ := (b.atlas.mem_inner_iff _).trans (Rounding.shortenOctant_mem_interior e _) }

namespace RoundingComparison.AdaptedChart
variable {s : RoundingComparison L T M} {b : TripleCornerChart J T} (p : s.AdaptedChart b)
include p

lemma focus : s.AdaptedChart (b.restrictWidth e) :=
  let c := continuous_id (X := J.X) |>.prodMap (Rounding.shortenOctantOpen e).continuous
  { seamCoord := fun _ => ((p.seamCoord _).comp c.continuousAt).trans
      (Rounding.half_agreesNearZero e continuous_snd.fst.continuousAt)
    horizontalCoord := fun _ => ((p.horizontalCoord _).comp c.continuousAt).trans
      (Rounding.half_agreesNearZero e continuous_snd.snd.fst.continuousAt)
    verticalCoord := fun _ => ((p.verticalCoord _).comp c.continuousAt).trans
      (Rounding.half_agreesNearZero e continuous_snd.snd.snd.continuousAt)
    fit := by
      intro y h
      obtain ⟨x, rfl⟩ := p.fit y h
      refine ⟨x, congrArg b.base ?_⟩
      simp [Rounding.shortenOctant] }

theorem change_piece [CompactSpace J.X] [CompactSpace L.boundary.X] [CompactSpace T.boundary.X]
    (core : L.manifold.inner.domain.X → T.manifold.inner.domain.X)
    (read : ∀ x, T.manifold.inner.f (core x) = s.f (L.manifold.inner.f x))
    (loc : L.manifold.inner.domain.atlas.LocalDiffeo T.manifold.inner.domain.atlas core) :
    ∃ F : CollaredEquiv L.overBoundary T.overBoundary,
      ∀ x ∈ s.fixedSet, x ∈ range L.manifold.collar.boundary → F.homeomorph x = s.f x := by
  let r : InteriorEquiv L T := ⟨s.f, core, s.both, read, loc⟩
  obtain ⟨e, h⟩ := Rounding.tighten p.avoid
  have q := p.focus e
  refine ChangeOfRounding.preservesAlong (f := r) (b := b.restrictWidth e)
    ⟨q.start, q.finish, fun x hx => s.off x ?_, s.closed, ?_⟩
  · intro g
    obtain ⟨y, l⟩ := q.fit _ g
    exact hx ⟨_, l⟩
  rintro x hx ⟨⟨y, t⟩, hy⟩
  apply h t y trivial
  change s.f.symm ((b.restrictWidth e).base (y, t)) ∈ s.fixedSet
  change _ = s.f x at hy
  rwa [hy, s.f.symm_apply_apply]

end RoundingComparison.AdaptedChart

end

end OAI.Geometry.Manifold.Collars
