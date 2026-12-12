import OAI.Geometry.Skein.CornerCharts
import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
A prism chart at a seam induces oriented planar corner coordinates.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing FramedFamily TangleCategory Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

variable {M : Manifold.Collars.CompactPiece 2} {W : Manifold.Collars.CompactPiece 3}
  {s : Equator W M} (v : PrismParametrization s)

open _root_.Manifold
open scoped ContDiff

lemma localDiffeoAt_flat_prod (z) : LocalDiffeoAt Flat (R.prod R) id z := by
  change @IsLocalDiffeomorphAt _ _ _ _ _ _ _ _ _ _ _ _
    𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    _ _ (chartedSpaceSelf (ℝ × ℝ)) _ _ (prodChartedSpace ℝ ℝ ℝ ℝ) ∞ id z
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact localDiffeoAt_id (A := Flat)

/- Interval projectors outside a subtype. -/

open scoped Classical in
def proj {s : Set ℝ} (a : s) (x : ℝ) : s :=
  if h : x ∈ s then ⟨x, h⟩ else a

lemma proj_val {s : Set ℝ} (a : s) {x} (hx : x ∈ s) :
    (proj a x).val = x := by simp [proj,hx]

lemma proj_continuous {s : Set ℝ} (a : s) : ContinuousOn (proj a) s :=
  IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_id.congr (fun _ hx => proj_val a hx))

def toBand : ℝ → Band := proj 0

def toOpenTime : ℝ → OpenUnit := proj ⟨1/2, by constructor <;> norm_num⟩

def toHalfInterval : ℝ → Half := proj 0

def toClosedTime : ℝ → ClosedTime := proj 0

lemma localDiffeoAt_p' {x} (hx : x ∈ OpenUnit) : LocalDiffeoAt R openUnitInterval toOpenTime x := by
  have l : LocalDiffeoAt openUnitInterval R Subtype.val ⟨x, hx⟩ :=
    Manifold.Orientation.positive_pos_val.regular _
  exact l.of_left (g := toOpenTime) (Eventually.of_forall fun z => Subtype.ext (proj_val _ z.prop))

lemma localDiffeoAt_b' {x} (hx : x ∈ Band) : LocalDiffeoAt R openBand toBand x := by
  have l : LocalDiffeoAt openBand R Subtype.val ⟨x, hx⟩ :=
    Manifold.Orientation.positive_band_val.regular _
  exact l.of_left (g := toBand) (Eventually.of_forall fun z => Subtype.ext (proj_val _ z.prop))

/- The two corner charts with totalized planar coordinates. -/

def onCylinder (M : Manifold.Collars.CompactPiece 2) (z : M.bd.X × XY) :
    M.toCollaredPiece.inside.X × OpenUnit :=
  (M.body.innerCollar (z.1, toOpenTime z.2.1), toOpenTime z.2.2)

def onWall (s : Equator W M) (z : M.bd.X × XY) : W.toCollaredPiece.inside.X :=
  W.body.innerCollar (s.tube (z.1, toBand z.2.1), toOpenTime z.2.2)

abbrev Core (M : Manifold.Collars.CompactPiece 2) :=
  M.toCollaredPiece.inside.toOpenManifold.prod openUnitInterval

lemma localDiffeoAt_cylinder {z} (hz : z.2 ∈ inside 1) :
    LocalDiffeoAt (M.bd.prod Flat) (Core M) (onCylinder M) z := by
  have h := (localDiffeoAt_p' hz.1).prod (localDiffeoAt_p' hz.2)
  have i := (localDiffeoAt_id (A := M.bd) (x := z.1)).prod (h.comp (localDiffeoAt_flat_prod z.2))

  have j (x) :
      LocalDiffeoAt (M.bd.prod (openUnitInterval.prod openUnitInterval))
        ((M.bd.prod openUnitInterval).prod openUnitInterval)
      (fun z => ((z.1, z.2.1), z.2.2)) x :=
    localDiffeoAt_diffeo (B := (M.bd.prod openUnitInterval).prod openUnitInterval)
      (Diffeomorph.prodAssoc M.bd.atlas.I unitIntervalAtlas.I unitIntervalAtlas.I _ _ _ _).symm x
  have k (x) :
      LocalDiffeoAt (M.bd.prod openUnitInterval) M.toCollaredPiece.inside.toOpenManifold
        M.body.innerCollar x :=
    M.body.innerCollar_local x
  have kp (x) :
      LocalDiffeoAt ((M.bd.prod openUnitInterval).prod openUnitInterval) (Core M)
        (Prod.map M.body.innerCollar id) x :=
    (k x.1).prod localDiffeoAt_id
  exact (kp _).comp ((j _).comp i)

lemma localDiffeoAt_wall {z} (hz : z.2 ∈ square 1) :
    LocalDiffeoAt (M.bd.prod Flat) W.toCollaredPiece.inside.toOpenManifold (onWall s) z := by
  have h := (localDiffeoAt_b' hz.1).prod (localDiffeoAt_p' hz.2)
  have i := (localDiffeoAt_id (A := M.bd) (x := z.1)).prod (h.comp (localDiffeoAt_flat_prod z.2))
  have j (x) :
      LocalDiffeoAt (M.bd.prod (openBand.prod openUnitInterval))
        ((M.bd.prod openBand).prod openUnitInterval)
      (fun z => ((z.1, z.2.1), z.2.2)) x :=
    localDiffeoAt_diffeo (B := (M.bd.prod openBand).prod openUnitInterval)
      (Diffeomorph.prodAssoc M.bd.atlas.I bandAtlas.I unitIntervalAtlas.I _ _ _ _).symm x
  have k (x) : LocalDiffeoAt (M.bd.prod openBand) W.bd s.tube x := s.smoothCut.tube_local x
  have l (x) :
      LocalDiffeoAt (W.bd.prod openUnitInterval) W.toCollaredPiece.inside.toOpenManifold
        W.body.innerCollar x :=
    W.body.innerCollar_local x
  have kp (x) :
      LocalDiffeoAt ((M.bd.prod openBand).prod openUnitInterval) (W.bd.prod openUnitInterval)
      (Prod.map s.tube id) x := (k x.1).prod localDiffeoAt_id
  exact (l _).comp ((kp _).comp ((j _).comp i))

lemma rise_injective {n} (M : Manifold.Collars.CompactPiece n) : Injective M.body.innerCollar := by
  intro x y h
  have e := M.body.collar.emb.injective
    (((M.body.map_innerCollar x).symm.trans (congrArg _ h)).trans (M.body.map_innerCollar y))
  exact Prod.ext (congrArg (fun z : M.bd.X × Half => z.1) e)
    (Subtype.ext (congrArg (fun z => z.2.val) e))

lemma proj_inj {s : Set ℝ} (a : s) : InjOn (proj a) s :=
  fun _ hx _ hy e => (proj_val a hx).symm.trans
    ((congrArg Subtype.val e).trans (proj_val a hy))

lemma cylinder_inj : InjOn (onCylinder M) {z | z.2 ∈ inside 1} := by
  intro x hx y hy e
  obtain ⟨e, f⟩ := Prod.mk.inj e
  obtain ⟨p, q⟩ := Prod.mk.inj (rise_injective M e)
  exact Prod.ext p (Prod.ext (proj_inj _ hx.1 hy.1 q) (proj_inj _ hx.2 hy.2 f))

lemma wall_inj : InjOn (onWall s) {z | z.2 ∈ square 1} := by
  intro x hx y hy e
  obtain ⟨e, f⟩ := Prod.mk.inj (rise_injective W e)
  obtain ⟨p, q⟩ := Prod.mk.inj (s.isOpenEmbedding_tube.injective e)
  exact Prod.ext p (Prod.ext (proj_inj _ hx.1 hy.1 q) (proj_inj _ hx.2 hy.2 f))

structure FactorsCorner (F : CornerChart) : Prop where
  maps : MapsTo F.f (inside F.d) (square 1)
  factor {p} (y : M.bd.X) : p ∈ inside F.d →
    v.interiorDiffeo (onCylinder M (y, p)) = onWall s (y, F.f p)

lemma half_val {x} (h : x ∈ Half) : (toHalfInterval x).val = x := proj_val _ h

lemma pos_val {x} (h : x ∈ OpenUnit) : (toOpenTime x).val = x := proj_val _ h

lemma band_val {x} (h : x ∈ Band) : (toBand x).val = x := proj_val _ h

lemma tick_val {x} (h : x ∈ ClosedTime) : (toClosedTime x).val = x := proj_val _ h

lemma enter {n} (M : Manifold.Collars.CompactPiece n) (y : M.bd.X) {x} (hx : x ∈ OpenUnit) :
    M.toCollaredPiece.interiorInclusion (M.body.innerCollar (y, toOpenTime x)) =
      M.toCollaredPiece.collar y (toHalfInterval x) := by
  refine (M.body.map_innerCollar _).trans (congrArg (M.toCollaredPiece.collar y) (Subtype.ext ?_))
  exact (pos_val hx).trans (half_val (Ioo_subset_Ico_self hx)).symm

private structure CornerCoordinates where
  d : ℝ
  pos : 0 < d
  small : d < 1
  z : XY → Band × Half
  eqn (y : M.bd.X) {p} (hp : p ∈ strip d) :
    v.parametrize (M.toCollaredPiece.collar y (toHalfInterval p.1), toClosedTime p.2) =
      W.toCollaredPiece.collar (s.tube (y, (z p).1)) (z p).2

private lemma cornerCoordinates : Nonempty (CornerCoordinates v) := by
  obtain ⟨d, d0, D⟩ := v.product
  have h (p) (hp : p ∈ strip d.val) :
      ∃ z : Band × Half, ∀ y : M.bd.X,
        v.parametrize (M.toCollaredPiece.collar y (toHalfInterval p.1), toClosedTime p.2) =
          W.toCollaredPiece.collar (s.tube (y, z.1)) z.2 := by
    have a : p.1 ∈ Half := ⟨hp.1.1, hp.1.2.trans d.2.2⟩
    obtain ⟨w, m, h⟩ := D (toHalfInterval p.1) (toClosedTime p.2)
      (show (toHalfInterval p.1).val < d.val from (half_val a).trans_lt hp.1.2)
    exact ⟨(w, m), h⟩
  choose! z Z using h
  exact ⟨d.val, d0, d.2.2, z, fun y _ hp => Z _ hp y⟩

namespace CornerCoordinates

variable {v} (a : CornerCoordinates v)

private def f (p : XY) : XY := ((a.z p).1.val, (a.z p).2.val)

private lemma coordinates_eq {p} (hp : p ∈ strip a.d) {y : M.bd.X} {w : Band} {h : Half}
    (e : v.parametrize (M.toCollaredPiece.collar y (toHalfInterval p.1), toClosedTime p.2) =
      W.toCollaredPiece.collar (s.tube (y, w)) h) :
    a.f p = (w.val, h.val) := by
  obtain ⟨q, r⟩ := Prod.mk.inj
    (W.body.collar.emb.injective ((a.eqn y hp).symm.trans e))
  obtain ⟨-, p⟩ := Prod.mk.inj (s.isOpenEmbedding_tube.injective q)
  rw [← p, ← r]
  rfl

variable (y : M.bd.X)
include y

private lemma center {t} (ht : t ∈ Icc (0 : ℝ) 1) : a.f (0, t) = 0 := by
  refine a.coordinates_eq (y := y) (w := 0) (h := 0) ⟨⟨le_rfl, a.pos⟩, ht⟩ ?_
  have : toHalfInterval (0, t).1 = 0 := Subtype.ext (half_val ⟨le_rfl, zero_lt_one⟩)
  rw [this, v.side]

private lemma continuous : ContinuousOn a.f (strip a.d) := by
  have h : ContinuousOn
      (fun p => v.parametrize (M.toCollaredPiece.collar y (toHalfInterval p.1), toClosedTime p.2)) (strip a.d) := by
    apply v.parametrize.continuous.comp_continuousOn
    have g : Continuous (M.toCollaredPiece.collar y) :=
      M.body.collar.emb.continuous.comp (continuous_const.prodMk continuous_id)
    refine (g.comp_continuousOn ?_).prodMk ?_
    · exact (proj_continuous _).comp continuousOn_fst
        (fun p hp => ⟨hp.1.1, hp.1.2.trans a.small⟩)
    · exact (proj_continuous _).comp continuousOn_snd (fun _ hp => hp.2)
  have h₂ : ContinuousOn
      (fun p => (s.tube (y, (a.z p).1), (a.z p).2)) (strip a.d) :=
    W.body.collar.emb.isInducing.continuousOn_iff.mpr
      (h.congr (fun _ hp => (a.eqn y hp).symm))
  have h₁ : ContinuousOn (fun p => (y, (a.z p).1)) (strip a.d) :=
    s.isOpenEmbedding_tube.isInducing.continuousOn_iff.mpr h₂.fst
  exact (continuous_subtype_val.comp_continuousOn h₁.snd).prodMk
    (continuous_subtype_val.comp_continuousOn h₂.snd)

private lemma image {p} (hp : p ∈ inside a.d) :
    a.f p ∈ square 1 ∧
    v.interiorDiffeo (onCylinder M (y, p)) = onWall s (y, a.f p) := by
  have x : p.1 ∈ OpenUnit := ⟨hp.1.1, hp.1.2.trans a.small⟩
  have t : closedTime (toOpenTime p.2) = toClosedTime p.2 :=
    Subtype.ext ((pos_val hp.2).trans (tick_val (Ioo_subset_Icc_self hp.2)).symm)

  have q : W.toCollaredPiece.interiorInclusion (v.interiorDiffeo (onCylinder M (y, p))) =
      W.toCollaredPiece.collar (s.tube (y, (a.z p).1)) (a.z p).2 := by
    dsimp [onCylinder]
    rw [← v.via, enter M y x, t]
    exact a.eqn y (inside_strip hp)
  have pos : (a.z p).2.val ∈ OpenUnit := by
    refine ⟨lt_of_le_of_ne (a.z p).2.2.1 ?_, (a.z p).2.2.2⟩
    intro e
    rw [show (a.z p).2 = 0 from Subtype.ext e.symm] at q
    exact W.body.inner_not_boundary _ ⟨_, q.symm⟩
  refine ⟨⟨(a.z p).1.2, pos⟩, W.body.inner.open_emb.injective (q.trans ?_)⟩
  change _ = W.toCollaredPiece.interiorInclusion
    (W.body.innerCollar (s.tube (y, toBand (a.z p).1.val), toOpenTime (a.z p).2.val))
  rw [enter W _ pos, show toBand (a.z p).1.val = (a.z p).1 from Subtype.ext (band_val (a.z p).1.2),
    show toHalfInterval (a.z p).2.val = (a.z p).2 from Subtype.ext (half_val (a.z p).2.2)]

private lemma inj : InjOn a.f (inside a.d) := by
  intro p hp q hq e
  have l : onCylinder M (y, p) = onCylinder M (y, q) :=
    v.interiorDiffeo.injective (by
      change v.interiorDiffeo _ = v.interiorDiffeo _
      rw [(a.image y hp).2, (a.image y hq).2, e])
  exact (Prod.mk.inj
    (cylinder_inj (inside_mono a.small.le hp) (inside_mono a.small.le hq) l)).2

private lemma localDiffeoAt {p} (hp : p ∈ inside a.d) : LocalDiffeoAt Flat Flat a.f p := by
  let z := (y, p)
  let g := Prod.map (id : M.bd.X → M.bd.X) a.f
  have front : LocalDiffeoAt (M.bd.prod Flat) W.toCollaredPiece.inside.toOpenManifold
      (onWall s ∘ g) z := by
    have h :
        LocalDiffeoAt (Core M) W.toCollaredPiece.inside.toOpenManifold v.interiorDiffeo
          (onCylinder M z) :=
      localDiffeoAt_diffeo v.interiorDiffeo _
    refine (h.comp (localDiffeoAt_cylinder (inside_mono a.small.le hp))).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (inside_open.mem_nhds hp)]
      with x hx using (a.image x.1 hx).2
  have w :
      LocalDiffeoAt (M.bd.prod Flat) W.toCollaredPiece.inside.toOpenManifold (onWall s) (g z) :=
    localDiffeoAt_wall (a.image y hp).1
  have c : ContinuousAt g z :=
    continuousAt_fst.prodMk (((a.continuous y).mono inside_strip).continuousAt (x := z.2)
      (inside_open.mem_nhds hp) |>.comp continuousAt_snd)
  have G := (w.localDiffeoAt_inv.comp front).congr (c.eventually w.left)
  exact localDiffeoAt_slice (A := M.bd) (B := Flat) (C := Flat) (p := y) (x := p)
    (f := a.f ∘ Prod.snd) G

omit y in
private lemma approach (g : XY → ℝ) {s₀ : Set XY} {z : XY}
    (c : ContinuousAt g z) (e : g z = 0) (n : ∀ᶠ p in 𝓝[s₀] z, g p ∈ Half) :
    Tendsto (toHalfInterval ∘ g) (𝓝[s₀] z) (𝓝 0) := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have q := (e ▸ c.tendsto).mono_left (nhdsWithin_le_nhds (s := s₀))
  exact q.congr' (n.mono fun p hp => (half_val hp).symm)

private lemma approach_both {u} (hu : u ∈ Ioo 0 a.d) (g : XY → ℝ) (t : ℝ)
    (c : ContinuousAt g (u, t)) (e : g (u, t) = 0)
    (n : ∀ᶠ p in 𝓝[strip a.d] (u, t), g p ∈ Half) :
    Tendsto (fun p => (M.body.innerCollar (y, toOpenTime p.1), toHalfInterval (g p)))
      (𝓝[strip a.d] (u, t)) (𝓝 (M.body.innerCollar (y, toOpenTime u), 0)) := by
  have j :
      LocalDiffeoAt (M.bd.prod openUnitInterval) M.toCollaredPiece.inside.toOpenManifold
        M.body.innerCollar (y, toOpenTime u) :=
    M.body.innerCollar_local _
  have u' : u ∈ OpenUnit := ⟨hu.1, hu.2.trans a.small⟩
  exact (j.continuous.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds ((localDiffeoAt_p' u').continuous.tendsto.comp
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))).prodMk_nhds
    (approach g c e n)

private lemma left {u} (hu : u ∈ Ioo 0 a.d) :
    ∀ᶠ p in 𝓝[strip a.d] (u, 0), a.f p = (-p.1, p.2) := by
  have m : ∀ᶠ p in 𝓝[strip a.d] (u, 0), p.2 ∈ Half := by
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually
      (eventually_lt_nhds zero_lt_one)] with _ hp lt using ⟨hp.2.1, lt⟩
  have q := a.approach_both y hu Prod.snd 0 continuousAt_snd rfl m
  filter_upwards [self_mem_nhdsWithin, m,
    continuousWithinAt_fst.eventually (eventually_gt_nhds hu.1),
    q.eventually (v.bottom _)] with p hp h x eq
  have pos : p.1 ∈ OpenUnit := ⟨x, hp.1.2.trans a.small⟩
  have l := half_val (Ioo_subset_Ico_self pos)
  refine (a.coordinates_eq (w := Band.neg (toHalfInterval p.1)) (h := toHalfInterval p.2)
      (y := y) hp ?_).trans
    (Prod.ext (congrArg Neg.neg l) (half_val h))
  rw [← enter M y pos, s.tube_neg]
  rw [s.viaLeft] at eq
  refine (Eq.trans ?_ eq).trans (congrArg (fun x => W.toCollaredPiece.collar (s.i x)
        (toHalfInterval p.2))
    (enter M y pos))
  exact congrArg (fun t => v.parametrize (_, t)) (Subtype.ext ((tick_val hp.2).trans
        (half_val h).symm))

private lemma right {u} (hu : u ∈ Ioo 0 a.d) :
    ∀ᶠ p in 𝓝[strip a.d] (u, 1), a.f p = (p.1, 1-p.2) := by
  have m : ∀ᶠ p in 𝓝[strip a.d] (u, 1), 1-p.2 ∈ Half := by
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.eventually
      (eventually_gt_nhds zero_lt_one)] with _ hp pos
    exact ⟨sub_nonneg.mpr hp.2.2, sub_lt_self _ pos⟩
  have q := a.approach_both y hu (fun p => 1-p.2) 1 (by fun_prop) (sub_self _) m
  filter_upwards [self_mem_nhdsWithin, m,
    continuousWithinAt_fst.eventually (eventually_gt_nhds hu.1),
    q.eventually (v.top _)] with p hp h x eq
  have pos : p.1 ∈ OpenUnit := ⟨x, hp.1.2.trans a.small⟩
  have l := half_val (Ioo_subset_Ico_self pos)
  refine (a.coordinates_eq (w := Band.pos (toHalfInterval p.1)) (h := toHalfInterval (1-p.2))
      (y := y) hp ?_).trans
    (Prod.ext l (half_val h))
  rw [← enter M y pos, s.tube_pos]
  rw [s.viaRight] at eq
  refine (Eq.trans ?_ eq).trans (congrArg (fun x => W.toCollaredPiece.collar (s.j x)
        (toHalfInterval (1-p.2)))
    (enter M y pos))
  refine congrArg (fun t => v.parametrize (_, t)) (Subtype.ext ?_)
  change (toClosedTime p.2).val = 1 - (toHalfInterval (1-p.2)).val
  rw [tick_val hp.2, half_val h, sub_sub_cancel]

end CornerCoordinates

/-- Induced fan. Seam-point argument used just to exclude empty seam. -/
lemma factorsCorner (y : M.bd.X) : ∃ F : CornerChart, FactorsCorner v F := by
  obtain ⟨a⟩ := cornerCoordinates v
  let F : CornerChart :=
    { d := a.d
      pos := a.pos
      small := a.small
      f := a.f
      continuous := a.continuous y
      center := a.center y
      left := a.left y
      right := a.right y
      north := fun hp => (a.image y hp).1.2.1
      inj := a.inj y
      localDiffeoAt := a.localDiffeoAt y }
  exact ⟨F, fun _ hp => (a.image y hp).1, fun z hp => (a.image z hp).2⟩

/- On either horizontal end, interior identifications are exact over short collars (uniform on
compact subsets of M-int). -/

def flipTime (t : OpenUnit) : OpenUnit :=
  ⟨1-t.val, sub_pos.mpr t.2.2, sub_lt_self _ t.2.1⟩

def west (s : Equator W M) (z : M.toCollaredPiece.inside.X × OpenUnit) :=
  W.body.innerCollar (s.left.f z.1, z.2)

def east (s : Equator W M) (z : M.toCollaredPiece.inside.X × OpenUnit) :=
  W.body.innerCollar (s.right.f z.1, z.2)

lemma ends_iso {K : Set M.toCollaredPiece.inside.X} (hc : IsCompact K) :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K, ∀ t : OpenUnit, t.val < d →
      west s =ᶠ[𝓝 (x, t)] v.interiorDiffeo ∧ east s =ᶠ[𝓝 (x, t)] v.interiorDiffeo ∘
        Prod.map id flipTime := by
  let P (z : M.toCollaredPiece.inside.X × Half) :=
    let x := z.1
    let t := z.2
    v.parametrize (M.toCollaredPiece.interiorInclusion x, ⟨t.val, t.2.1, t.2.2.le⟩)
      = W.toCollaredPiece.collar (s.left.f x) t ∧
    v.parametrize (M.toCollaredPiece.interiorInclusion x, ⟨1-t.val, sub_nonneg.mpr t.2.2.le, sub_le_self _ t.2.1⟩)
      = W.toCollaredPiece.collar (s.right.f x) t
  have h : ∀ᶠ u in 𝓝 (0 : Half), ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, u), P z :=
    tube hc fun x _ => eventually_eventually_nhds.mpr ((v.bottom x).and (v.top x))

  obtain ⟨r, r0, R⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d, d0, lt⟩ := exists_between (lt_min r0 zero_lt_one)
  obtain ⟨dr, d1⟩ := lt_min_iff.mp lt
  refine ⟨d, ⟨d0, d1⟩, fun x hx t td => ?_⟩
  have ht : toHalf t ∈ Metric.ball (0 : Half) r := by
    show dist t.val 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_pos t.2.1]
    exact td.trans dr
  have c : Tendsto (fun z : M.toCollaredPiece.inside.X × OpenUnit => (z.1, toHalf z.2))
      (𝓝 (x, t)) (𝓝 (x, toHalf t)) :=
    (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).continuousAt
  have ev := c.eventually (R ht x hx)
  constructor
  · filter_upwards [ev] with z e
    exact W.body.inner.open_emb.injective
      ((W.body.map_innerCollar _).trans (e.1.symm.trans (v.via _ _)))
  · filter_upwards [ev] with z e
    exact W.body.inner.open_emb.injective
      ((W.body.map_innerCollar _).trans (e.2.symm.trans (v.via _ (flipTime _))))

lemma west_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval
        M.toCollaredPiece.inside.orientation) W.toCollaredPiece.inside.orientation (west s) := by
  have l :
      Manifold.Orientation.PreservesOrientation M.toCollaredPiece.inside.orientation.neg
        W.toCollaredPiece.orientedBoundary.orientation s.left.f :=
    s.left.preservesOrientation
  have c :=
    l.prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.openIntervalOrientation)
  rw [← Manifold.Orientation.withOpenInterval_eq, ← Manifold.Orientation.withOpenInterval_eq,
      Manifold.Orientation.withOpenInterval_neg] at c
  have g := c.negR
  exact g.comp (Manifold.Orientation.positive_innerCollar _ _)

lemma iso_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval
        M.toCollaredPiece.inside.orientation) W.toCollaredPiece.inside.orientation
      v.interiorDiffeo := by
  apply Manifold.Orientation.positive_of
  rintro ⟨x, t⟩
  obtain ⟨d, ⟨d0, d1⟩, ends⟩ := ends_iso v (K := {x}) isCompact_singleton
  let t₀ : OpenUnit := ⟨d/2, half_pos d0, (half_lt_self d0).trans d1⟩
  have pos := (west_positive.pointwise _).germ (ends x rfl t₀ (half_lt_self d0)).1
  have : PreconnectedSpace OpenUnit := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have c : IsPreconnected ({x} ×ˢ (univ : Set ↥OpenUnit)) :=
    isPreconnected_singleton.prod isPreconnected_univ
  exact pos.extend c (fun z _ => localDiffeoAt_diffeo (A := Core M)
      (B := W.toCollaredPiece.inside.toOpenManifold)
    v.interiorDiffeo z) ⟨rfl, trivial⟩ ⟨rfl, trivial⟩

end

end OAI.Geometry.Skein.PrismEvaluation
