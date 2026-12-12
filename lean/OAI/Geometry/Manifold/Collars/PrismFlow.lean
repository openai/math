import OAI.Geometry.Manifold.Collars.PrismFaces

/-!
An interior flow matches the product coordinates to the rounded faces of a prism.
-/

/-! Change arclength in the rounded collar using the pinching formula, identically off the
chart. Interior restriction, given by a triangular map with positive-speed slices in the
chart, is a diffeomorphism. Also prove exact action on raw collars in the needed face germs,
hence on the raw box there. -/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

namespace BoundaryStretch

open Skein.FramedFamily
variable (f : BoundaryStretch) {n : ℕ} (A : OpenManifold n)

abbrev collarPinch : (A.X × Half) × Wide → (A.X × Half) × Wide :=
  «over» (fun p => f.pinch p.1.2 p.2)

abbrev interiorPinch : (A.X × OpenUnit) × Wide → (A.X × OpenUnit) × Wide :=
  «over» (fun p => f.pinchSlice p.1.2 p.2)

lemma collarPinch_continuous : Continuous (f.collarPinch A) :=
  continuous_fst.prodMk (f.pinch_continuous.comp (continuous_fst.snd.prodMk continuous_snd))

lemma interiorPinch_bij : Bijective (f.interiorPinch A) := by
  constructor
  · rintro ⟨p, a⟩ ⟨q, b⟩ h
    obtain ⟨rfl, g⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((f.pinchSlice p.2).injective g)
  rintro ⟨p, a⟩
  obtain ⟨b, rfl⟩ := (f.pinchSlice p.2).surjective a
  exact ⟨(p, b), rfl⟩

lemma interiorPinch_local :
    ((A.atlas.prod unitIntervalAtlas).prod wideAtlas).LocalDiffeo
      ((A.atlas.prod unitIntervalAtlas).prod wideAtlas)
      (f.interiorPinch A) := by
  let C := (A.prod openUnitInterval).prod wideManifold
  let d (x : C.X) : OpenUnit := (x.1 : A.X × OpenUnit).2
  let a (x : C.X) : Wide := x.2
  let p (x : C.X) : Wide := f.pinchSlice (d x) (a x)
  have hd (x) : SmoothAt C openUnitInterval d x := smoothAt_fst.snd
  have ha (x) : SmoothAt C wideManifold a x := smoothAt_snd
  have hp (z) : SmoothAt C wideManifold p z := by
    apply Eventually.of_forall
    intro x
    refine SmoothStructure.contMDiffAt_cancel_left (A := C.atlas) (localDiffeo_val (-2) 2 (p x))
      Subtype.val_injective ?_
    have d' : ContMDiffAt C.atlas.I 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ d) x :=
      ((localDiffeo_val 0 1).contMDiff (d x)).comp x (Eventually.self_of_nhds (hd x))
    have a' : ContMDiffAt C.atlas.I 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ a) x :=
      ((localDiffeo_val (-2) 2).contMDiff (a x)).comp x (Eventually.self_of_nhds (ha x))
    have via := (Pinch.act_smooth f ((d x).val, (a x).val)
      (d x).2.1).contMDiffAt.comp x (d'.prodMk_space a')
    exact via
  rintro ⟨⟨y, d⟩, a⟩
  exact SmoothAt.localDiffeoAt_over (A := A.prod openUnitInterval) (B := wideManifold)
    (C := wideManifold)
    (hp ((y, d), a)) ((f.pinchSlice d).isLocalDiffeomorph a)

lemma collarPinch_support [CompactSpace A.X] :
    ∃ K : Set ((A.X × Half) × Wide), IsCompact K ∧
      ∀ p, p ∉ K → f.collarPinch A p = p := by
  let depths := {d : Half | d.val ≤ 1/2}
  let width := {a : Wide | |a.val| ≤ 3/2}
  have cd : IsCompact depths := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' depths = Icc 0 (1/2) by
      ext d
      exact ⟨fun ⟨t, h, e⟩ => e ▸ (show t.val ∈ _ from ⟨t.2.1, h⟩),
        fun h => ⟨⟨d,h.1,by linarith [h.2]⟩,h.2,rfl⟩⟩]
    exact isCompact_Icc
  have cw : IsCompact width := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' width = Icc (-(3/2)) (3/2) by
      ext a
      exact ⟨fun ⟨t, h, e⟩ => e ▸ (show t.val ∈ _ from abs_le.mp h),
        fun h => ⟨⟨a,by linarith [h.1],by linarith [h.2]⟩,abs_le.mpr h,rfl⟩⟩]
    exact isCompact_Icc
  refine ⟨_, (isCompact_univ.prod cd).prod cw, ?_⟩
  rintro ⟨⟨y, d⟩, a⟩ h
  rcases le_total (1/2) d.val with l|r
  · exact Prod.ext rfl (f.pinch_deep d l a)
  have g : ¬ |a.val| ≤ 3/2 := fun b => h ⟨⟨trivial,r⟩,b⟩
  exact Prod.ext rfl (f.pinch_fixed d a (lt_of_not_ge g).le)

end BoundaryStretch

-- Turn the last two arguments, including the closed depth coordinate.
private def flipTail (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : ((X × Y) × Z) ≃ₜ ((X × Z) × Y) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

variable (f : BoundaryStretch)

def collarCoords (p : (t.page.bd.X × Half) × Wide) : W.X :=
  W.toCollaredPiece.collar (t.arc (p.1.1, p.2)) p.1.2

lemma collarCoords_embedding : Topology.IsOpenEmbedding t.collarCoords :=
  W.body.collar.emb.comp ((t.arc_embedding.prodMap Topology.IsOpenEmbedding.id).comp
    (flipTail _ _ _).isOpenEmbedding)

def interiorCoords (p : (t.page.bd.X × OpenUnit) × Wide) : W.toCollaredPiece.inside.X :=
  W.body.innerCollar (t.arc (p.1.1, p.2), p.1.2)

lemma interiorCoords_local :
    ((t.page.bd.atlas.prod unitIntervalAtlas).prod wideAtlas).LocalDiffeo
      W.toCollaredPiece.inside.atlas t.interiorCoords :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
    (t.page.bd.atlas.swapLast unitIntervalAtlas wideAtlas).isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.prod t.arc_local unitIntervalAtlas.id_local)) W.body.innerCollar_local

lemma interiorCoords_collarCoords (p) :
    W.toCollaredPiece.interiorInclusion (t.interiorCoords p) =
      t.collarCoords (Prod.map (Prod.map id toHalf) id p) :=
  W.body.map_innerCollar (t.arc (p.1.1, p.2), p.1.2)

lemma interiorCoords_injective : Injective t.interiorCoords := by
  intro p q h
  have k := (t.interiorCoords_collarCoords p).symm.trans
    ((congrArg W.toCollaredPiece.interiorInclusion h).trans (t.interiorCoords_collarCoords q))
  exact ((injective_id.prodMap isOpenEmbedding_toHalf.injective).prodMap injective_id)
    (t.collarCoords_embedding.injective k)

lemma interiorCoords_mem (z : W.toCollaredPiece.inside.X)
    (hz : W.toCollaredPiece.interiorInclusion z ∈ range t.collarCoords) : z ∈
      range t.interiorCoords := by
  obtain ⟨⟨⟨y, d⟩, a⟩, h⟩ := hz
  have dp : d ≠ 0 := by
    rintro rfl
    exact W.body.inner_not_boundary z ⟨t.arc (y, a), h⟩
  obtain ⟨u, rfl⟩ := Band.exists_toHalf dp
  exact ⟨((y, u), a), W.body.inner.open_emb.injective
    ((t.interiorCoords_collarCoords _).trans h)⟩

def flow : W.X → W.X :=
  extend t.collarCoords (t.collarCoords ∘ f.collarPinch t.page.bd) id

lemma flow_collarCoords (p) :
    t.flow f (t.collarCoords p) = t.collarCoords (f.collarPinch t.page.bd p) :=
  t.collarCoords_embedding.injective.extend_apply _ _ _

lemma flow_arc (y : t.page.bd.X) (a : Wide) (d : Half) :
    t.flow f (W.toCollaredPiece.collar (t.arc (y, a)) d) =
      W.toCollaredPiece.collar (t.arc (y, f.pinch d a)) d :=
  t.flow_collarCoords f ((y, d), a)

lemma flow_off {x : W.X} (hx : x ∉ range t.collarCoords) : t.flow f x = x :=
  extend_apply' _ _ x hx

lemma flow_far {x : W.X} (hx : x ∉ range t.collarCoords) :
    t.flow f =ᶠ[𝓝 x] id := by
  obtain ⟨K, k, out⟩ := f.collarPinch_support t.page.bd
  filter_upwards [(k.image t.collarCoords_embedding.continuous).isClosed.isOpen_compl.mem_nhds
    (show x ∉ t.collarCoords '' K from fun ⟨p, _, h⟩ => hx ⟨p, h⟩)] with z hz
  by_cases h : z ∈ range t.collarCoords
  · obtain ⟨p, rfl⟩ := h
    rw [t.flow_collarCoords, out p (fun hp => hz ⟨p, hp, rfl⟩)]
    rfl
  exact t.flow_off f h

lemma flow_continuous : Continuous (t.flow f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ range t.collarCoords
  · obtain ⟨p, rfl⟩ := h
    apply t.collarCoords_embedding.continuousAt_iff.mp
    rw [show t.flow f ∘ t.collarCoords = t.collarCoords ∘ f.collarPinch t.page.bd from
      funext (t.flow_collarCoords f)]
    exact (t.collarCoords_embedding.continuous.comp (f.collarPinch_continuous _)).continuousAt
  exact continuousAt_id.congr (t.flow_far f h).symm

private def interiorFlow : W.toCollaredPiece.inside.X → W.toCollaredPiece.inside.X :=
  extend t.interiorCoords (t.interiorCoords ∘ f.interiorPinch t.page.bd) id

private lemma interiorFlow_interiorCoords (p) :
    t.interiorFlow f (t.interiorCoords p) = t.interiorCoords (f.interiorPinch t.page.bd p) :=
  t.interiorCoords_injective.extend_apply _ _ _

private lemma interiorFlow_off {z} (hz : z ∉ range t.interiorCoords) : t.interiorFlow f z = z :=
  extend_apply' _ _ z hz

private lemma interiorInclusion_flow (z) :
    W.toCollaredPiece.interiorInclusion (t.interiorFlow f z) =
      t.flow f (W.toCollaredPiece.interiorInclusion z) := by
  by_cases hz : z ∈ range t.interiorCoords
  · obtain ⟨p, rfl⟩ := hz
    rw [t.interiorFlow_interiorCoords, t.interiorCoords_collarCoords, t.interiorCoords_collarCoords,
        t.flow_collarCoords]
    rfl
  rw [t.interiorFlow_off f hz, t.flow_off f (mt (t.interiorCoords_mem _) hz)]

private lemma interiorFlow_bij : Bijective (t.interiorFlow f) := by
  have iff' (z) : t.interiorFlow f z ∈ range t.interiorCoords ↔ z ∈ range t.interiorCoords := by
    by_cases hz : z ∈ range t.interiorCoords
    · refine iff_of_true ?_ hz
      obtain ⟨p, rfl⟩ := hz
      exact ⟨_, (t.interiorFlow_interiorCoords f p).symm⟩
    rw [t.interiorFlow_off f hz]
  constructor
  · intro x y h
    have k : x ∈ range t.interiorCoords ↔ y ∈ range t.interiorCoords := by rw [← iff',h,iff']
    by_cases hx : x ∈ range t.interiorCoords
    · obtain ⟨q, rfl⟩ := k.mp hx
      obtain ⟨p, rfl⟩ := hx
      rw [t.interiorFlow_interiorCoords, t.interiorFlow_interiorCoords] at h
      rw [(f.interiorPinch_bij _).1 (t.interiorCoords_injective h)]
    rwa [t.interiorFlow_off f hx, t.interiorFlow_off f (mt k.mpr hx)] at h
  intro z
  by_cases hz : z ∈ range t.interiorCoords
  · obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := (f.interiorPinch_bij t.page.bd).2 p
    exact ⟨_, t.interiorFlow_interiorCoords f q⟩
  exact ⟨z, t.interiorFlow_off f hz⟩

private lemma interiorFlow_local :
    W.toCollaredPiece.inside.atlas.LocalDiffeo W.toCollaredPiece.inside.atlas
      (t.interiorFlow f) := by
  intro z
  by_cases hz : z ∈ range t.interiorCoords
  · obtain ⟨p, rfl⟩ := hz
    apply SmoothStructure.LocalDiffeoAt.cancel_right (t.interiorCoords_local p)
    rw [show t.interiorFlow f ∘ t.interiorCoords = t.interiorCoords ∘ f.interiorPinch t.page.bd from
      funext (t.interiorFlow_interiorCoords f)]
    exact SmoothStructure.LocalDiffeo.comp (f.interiorPinch_local _) t.interiorCoords_local _
  apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
    (W.toCollaredPiece.inside.atlas.id_local z)
  filter_upwards [W.body.inner.open_emb.continuous.continuousAt.eventually
    (t.flow_far f (mt (t.interiorCoords_mem _) hz))] with p hp
  exact W.body.inner.open_emb.injective ((t.interiorInclusion_flow f p).trans hp).symm

def interiorFlowDiffeo : W.toCollaredPiece.inside.atlas.Diffeo W.toCollaredPiece.inside.atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (t.interiorFlow_local f) (t.interiorFlow_bij f)

lemma interiorFlowDiffeo_flow (z) :
    W.toCollaredPiece.interiorInclusion (t.interiorFlowDiffeo f z) =
      t.flow f (W.toCollaredPiece.interiorInclusion z) :=
  t.interiorInclusion_flow f z

lemma flow_face (e : End) (x : t.page.X) (c : Half)
    (hx : x ∉ t.page.body.collar.truncation c) (d : Half) (hd : d.val ≤ 1/4) (hc : d ≤ c) :
    t.flow f (W.toCollaredPiece.collar (t.face e x) d) =
      W.toCollaredPiece.collar (t.extendedFace f e x) d := by
  by_cases h : x ∈ range t.page.body.collar.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := h
    have hu : d.val ≤ u.val :=
      le_trans hc (le_of_not_ge (fun l => hx ((t.page.body.collar.mem_truncation_iff ..).mpr l)))
    rw [← t.arc_outer, t.flow_arc, t.extendedFace_arc,
       f.pinch_outer e u d hd (by linarith [d.2.1])]
  rw [t.extendedFace_off f e h]
  apply t.flow_off
  rintro ⟨⟨⟨y, d'⟩, a⟩, k⟩
  have er : t.arc (y, a) = t.face e x :=
    (Prod.mk.inj (W.body.collar.emb.injective k)).1
  exact h ((t.face_mem_arc ..).mp ⟨_, er⟩)

lemma outwardLip (M : CollaredPiece n) (z : M.inside.X) :
    ∃ c : Half, 0 < c ∧ M.interiorInclusion z ∉ M.body.collar.truncation c := by
  by_cases h : M.interiorInclusion z ∈ range M.body.collar.map
  · obtain ⟨⟨y, d⟩, k⟩ := h
    have hp : 0 < d.val := Half.coe_gt_of_ne_zero (by
      rintro rfl
      exact M.body.inner_not_boundary z ⟨_, k⟩)
    obtain ⟨c, cp, cd⟩ := exists_between hp
    refine ⟨⟨c, cp.le, cd.trans d.2.2⟩, cp, ?_⟩
    rw [← k, M.body.collar.mem_truncation_iff]
    exact cd.not_ge
  exact ⟨edge, show (0 : ℝ) < 1/2 by norm_num, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩⟩

/-- After flowing, exact collar germ for raw cylinder with new face. -/
lemma flow_productHomeo_face (e : End) (z : t.page.toCollaredPiece.inside.X) :
    ∀ᶠ p : t.page.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      t.flow f (t.productHomeo (t.page.toCollaredPiece.interiorInclusion p.1, e.depth p.2)) =
        W.toCollaredPiece.collar (t.extendedFaceIn f e p.1) p.2 := by
  obtain ⟨c, cp, out⟩ := outwardLip t.page.toCollaredPiece z
  filter_upwards [t.productHomeo_face e z,
    (t.page.body.inner.open_emb.continuous.comp continuous_fst).continuousAt
      ((t.page.body.collar.isCompact_truncation c).isClosed.isOpen_compl.mem_nhds out),
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1/4 by norm_num)),
    continuousAt_snd.eventually (eventually_lt_nhds cp)]
    with p raw far small lt
  rw [raw]
  exact t.flow_face f e (t.page.toCollaredPiece.interiorInclusion p.1) c far p.2 small.le lt.le

end

end OAI.Geometry.Manifold.Collars.Prism

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev Time := Icc (0 : ℝ) 1

def closedTime (u : OpenUnit) : Time := ⟨u.val, u.prop.1.le, u.prop.2.le⟩

def End.time : End → Half → Time
  | .top, d => ⟨1-d.val, sub_nonneg.mpr d.2.2.le, sub_le_self _ d.2.1⟩
  | .bottom, d => ⟨d.val,d.2.1,d.2.2.le⟩

private lemma exists_timeProfile :
    ∃ p : IncreasingDiffeo, (∀ x, x ≤ 1/4 → p x = x + -1) ∧
      (∀ x, 3/4 ≤ x → p x = x) :=
  (IncreasingDiffeo.translate (-1)).splice' IncreasingDiffeo.refl (by norm_num)
    (by change _ + _ < 3/4; norm_num)

def timeProfile : IncreasingDiffeo := exists_timeProfile.choose

lemma timeProfile_zero : timeProfile 0 = -1 :=
  (exists_timeProfile.choose_spec.1 _ (by norm_num)).trans (zero_add _)

lemma timeProfile_one : timeProfile 1 = 1 :=
  exists_timeProfile.choose_spec.2 _ (by norm_num)

def height (s : Time) : ClosedBand :=
  ⟨-timeProfile s, neg_le_neg ((timeProfile.mono s.2.2).trans_eq timeProfile_one),
    neg_le.mp (timeProfile_zero ▸ timeProfile.mono s.2.1)⟩

lemma height_continuous : Continuous height :=
  (timeProfile.continuous.comp continuous_subtype_val).neg.subtype_mk _

lemma height_time (e : End) :
    ∀ᶠ d in 𝓝 (0 : Half), height (e.time d) = e.depth d := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))] with d hd
  apply Subtype.ext
  cases e
  · change -timeProfile (1-d.val) = d.val-1
    have h : timeProfile (1-d.val) = 1-d.val :=
      exists_timeProfile.choose_spec.2 _ (by linarith)
    rw [h]; ring
  change -timeProfile d = -(d.val-1)
  have h : timeProfile d = d.val + -1 :=
    exists_timeProfile.choose_spec.1 _ hd.le
  rw [h]; ring

def heightIso : unitIntervalAtlas.Diffeo bandAtlas :=
  (timeProfile.restr timeProfile_zero timeProfile_one).trans reflection

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

abbrev Cut (W : CompactPiece (n+1)) (M : CompactPiece n) :=
  OrientedCut W.toCollaredPiece.orientedBoundary M.toCollaredPiece.cell.neg M.toCollaredPiece.cell

variable {M : CompactPiece n}

def cutFace (s : Cut W M) : End → M.X → W.bd.X
  | .top => s.j
  | .bottom => s.i

def cutFaceInterior (s : Cut W M) (e : End) : M.toCollaredPiece.inside.X → W.bd.X :=
  cutFace s e ∘ M.toCollaredPiece.interiorInclusion

abbrev CornerMap := Half → Time → Band × Half

structure PrismChart (s : Cut W M) (g : CornerMap) where
  iso : (M.toCollaredPiece.inside.atlas.prod unitIntervalAtlas).Diffeo W.toCollaredPiece.inside.atlas
  f : C(M.X × Time, W.X)
  interior_eq z u : f (M.toCollaredPiece.interiorInclusion z, closedTime u) = W.toCollaredPiece.interiorInclusion (iso (z, u))
  side y v : f (M.toCollaredPiece.collar y 0, v) = W.toCollaredPiece.collar (s.tube (y, 0)) 0
  product :
    ∀ᶠ d in 𝓝 (0 : Half), ∀ v y, f (M.toCollaredPiece.collar y d, v) =
      W.toCollaredPiece.collar (s.tube (y, (g d v).1)) (g d v).2
  face (e : End) (z : M.toCollaredPiece.inside.X) :
    ∀ᶠ p : M.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      f (M.toCollaredPiece.interiorInclusion p.1, e.time p.2) = W.toCollaredPiece.collar (cutFaceInterior s e p.1) p.2

def BoundaryStretch.cornerMap (p : BoundaryStretch) : CornerMap :=
  fun d v =>
    let c := coord d (height v)
    (p.wide.symm (p.pinch c.2 c.1), c.2)

variable (p : BoundaryStretch)

def prismChartIso :
    (t.page.toCollaredPiece.inside.atlas.prod unitIntervalAtlas).Diffeo
      W.toCollaredPiece.inside.atlas :=
  (SmoothStructure.prodCongr (P := t.page.toCollaredPiece.inside.atlas)
      (Q := t.page.toCollaredPiece.inside.atlas)
    (Diffeomorph.refl ..) heightIso).trans (t.interiorDiffeo.trans (t.interiorFlowDiffeo p))

def prismChartMap : C(t.page.X × Time, W.X) :=
  ⟨t.flow p ∘ t.productHomeo ∘ Prod.map id height,
    (t.flow_continuous p).comp (t.productHomeo.continuous.comp (continuous_id.prodMap height_continuous))⟩

def prismChart : PrismChart (t.equator p) p.cornerMap where
  iso := t.prismChartIso p
  f := t.prismChartMap p
  interior_eq z u := ((t.interiorFlowDiffeo_flow p _).trans
    (congrArg (t.flow p) (t.interiorDiffeo_productHomeo z (heightIso u)))).symm
  side y v := by
    change t.flow p (t.productHomeo (t.page.toCollaredPiece.collar y 0, height v)) = _
    rw [t.productHomeo_side, ← t.arc_center, t.flow_arc, p.pinch_side, t.equator_run]
  product := by
    filter_upwards [t.productHomeo_product] with d hd v y
    change t.flow p (t.productHomeo (t.page.toCollaredPiece.collar y d, height v)) = _
    rw [hd, t.flow_arc, t.equator_run]
    dsimp [BoundaryStretch.cornerMap]
    rw [p.wide.apply_symm_apply]
  face e z := by
    filter_upwards [t.flow_productHomeo_face p e z, continuousAt_snd.eventually (height_time e)]
      with q hq kq
    change t.flow p (t.productHomeo (t.page.toCollaredPiece.interiorInclusion q.1,
          height (e.time q.2))) = _
    rw [kq, hq]
    cases e <;> rfl

end

end OAI.Geometry.Manifold.Collars.Prism
