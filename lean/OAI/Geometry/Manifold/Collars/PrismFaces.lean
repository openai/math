import OAI.Geometry.Manifold.Collars.CornerFaces
import OAI.Geometry.Manifold.Collars.PrismRounding

/-!
Product coordinates describe the interior and faces of a rounded prism.
-/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Gluing.Rounding

local instance prismDoubleCompact (n : ℕ) (K : OpenManifold n) [CompactSpace K.X] :
    CompactSpace (Cylinder.boundary K).X := inferInstanceAs (CompactSpace (K.X ⊕ K.X))

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

abbrev productHomeo : t.page.X × ClosedBand ≃ₜ W.X := t.equiv.homeomorph

def interiorDiffeo :
    (t.page.toCollaredPiece.inside.atlas.prod bandAtlas).Diffeo W.toCollaredPiece.inside.atlas :=
  t.equiv.preservesGerm.innerDiffeo

lemma interiorDiffeo_productHomeo (z : t.page.toCollaredPiece.inside.X) (w : Gluing.Band) :
    W.toCollaredPiece.interiorInclusion (t.interiorDiffeo (z, w)) =
      t.productHomeo (t.page.toCollaredPiece.interiorInclusion z, ClosedBand.into w) :=
  t.equiv.preservesGerm.map_innerDiffeo (z, w)

abbrev rounding :=
  t.slit.rounding standard (CollaredCylinder.corner t.page.body)

lemma productHomeo_rounding :
    ∀ᶠ d in 𝓝 (0 : Half), ∀ r, t.productHomeo (t.rounding (r, d)) =
      W.toCollaredPiece.collar r d := by
  filter_upwards [t.equiv.preservesGerm.map_collar_germ] with d hd
  intro r
  exact (hd r).trans (congrArg (W.toCollaredPiece.collar · d) (t.boundary_eq r))

abbrev faceIn (e : End) : t.page.toCollaredPiece.inside.X → W.bd.X :=
  t.face e ∘ t.page.toCollaredPiece.interiorInclusion

lemma roundsFace (e : End) (x : t.page.X) (d : Half) :
    t.rounding (t.slit.swap.tile standard.flip (e.leg x, d)) = (x, e.depth d) := by
  refine (t.slit.rounding_blue standard (CollaredCylinder.corner t.page.body) _).trans ?_
  cases e <;> rfl

/-- Collar germ at open faces. -/
lemma productHomeo_face (e : End) (z : t.page.toCollaredPiece.inside.X) :
    ∀ᶠ p : t.page.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      t.productHomeo (t.page.toCollaredPiece.interiorInclusion p.1, e.depth p.2) =
        W.toCollaredPiece.collar (t.faceIn e p.1) p.2 := by
  let leg := e.leg ∘ t.page.toCollaredPiece.interiorInclusion
  have ct : Continuous leg := by
    apply Continuous.comp _ t.page.body.inner.open_emb.continuous
    cases e
    · exact continuous_inl
    exact continuous_inr
  have germ := TripleGluing.Prism.tileGerm (P := t.slit.swap) (.inr rfl) (leg z) (by
    cases e
    · exact (t.page.body.sum t.page.body).inner_not_boundary (.inl z)
    · exact (t.page.body.sum t.page.body).inner_not_boundary (.inr z))
  filter_upwards [((ct.prodMap continuous_id).continuousAt (x := (z, (0 : Half)))).eventually germ,
    continuous_snd.continuousAt.eventually t.productHomeo_rounding] with p hp hp'
  exact (congrArg t.productHomeo ((t.roundsFace e _ _).symm.trans
    (congrArg t.rounding hp))).trans (hp' _)

lemma productHomeo_side (y : t.page.bd.X) (h : ClosedBand) :
    t.productHomeo (t.page.toCollaredPiece.collar y 0, h) = W.toCollaredPiece.collar
      (t.side (y, h)) 0 :=
  (congrArg t.productHomeo (t.slit.rounding_left_zero standard (CollaredCylinder.corner t.page.body)
        (y, h)).symm).trans
    (t.productHomeo_rounding.self_of_nhds _)

private lemma exists_coord (u : Half) (h : ClosedBand) :
    ∃ c : Wide × Half, ∀ {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W) (y : t.page.bd.X),
      t.slit.tile standard ((y, h), u) = (t.arc (y, c.1), c.2) := by
  rcases End.depth_span h with rfl|⟨e,d,rfl⟩
  · refine ⟨(center End.zeroShut, u), ?_⟩
    intro n W t y
    exact (t.slit.tile_off standard (y, End.zeroShut) u (t.pipe_zero_far y)).trans
      (Prod.ext (t.arc_center _ _).symm rfl)
  refine ⟨(e.along (standard.map (d, u)).1, (standard.map (d, u)).2), ?_⟩
  intro n W t y
  rw [← t.pipe_at _ _ _]
  exact (t.slit.tile_collar standard (e.leg y) d u).trans
    (Prod.ext (t.arc_along _ _ _).symm rfl)

def coord (u : Half) (h : ClosedBand) : Wide × Half := (exists_coord u h).choose

lemma tile_coord (u : Half) (h : ClosedBand) (y : t.page.bd.X) :
    t.slit.tile standard ((y, h), u) = (t.arc (y, (coord u h).1), (coord u h).2) :=
  (exists_coord u h).choose_spec t y

lemma productHomeo_product :
    ∀ᶠ u in 𝓝 (0 : Half), ∀ h y,
      t.productHomeo (t.page.toCollaredPiece.collar y u, h) =
        W.toCollaredPiece.collar (t.arc (y, (coord u h).1)) (coord u h).2 := by
  let d := Prod.snd ∘ t.slit.tile standard ∘ Prod.swap
  let P (u : Half) (p : Cylinder.Space t.page.bd) :=
    ∀ r, t.productHomeo (t.rounding (r, d (u, p))) = W.toCollaredPiece.collar r (d (u, p))
  have ev : ∀ᶠ u in 𝓝 (0 : Half), ∀ p ∈ univ, P u p := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    have ct : Continuous d :=
      continuous_snd.comp ((t.slit.isOpenEmbedding_tile standard).continuous.comp continuous_swap)
    have lim : Tendsto d (𝓝 (0, p)) (𝓝 0) := by
      have h := ct.continuousAt (x := (0, p))
      unfold ContinuousAt at h
      rwa [show d (0, p) = 0 from (Prod.mk.inj (t.slit.tile_zero standard p)).2] at h
    exact lim.eventually t.productHomeo_rounding
  filter_upwards [ev] with u hu
  intro h y
  have g := t.slit.rounding_red standard (CollaredCylinder.corner t.page.body) ((y, h), u)
  refine (congrArg t.productHomeo g.symm).trans ((hu (y, h) trivial _).trans ?_)
  exact congrArg W.body.collar.map (t.tile_coord u h y)

end

end OAI.Geometry.Manifold.Collars.Prism

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

lemma positive_top_innerCollar :
    Orientation.PreservesOrientation Orientation.openIntervalOrientation Orientation.bandOrientation
      End.top.collarCoord :=
  Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Orientation.positive_pos_val.comp
    (Orientation.positive_real (f := fun x => x - 1) (by fun_prop) (by simp)))

lemma positive_bottom_innerCollar :
    Orientation.PreservesOrientation Orientation.openIntervalOrientation
      Orientation.bandOrientation.neg End.bottom.collarCoord :=
  Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Orientation.positive_pos_val.comp
    (Orientation.negative_real (f := fun x => -(x - 1)) (by fun_prop) (by simp)))

lemma halfWidth {P : Half → Prop} (h : ∀ᶠ u in 𝓝 0, P u) :
    ∃ d : OpenUnit, ∀ u : Half, u ≤ toHalf d → P u := by
  obtain ⟨ε, hε, m⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨d, hd, b⟩ := exists_between (lt_min hε (by norm_num : (0 : ℝ) < 1))
  refine ⟨⟨d, hd, (lt_min_iff.mp b).2⟩, fun u hu => m ?_⟩
  change dist u.val 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg u.2.1]
  exact lt_of_le_of_lt hu (lt_min_iff.mp b).1

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

lemma germ_interiorDiffeo (e : End) (z : t.page.toCollaredPiece.inside.X) :
    ∃ d : OpenUnit,
      t.interiorDiffeo ∘ Prod.map id e.collarCoord =ᶠ[𝓝 (z, d)] W.body.innerCollar ∘
        Prod.map (t.faceIn e) id := by
  have ct : ContinuousAt (fun u : Half => (z, u)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨d, hd⟩ := halfWidth (ct.eventually (t.productHomeo_face e z).eventually_nhds)
  refine ⟨d, ?_⟩
  filter_upwards [(continuous_id'.prodMap isOpenEmbedding_toHalf.continuous).continuousAt.eventually
    (hd (toHalf d) le_rfl)] with ⟨x, u⟩ h
  apply W.body.inner.open_emb.injective
  rw [comp_apply, Prod.map_apply]
  refine (t.interiorDiffeo_productHomeo x _).trans ?_
  rw [← e.depth_join]
  exact h.trans (W.body.map_innerCollar (t.faceIn e x, u)).symm

private lemma positive_innerCollar_tail (W : CompactPiece (n+1)) :
    Orientation.PreservesOrientation (Orientation.rightFirst W.outward
        Orientation.openIntervalOrientation) W.cell.orientation.neg W.body.innerCollar := by
  have h := Orientation.positive_innerCollar W.cell.toRegionOver W.cell.orientation
  rw [Orientation.withOpenInterval_eq] at h
  exact h.negR

lemma positive_interiorDiffeo :
    Orientation.PreservesOrientation (Orientation.rightFirst t.page.cell.orientation
        Orientation.bandOrientation) W.cell.orientation.neg t.interiorDiffeo := by
  apply Orientation.positive_of
  rintro ⟨z, w⟩
  have h : Orientation.PreservesOrientation t.page.cell.orientation W.outward (t.faceIn .top) :=
    t.topOrientation
  obtain ⟨d, g⟩ := t.germ_interiorDiffeo .top z
  have via :=
    (((h.prod (Orientation.PreservesOrientation.identity Orientation.openIntervalOrientation)).comp
          (positive_innerCollar_tail W)).pointwise _).germ g.symm
  have atTop :=
    (((Orientation.PreservesOrientation.identity t.page.cell.orientation).prod
          positive_top_innerCollar).pointwise _).of_comp_right via
  let : PreconnectedSpace Band := Subtype.preconnectedSpace isPreconnected_Ioo
  exact atTop.extend (s := range (Prod.mk z)) (isPreconnected_range
      (continuous_const.prodMk continuous_id'))
    (fun p _ => t.interiorDiffeo.isLocalDiffeomorph p)
    ⟨End.top.collarCoord d, rfl⟩ ⟨w, rfl⟩

lemma positive_bottom :
    Orientation.PreservesOrientation t.page.cell.orientation.neg W.outward (t.faceIn .bottom) := by
  apply Orientation.positive_of
  intro z
  obtain ⟨d, g⟩ := t.germ_interiorDiffeo .bottom z
  have loc : t.page.toCollaredPiece.inside.atlas.LocalDiffeoAt W.bd.atlas (t.faceIn .bottom) z :=
    t.face_local .bottom z
  have into :
      Orientation.PreservesOrientation (Orientation.rightFirst t.page.cell.orientation.neg
          Orientation.openIntervalOrientation)
      (Orientation.rightFirst t.page.cell.orientation Orientation.bandOrientation)
      (Prod.map id End.bottom.collarCoord) := by
    have hp :=
      (Orientation.PreservesOrientation.identity t.page.cell.orientation.neg).prod
        positive_bottom_innerCollar
    rw [Orientation.rightFirst_neg_right, Orientation.rightFirst_neg_left
        (v := Orientation.bandOrientation), AtlasOrientation.neg_neg] at hp
    exact hp
  have via := ((into.comp t.positive_interiorDiffeo).pointwise (z, d)).germ g
  have xy := ((positive_innerCollar_tail W).pointwise _).of_comp_left_regular
    (A := t.page.body.inner.domain.prod openUnitInterval) (B := W.bd.prod openUnitInterval) (x := (z, d))
    (SmoothStructure.LocalDiffeoAt.prod loc (unitIntervalAtlas.id_local d)) via
  exact xy.of_prod_left ((Orientation.PreservesOrientation.identity
        Orientation.openIntervalOrientation).pointwise d) loc

def faceOrientation : End → Orientation.Field t.page.body.inner.domain
  | .top => t.page.cell.orientation
  | .bottom => t.page.cell.orientation.neg

lemma positive_face (e) :
    Orientation.PreservesOrientation (t.faceOrientation e) W.outward (t.faceIn e) := by
  cases e
  · exact t.topOrientation
  exact t.positive_bottom

end

end OAI.Geometry.Manifold.Collars.Prism

/-! ## Equators by arclength -/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

variable (f : BoundaryStretch)

def seamBand : t.page.bd.X × Band → W.bd.X :=
  t.arc ∘ Prod.map id f.wide

lemma seamBand_local :
    (t.page.bd.atlas.prod bandAtlas).LocalDiffeo W.bd.atlas (t.seamBand f) :=
  SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.prod t.page.bd.atlas.id_local f.wide.isLocalDiffeomorph)
      t.arc_local

lemma seamBand_injective : Injective (t.seamBand f) :=
  t.arc_injective.comp (injective_id.prodMap f.wide.injective)

lemma range_seamBand : range (t.seamBand f) = range t.arc := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨Prod.map id f.wide p, rfl⟩
  rintro ⟨⟨y, a⟩, rfl⟩; obtain ⟨w, rfl⟩ := f.wide.surjective a; exact ⟨(y, w), rfl⟩

/-- Either of the new faces ("leaves") of the equator split. -/
def extendedFace (e : End) : t.page.X → W.bd.X :=
  extend t.page.body.collar.map (t.seamBand f ∘ Prod.map id e.rad) (t.face e)

lemma extendedFace_on (e : End) (y : t.page.bd.X) (u : Half) :
    t.extendedFace f e (t.page.body.collar.map (y, u)) = t.seamBand f (y, e.rad u) :=
  t.page.body.collar.emb.injective.extend_apply _ _ (y, u)

lemma extendedFace_arc (e : End) (y : t.page.bd.X) (u : Half) :
    t.extendedFace f e (t.page.body.collar.map (y, u)) = t.arc (y, f.wide (e.rad u)) :=
  t.extendedFace_on f e y u

lemma extendedFace_foot (e : End) (y : t.page.bd.X) :
    t.extendedFace f e (t.page.body.collar.boundary y) = t.seamBand f (y, 0) := by
  rw [← e.rad_zero]; exact t.extendedFace_on f e y 0

lemma extendedFace_off (e : End) {x : t.page.X} (h : x ∉ range t.page.body.collar.map) :
    t.extendedFace f e x = t.face e x :=
  extend_apply' _ _ _ h

lemma extendedFace_fixed (e : End) (y : t.page.bd.X) (u : Half)
    (h : f.wide (e.rad u) = e.along (Band.pos u)) :
    t.extendedFace f e (t.page.body.collar.map (y, u)) =
      t.face e (t.page.body.collar.map (y, u)) := by
  rw [t.extendedFace_arc, h, t.arc_outer]

lemma extendedFace_mem_arc (e : End) (x : t.page.X) :
    t.extendedFace f e x ∈ range t.arc ↔ x ∈ range t.page.body.collar.map := by
  by_cases h : x ∈ range t.page.body.collar.map
  · refine iff_of_true ?_ h
    obtain ⟨⟨y, u⟩, rfl⟩ := h
    exact ⟨_, (t.extendedFace_arc ..).symm⟩
  rw [t.extendedFace_off f _ h, t.face_mem_arc]

lemma extendedFace_fixes (e : End)
    (h : ∀ u, f.wide (e.rad u) = e.along (Band.pos u)) :
    t.extendedFace f e = t.face e := by
  funext x
  by_cases hx : x ∈ range t.page.body.collar.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := hx
    exact t.extendedFace_fixed f e y u (h u)
  exact t.extendedFace_off f e hx

lemma extendedFace_remote (e : End) (d : Half)
    (hd : ∀ u, d < u → f.wide (e.rad u) = e.along (Band.pos u))
    (x : t.page.X) (hx : x ∉ t.page.body.collar.truncation d) :
    t.extendedFace f e =ᶠ[𝓝 x] t.face e := by
  filter_upwards [(t.page.body.collar.isCompact_truncation d).isClosed.isOpen_compl.mem_nhds hx]
    with z hz
  by_cases h : z ∈ range t.page.body.collar.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := h
    exact t.extendedFace_fixed f e y u (hd _ (lt_of_not_ge
      (fun h => hz ((t.page.body.collar.mem_truncation_iff ..).mpr h))))
  exact t.extendedFace_off f e h

def edge : Half := ⟨1/2, by norm_num⟩

lemma extendedFace_far (e : End)
    {x : t.page.X} (hx : x ∉ t.page.body.collar.truncation edge) :
    t.extendedFace f e =ᶠ[𝓝 x] t.face e :=
  t.extendedFace_remote f e edge (fun u hu => f.wide_outer e u hu.le) x hx

lemma extendedFace_continuous (e : End) : Continuous (t.extendedFace f e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ t.page.body.collar.truncation edge
  · obtain ⟨p, -, rfl⟩ := h
    apply t.page.body.collar.emb.continuousAt_iff.mp
    rw [show t.extendedFace f e ∘ t.page.body.collar.map =
        t.seamBand f ∘ Prod.map id e.rad from funext fun q => t.extendedFace_on f e q.1 q.2]
    exact ((t.seamBand_local f).contMDiff.continuous.comp
      (continuous_id.prodMap e.rad_continuous)).continuousAt
  exact (t.face_embedding e).continuous.continuousAt.congr (t.extendedFace_far f e h).symm

private lemma extendedFace_intersect {e e' : End} {x x' : t.page.X}
    (h : t.extendedFace f e x = t.extendedFace f e' x') :
    (e = e' ∧ x = x') ∨
      ∃ y u v, x = t.page.body.collar.map (y, u) ∧
        x' = t.page.body.collar.map (y, v) ∧ e.rad u = e'.rad v := by
  have k : x ∈ range t.page.body.collar.map ↔ x' ∈ range t.page.body.collar.map := by
    rw [← t.extendedFace_mem_arc f e, h, t.extendedFace_mem_arc]
  by_cases l : x ∈ range t.page.body.collar.map
  · obtain ⟨⟨z, v⟩, rfl⟩ := k.mp l
    obtain ⟨⟨y, u⟩, rfl⟩ := l
    rw [t.extendedFace_on, t.extendedFace_on] at h
    obtain ⟨rfl, g⟩ := Prod.mk.inj (t.seamBand_injective f h)
    exact Or.inr ⟨_, _, _, rfl, rfl, g⟩
  rw [t.extendedFace_off f _ l, t.extendedFace_off f _ (mt k.mpr l)] at h
  exact Or.inl (t.face_injective h)

lemma extendedFace_injective (e : End) : Injective (t.extendedFace f e) := by
  intro x x' h
  rcases t.extendedFace_intersect f h with h|⟨y,u,v,rfl,rfl,g⟩
  · exact h.2
  rw [e.rad_injective g]

lemma extendedFace_onto (z : W.bd.X) : ∃ e : End, z ∈ range (t.extendedFace f e) := by
  by_cases h : z ∈ range t.arc
  · rw [← t.range_seamBand f] at h
    obtain ⟨⟨y, w⟩, rfl⟩ := h
    obtain ⟨e, u, rfl⟩ := End.rad_span w
    exact ⟨e, _, t.extendedFace_on ..⟩
  obtain ⟨e, x, rfl⟩ := (t.arc_span z).resolve_left h
  exact ⟨e, x, t.extendedFace_off f _ (mt (t.face_mem_arc e x).mpr h)⟩

def seamBandSlit : CollarGluing t.page.body.collar t.page.body.collar W.bd.X where
  i := t.extendedFace f .bottom
  j := t.extendedFace f .top
  pushout := {
    closed_left := (t.extendedFace_continuous ..).isClosedEmbedding (t.extendedFace_injective ..)
    closed_right := (t.extendedFace_continuous ..).isClosedEmbedding (t.extendedFace_injective ..)
    eq_iff := by
      intro x x'
      constructor
      · intro h
        rcases t.extendedFace_intersect f h with h | ⟨y,u,v,rfl,rfl,g⟩
        · cases h.1
        obtain ⟨rfl, rfl⟩ := End.rad_overlap g
        exact ⟨y, rfl, rfl⟩
      rintro ⟨y, rfl, rfl⟩
      exact (t.extendedFace_foot f .bottom y).trans (t.extendedFace_foot f .top y).symm
    onto := by
      intro z
      obtain ⟨e, g⟩ := t.extendedFace_onto f z
      cases e
      · exact Or.inr g
      exact Or.inl g
  }

lemma seamBand_run : (t.seamBandSlit f).tube = t.seamBand f := by
  funext ⟨y, w⟩
  rcases Band.pos_or_neg w with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ((t.seamBandSlit f).tube_pos y u).trans (t.extendedFace_on f .top _ _)
  exact ((t.seamBandSlit f).tube_neg y u).trans (t.extendedFace_on f .bottom _ _)

abbrev extendedFaceIn (e : End) : t.page.toCollaredPiece.inside.X → W.bd.X :=
  t.extendedFace f e ∘ t.page.toCollaredPiece.interiorInclusion

lemma extendedFaceIn_far (e : End) {z : t.page.toCollaredPiece.inside.X}
    (hz : t.page.toCollaredPiece.interiorInclusion z ∉ t.page.body.collar.truncation edge) :
    Orientation.PreservesOrientationAt (t.faceOrientation e) W.outward (t.extendedFaceIn f e) z :=
  ((t.positive_face e).pointwise z).germ ((t.extendedFace_far f e hz).symm.comp_tendsto
    t.page.body.inner.open_emb.continuous.continuousAt)

lemma extendedFaceIn_innerCollar (e : End) (p) :
    Orientation.PreservesOrientationAt (t.faceOrientation e) W.outward (t.extendedFaceIn f e)
      (t.page.body.innerCollar p) := by
  have h : (t.page.bd.atlas.prod unitIntervalAtlas).LocalDiffeo W.bd.atlas
      (t.extendedFaceIn f e ∘ t.page.body.innerCollar) := by
    rw [show t.extendedFaceIn f e ∘ t.page.body.innerCollar =
        t.seamBand f ∘ Prod.map id (e.rad ∘ toHalf) from
      funext fun q => (congrArg (t.extendedFace f e) (t.page.body.map_innerCollar q)).trans
        (t.extendedFace_on f e q.1 (toHalf q.2))]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        t.page.bd.atlas.id_local e.rad_local)
      (t.seamBand_local f)
  let g := t.page.body.innerCollar ∘ Prod.mk p.1
  have gc : Continuous g := t.page.body.innerCollar_local.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)
  let d : OpenUnit := ⟨3/4, by norm_num⟩
  have gd : t.page.body.inner.f (g d) ∉ t.page.body.collar.truncation edge := by
    rw [show t.page.body.inner.f (g d) = _ from t.page.body.map_innerCollar (p.1, d)]
    exact mt (t.page.body.collar.mem_truncation_iff edge p.1 (toHalf d)).mp
      (show ¬ (3/4 : ℝ) ≤ 1/2 by norm_num)
  let : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (t.extendedFaceIn_far f e gd).extend (isPreconnected_range gc)
    (by rintro _ ⟨u, rfl⟩; exact SmoothStructure.LocalDiffeoAt.cancel_right (t.page.body.innerCollar_local (p.1, u)) (h _))
    ⟨d, rfl⟩ ⟨p.2, rfl⟩

lemma positive_extendedFace (e : End) :
    Orientation.PreservesOrientation (t.faceOrientation e) W.outward (t.extendedFaceIn f e) := by
  apply Orientation.positive_of
  intro z
  by_cases h : t.page.body.inner.f z ∈ t.page.body.collar.truncation edge
  · obtain ⟨⟨y, u⟩, -, hu⟩ := h
    have un : u ≠ 0 := by
      rintro rfl
      exact t.page.body.inner_not_boundary z ⟨y, hu⟩
    obtain ⟨d, rfl⟩ := Band.exists_toHalf un
    rw [← t.page.body.inner.open_emb.injective
      ((t.page.body.map_innerCollar (y, d)).trans hu)]
    exact t.extendedFaceIn_innerCollar f e _
  exact t.extendedFaceIn_far f e h

/-- Equator split by arclength. -/
def equator :
    OrientedCut W.toCollaredPiece.orientedBoundary t.page.toCollaredPiece.cell.neg
      t.page.toCollaredPiece.cell where
  toCollarGluing := t.seamBandSlit f
  smoothCut := ⟨(t.positive_extendedFace f .bottom).regular, (t.positive_extendedFace f .top).regular,
    by rw [t.seamBand_run]; exact t.seamBand_local f⟩
  left := ⟨t.extendedFaceIn f .bottom, t.positive_extendedFace f .bottom,
    (t.extendedFace_injective f .bottom).comp t.page.body.inner.open_emb.injective⟩
  right := ⟨t.extendedFaceIn f .top, t.positive_extendedFace f .top,
    (t.extendedFace_injective f .top).comp t.page.body.inner.open_emb.injective⟩
  viaLeft := rfl
  viaRight := rfl

lemma equator_run (y : t.page.bd.X) (w : Band) :
    (t.equator f).tube (y, w) = t.arc (y, f.wide w) :=
  congrFun (t.seamBand_run f) (y, w)

lemma arc_extendedFace_iff (y : t.page.bd.X) (a : Wide) (e : End) (x : t.page.X) :
    t.arc (y, a) = t.extendedFace f e x ↔
      ∃ u, x = t.page.body.collar.map (y, u) ∧ a = f.wide (e.rad u) := by
  constructor
  · intro h
    obtain ⟨⟨z, u⟩, rfl⟩ := (t.extendedFace_mem_arc ..).mp ⟨_, h⟩
    rw [t.extendedFace_arc] at h
    obtain ⟨rfl, g⟩ := Prod.mk.inj (t.arc_injective h)
    exact ⟨u, rfl, g⟩
  rintro ⟨u, rfl, rfl⟩
  exact (t.extendedFace_arc ..).symm

lemma arc_mem_top (y : t.page.bd.X) (a : Wide) :
    t.arc (y, a) ∈ range (t.extendedFace f .top) ↔ f.profile 0 ≤ a.val := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨u, -, rfl⟩ := (t.arc_extendedFace_iff ..).mp h.symm
    exact f.profile.mono u.2.1
  obtain ⟨w, rfl⟩ := f.wide.surjective a
  intro h
  exact ⟨_, t.extendedFace_arc f .top y ⟨w.val, f.profile.strict.le_iff_le.mp h, w.2.2⟩⟩

lemma arc_mem_bottom (y : t.page.bd.X) (a : Wide) :
    t.arc (y, a) ∈ range (t.extendedFace f .bottom) ↔ a.val ≤ f.profile 0 := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨u, -, rfl⟩ := (t.arc_extendedFace_iff ..).mp h.symm
    exact f.profile.mono (neg_nonpos.mpr u.2.1)
  obtain ⟨w, rfl⟩ := f.wide.surjective a
  intro h
  let u : Half := ⟨-w.val, neg_nonneg.mpr (f.profile.strict.le_iff_le.mp h),
                    by linarith [w.2.1]⟩
  rw [← show End.bottom.rad u = w from Subtype.ext (neg_neg _)]
  exact ⟨_, t.extendedFace_arc f .bottom y u⟩

lemma top_subset (h : f.profile 0 ≤ 1) : range t.top ⊆ range (t.equator f).j := by
  rintro _ ⟨x, rfl⟩
  change t.face .top x ∈ range (t.extendedFace f .top)
  by_cases hx : x ∈ range t.page.body.collar.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := hx
    rw [← t.arc_outer, t.arc_mem_top]
    exact le_trans h (le_add_of_nonneg_right u.2.1)
  exact ⟨x, t.extendedFace_off f _ hx⟩

lemma bottom_subset (h : -1 ≤ f.profile 0) :
    range t.bottom ⊆ range (t.equator f).i := by
  rintro _ ⟨x, rfl⟩
  change t.face .bottom x ∈ range (t.extendedFace f .bottom)
  by_cases hx : x ∈ range t.page.body.collar.map
  · obtain ⟨⟨y, u⟩, rfl⟩ := hx
    rw [← t.arc_outer, t.arc_mem_bottom]
    exact le_trans (neg_le_neg (le_add_of_nonneg_right u.2.1)) h
  exact ⟨x, t.extendedFace_off f _ hx⟩

variable (w : Width)

lemma equator_j_B : (t.equator w.B).j = t.top :=
  t.extendedFace_fixes w.B .top fun u => Subtype.ext
    ((w.B_right u.val (by linarith [u.2.1, w.pos])).trans (add_comm _ _))

lemma equator_i_C : (t.equator w.C).i = t.bottom :=
  t.extendedFace_fixes w.C .bottom fun u => Subtype.ext
    ((w.C_left (-u.val) (by linarith [u.2.1, w.pos])).trans
      (by change _ = -(1 + u.val); ring))

lemma east_mid (y : t.page.bd.X) :
    (t.equator w.east).tube (y, 0) = t.side (y, End.zeroShut) := by
  rw [t.equator_run, ← t.arc_center,
    show w.east.wide 0 = center End.zeroShut from
      Subtype.ext (w.east_zero.trans neg_zero.symm)]

end

end OAI.Geometry.Manifold.Collars.Prism

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)

local instance Manifold.Collars.RoundedPrism.trayDoubleCompact (n : ℕ) (K : OpenManifold n) [CompactSpace K.X] :
    CompactSpace (Cylinder.boundary K).X := inferInstanceAs (CompactSpace (K.X ⊕ K.X))

variable {n : ℕ}

structure Manifold.Collars.PrismStructure (T : Region (n+1))
    (A : Manifold.Collars.CompactPiece n) where
  slit : CollarGluing (Cylinder.manifold A.bd).collar
    (A.body.sum A.body).collar T.boundary.X
  smoothCut : slit.Smooth T.boundary.atlas
  productEquiv : CollaredEquiv {
                    X := A.X × ClosedBand
                    manifold := slit.roundCorner Rounding.standard
                      (CollaredCylinder.corner A.body) T.boundary.atlas smoothCut }
    T.overBoundary
  boundary_eq : ∀ x, productEquiv.boundaryMap x = x

abbrev Manifold.Collars.RoundedPrism.halves (A : Manifold.Collars.CompactPiece n) :=
  CollarGluing.canonical (Cylinder.manifold A.bd) (A.body.sum A.body)

def Manifold.Collars.RoundedPrism.prism (A : Manifold.Collars.CompactPiece n) : Region (n+1) :=
  ⟨_, { X := A.X × ClosedBand
        manifold := (Manifold.Collars.RoundedPrism.halves A).standardRounding (CollaredCylinder.corner A.body) }⟩

instance (A : Manifold.Collars.CompactPiece n) :
    CompactSpace (Manifold.Collars.RoundedPrism.prism A).X :=
  inferInstanceAs (CompactSpace (A.X × ClosedBand))

instance (A : Manifold.Collars.CompactPiece n) :
    CompactSpace (Manifold.Collars.RoundedPrism.prism A).boundary.X :=
  Manifold.Collars.CompactPiece.boundaryCompact (Manifold.Collars.RoundedPrism.prism A).overBoundary
    inferInstance

def Manifold.Collars.RoundedPrism.prismStructure (A : Manifold.Collars.CompactPiece n) :
    Manifold.Collars.PrismStructure (Manifold.Collars.RoundedPrism.prism A) A where
  slit := Manifold.Collars.RoundedPrism.halves A
  smoothCut := (Manifold.Collars.RoundedPrism.halves A).smooth_gluedAtlas
  productEquiv := .refl _
  boundary_eq _ := rfl

namespace Manifold.Collars.PrismStructure
variable {A : CompactPiece n}

section
variable {T : Region (n+1)} (s : PrismStructure T A)

abbrev top : A.X → T.boundary.X := s.slit.j ∘ Sum.inl

abbrev bottom : A.X → T.boundary.X := s.slit.j ∘ Sum.inr

abbrev side : A.bd.X × ClosedBand → T.boundary.X := s.slit.i

abbrev interiorDiffeo :
    (A.body.inner.domain.prod openBand).atlas.Diffeo T.manifold.inner.domain.atlas :=
  s.productEquiv.preservesGerm.innerDiffeo

lemma topLoc :
    A.body.inner.domain.atlas.LocalDiffeo T.boundary.atlas (s.top ∘ A.body.inner.f) :=
  SmoothStructure.LocalDiffeo.comp (A.body.inner.domain.atlas.localDiffeo_inl _) s.smoothCut.blue

end

variable (T : CompactPiece (n+1)) (s : PrismStructure T.region A)

def inducedOrientation : Orientation.Field A.body.inner.domain :=
  Orientation.pullOrientation s.topLoc T.outward

lemma topPos :
    Orientation.PreservesOrientation (s.inducedOrientation T) T.outward (s.top ∘ A.body.inner.f) :=
  Orientation.positive_pullOrientation s.topLoc T.outward

def prism : Prism T where
  page := { A with cell := { A.cell with orientation := s.inducedOrientation T } }
  slit := s.slit
  smoothCut := s.smoothCut
  equiv := s.productEquiv
  boundary_eq := s.boundary_eq
  topOrientation := s.topPos T

lemma bottomNeg :
    Orientation.PreservesOrientation (s.inducedOrientation T).neg T.outward (s.bottom ∘
        A.body.inner.f) :=
  (s.prism T).positive_bottom

lemma interiorDiffeoNeg :
    Orientation.PreservesOrientation (Orientation.rightFirst (s.inducedOrientation T)
        Orientation.bandOrientation) T.cell.orientation.neg s.interiorDiffeo :=
  (s.prism T).positive_interiorDiffeo

def OrientsTop : Prop :=
  Orientation.PreservesOrientation A.cell.orientation T.outward (s.top ∘ A.body.inner.f)

lemma ofOrientation (h : A.cell.orientation = s.inducedOrientation T) : s.OrientsTop T := by
  unfold OrientsTop; rw [h]; exact s.topPos T

lemma ofBottom (h : Orientation.PreservesOrientation A.cell.orientation.neg T.outward
      (s.bottom ∘ A.body.inner.f)) :
    s.OrientsTop T := by
  apply s.ofOrientation
  have e := congrArg AtlasOrientation.neg (h.uniq (s.bottomNeg T))
  simpa only [AtlasOrientation.neg_neg] using e

lemma ofInteriorDiffeoAt (h : ∀ z, ∃ d, Orientation.PreservesOrientationAt
      (Orientation.rightFirst A.cell.orientation Orientation.bandOrientation)
    T.cell.orientation.neg s.interiorDiffeo (z,d)) : s.OrientsTop T := by
  apply s.ofOrientation
  apply AtlasOrientation.ext
  funext z
  obtain ⟨d, hz⟩ := h z
  exact Orientation.RightFirst.right_injective A.body.inner.domain.atlas.dim openBand.atlas.dim
    (Orientation.bandOrientation.field d)
    (hz.uniq ((s.interiorDiffeoNeg T).pointwise _))

end Manifold.Collars.PrismStructure

abbrev Manifold.Collars.RoundedPrism.orientedPrism (A : Manifold.Collars.CompactPiece n) :=
  Manifold.Collars.CompactPiece.fromRegion (Manifold.Collars.RoundedPrism.prism A)
    (Manifold.Orientation.rightFirst A.cell.orientation Manifold.Orientation.bandOrientation).neg
    inferInstance

lemma Manifold.Collars.RoundedPrism.prism_core (A : Manifold.Collars.CompactPiece n) :
    ⇑(Manifold.Collars.RoundedPrism.prismStructure A).interiorDiffeo = id :=
  funext fun x => (Manifold.Collars.RoundedPrism.prism A).manifold.inner.open_emb.injective
    ((Manifold.Collars.RoundedPrism.prismStructure A).productEquiv.preservesGerm.map_innerDiffeo x)

lemma Manifold.Collars.RoundedPrism.prismPos (A : Manifold.Collars.CompactPiece n) :
    (Manifold.Collars.RoundedPrism.prismStructure A).OrientsTop
      (Manifold.Collars.RoundedPrism.orientedPrism A) := by
  apply Manifold.Collars.PrismStructure.ofInteriorDiffeoAt
  intro z
  refine ⟨0, ?_⟩
  erw [Manifold.Collars.RoundedPrism.prism_core]
  change Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
      A.cell.orientation Manifold.Orientation.bandOrientation)
    (Manifold.Orientation.rightFirst A.cell.orientation
      Manifold.Orientation.bandOrientation).neg.neg id (z, (0 : Band))
  rw [AtlasOrientation.neg_neg]
  exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _

def Manifold.Collars.RoundedPrism.prismPresentation (A : Manifold.Collars.CompactPiece n) :
    Manifold.Collars.Prism (Manifold.Collars.RoundedPrism.orientedPrism A) where
  page := A
  slit := Manifold.Collars.RoundedPrism.halves A
  smoothCut := (Manifold.Collars.RoundedPrism.halves A).smooth_gluedAtlas
  equiv := .refl _
  boundary_eq _ := rfl
  topOrientation := Manifold.Collars.RoundedPrism.prismPos A

lemma Manifold.Collars.RoundedPrism.prism_top (A : Manifold.Collars.CompactPiece n) (x : A.X) :
    (Manifold.Collars.RoundedPrism.prism A).manifold.collar.boundary
      ((Manifold.Collars.RoundedPrism.prismStructure A).top x) = (x, ClosedBand.left 0) :=
  (Manifold.Collars.RoundedPrism.halves A).rounding_right_zero Rounding.standard
    (CollaredCylinder.corner A.body) (inl x)

lemma Manifold.Collars.RoundedPrism.prism_bottom (A : Manifold.Collars.CompactPiece n) (x : A.X) :
    (Manifold.Collars.RoundedPrism.prism A).manifold.collar.boundary
      ((Manifold.Collars.RoundedPrism.prismStructure A).bottom x) = (x, ClosedBand.right 0) :=
  (Manifold.Collars.RoundedPrism.halves A).rounding_right_zero Rounding.standard
    (CollaredCylinder.corner A.body) (inr x)

lemma Manifold.Collars.RoundedPrism.prism_side (A : Manifold.Collars.CompactPiece n) (x : A.bd.X)
    (h : ClosedBand) :
    (Manifold.Collars.RoundedPrism.prism A).manifold.collar.boundary
      ((Manifold.Collars.RoundedPrism.prismStructure A).side (x, h)) = (A.body.collar.boundary x,
        h) :=
  (Manifold.Collars.RoundedPrism.halves A).rounding_left_zero Rounding.standard
    (CollaredCylinder.corner A.body) (x, h)

end

end OAI.Geometry

namespace OAI.Geometry.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting TangentOrientation
open Set Function Filter _root_.Topology

variable {n : ℕ}
attribute [local instance] Collars.Prism.prismDoubleCompact

structure Collars.OrientedPrism (T : Collars.CompactPiece (n+1)) (A : Collars.CompactPiece n) where
  slit : CollarGluing (Cylinder.manifold A.bd).collar
    (A.body.sum A.body).collar T.bd.X
  smoothCut : slit.Smooth T.bd.atlas
  productEquiv : CollaredEquiv {
                    X := A.X × ClosedBand
                    manifold := slit.roundCorner Rounding.standard
                      (CollaredCylinder.corner A.body) T.bd.atlas smoothCut }
    T.cell.toRegionOver
  boundary_eq : ∀ x, productEquiv.boundaryMap x = x
  topOrientation : Orientation.PreservesOrientation A.cell.orientation T.outward
    (slit.j ∘ Sum.inl ∘ A.body.inner.f)

def Collars.OrientedPrism.prism {T : Collars.CompactPiece (n+1)} {A}
    (m : Collars.OrientedPrism T A) :
    Collars.Prism T where
  page := A
  slit := m.slit
  smoothCut := m.smoothCut
  equiv := m.productEquiv
  boundary_eq := m.boundary_eq
  topOrientation := m.topOrientation

def Collars.PrismStructure.orientedPrism {l} (T : Collars.CompactPiece (l+1)) {A}
    (m : Collars.PrismStructure T.region A)
    (p : m.OrientsTop T) : Collars.OrientedPrism T A :=
  ⟨m.slit, m.smoothCut, m.productEquiv, m.boundary_eq, p⟩

def Collars.RoundedPrism.prismFace {l} (A : Collars.CompactPiece l) (r : Collars.Prism.End) :
    A.X → (Collars.RoundedPrism.prism A).boundary.X :=
  (Collars.RoundedPrism.halves A).j ∘ r.leg

lemma Collars.RoundedPrism.boundary_prismFace {l} (A : Collars.CompactPiece l)
    (r : Collars.Prism.End) (x) :
    (Collars.RoundedPrism.prism A).manifold.collar.boundary (Collars.RoundedPrism.prismFace A r x) =
      (x, r.depth 0) := by
  cases r
  · exact Collars.RoundedPrism.prism_top ..
  exact Collars.RoundedPrism.prism_bottom ..

end

end OAI.Geometry.Manifold
