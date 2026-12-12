import OAI.Geometry.Skein.SignedDisk.StateIso.RegularSlices

/-!
Pullback of a scaled cone, including its time component, gives a cylinder representative with one
input.
-/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

open scoped ContDiff

def taper (s : ℝ) := 1 - Real.smoothTransition (4*s-1) * (1-s)

lemma taper_low {s} (h : s ≤ 1/4) : taper s = 1 := by
  rw [taper, Real.smoothTransition.zero_of_nonpos (show 4*s-1 ≤ 0 by linarith)]
  ring

lemma taper_high {s} (h : 1/2 ≤ s) : taper s = s := by
  rw [taper, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*s-1 by linarith)]
  ring

lemma taper_bound (s) : s ≤ taper s := by
  rcases le_total (1/2) s with h|h
  · rw [taper_high h]
  · rw [taper]
    nlinarith [Real.smoothTransition.le_one (4*s-1)]

lemma taper_pos (s) : 0 < taper s := by
  rcases le_total s (1/4) with h|h
  · rw [taper_low h]; exact one_pos
  · linarith [taper_bound s]

lemma taper_smooth : ContDiff ℝ ∞ taper :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

def window : Diffeo MovieSpace MovieSpace where
  toFun p := (p.1, taper p.1 • p.2)
  invFun p := (p.1, (taper p.1)⁻¹ • p.2)
  left_inv p := Prod.ext rfl (inv_smul_smul₀ (taper_pos p.1).ne' p.2)
  right_inv p := Prod.ext rfl (smul_inv_smul₀ (taper_pos p.1).ne' p.2)
  contMDiff_toFun := (contDiff_fst.prodMk
    ((taper_smooth.comp contDiff_fst).smul contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk
    (((taper_smooth.comp contDiff_fst).inv
      (fun p => (taper_pos p.1).ne')).smul contDiff_snd)).contMDiff

def portCoords : CylinderPoints → SpaceTime := window ∘ localCoords

abbrev ambientPortCoords : CylinderPoints → AmbientSpace := coordinateDiffeo ∘ portCoords

lemma localCoords_here (p) : LocalDiffeoAt SmoothCylinder MovieSpace localCoords p := by
  have h :
      LocalDiffeoAt SmoothCylinder StateIso.Space.toOpenManifold (coordinateDiffeo ∘
          localCoords) p :=
    localCoords_pos.regular p
  exact ((localDiffeoAt_diffeo coordinateDiffeo.symm _).comp h).congr (.of_forall fun q =>
    coordinateDiffeo.symm_apply_apply (localCoords q))

lemma ray_here (p) : LocalDiffeoAt SmoothCylinder MovieSpace portCoords p :=
  (localDiffeoAt_diffeo window _).comp (localCoords_here p)

lemma ray_localCoords : portCoords =ᶠ[𝓝 portOrigin] localCoords := by
  have s : (localCoords portOrigin).1 < 1/4 := by rw [localCoords_star]; change (0:ℝ) < _; norm_num
  filter_upwards [(localCoords_here portOrigin).continuous.fst.eventually
      (eventually_lt_nhds s)] with p h
  change (_, taper _ • _) = localCoords p
  rw [taper_low h.le, one_smul]

lemma ambientPortCoords_star : ambientPortCoords portOrigin = 0 := by
  change euclideanEquiv (portCoords _) = 0
  rw [ray_localCoords.eq_of_nhds, localCoords_star, map_zero]

lemma ambientPortCoords_inj : Injective ambientPortCoords := by
  have i : Injective localCoords := by
    intro x y e
    apply Prod.ext
    · apply TangleCategory.boxChart.inj
      exact congrArg Prod.snd e
    exact Subtype.ext (sub_left_injective (congrArg Prod.fst e))
  exact coordinateDiffeo.injective.comp (window.injective.comp i)

lemma ambientPortCoords_here (p) :
    LocalDiffeoAt SmoothCylinder StateIso.Space.toOpenManifold ambientPortCoords p :=
  (localDiffeoAt_diffeo coordinateDiffeo _).comp (ray_here p)

lemma ambientPortCoords_pos :
    Manifold.Orientation.PreservesOrientation OrientedCylinder.orientation standard
      ambientPortCoords := by
  let sc := cylinderToEuclidean half half
  have c : IsPreconnected (univ : Set CylinderPoints) := by
    have k := (isPreconnected_univ (α := AmbientSpace)).image _ sc.symm.continuous.continuousOn
    rwa [image_univ, show range (sc.symm : AmbientSpace → CylinderPoints) = univ from
      range_eq_univ.mpr sc.symm.surjective] at k
  have p :
      Manifold.Orientation.PreservesOrientationAt OrientedCylinder.orientation standard
        ambientPortCoords portOrigin :=
    (localCoords_pos.pointwise portOrigin).germ (ray_localCoords.symm.fun_comp euclideanEquiv)
  exact Manifold.Orientation.positive_of (fun _ => p.extend c (fun x _ => ambientPortCoords_here x)
      trivial trivial)

lemma reach : ∃ c : OpenUnit, MapsTo (zoom c) (closedDisk 4) (range ambientPortCoords) := by
  have h := (LocalDiffeoAt.isOpen_image _ isOpen_univ (fun x _ => ambientPortCoords_here x))
  rw [image_univ] at h
  obtain ⟨ε, p, e⟩ :=
    Metric.isOpen_iff.mp h (0 : AmbientSpace) (mem_range.mpr ⟨portOrigin, ambientPortCoords_star⟩)
  obtain ⟨d, d0, hd⟩ := exists_between (lt_min p one_pos)
  obtain ⟨hd, d1⟩ := lt_min_iff.mp hd
  refine ⟨⟨d, d0, d1⟩, fun x hx => e ?_⟩
  have l : ‖x‖ ≤ 1 := by rw [← dist_zero_right]; exact hx
  change dist (d • x) (0 : AmbientSpace) < _
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg d0.le]
  exact (mul_le_of_le_one_right d0.le l).trans_lt hd

def chartRadius := reach.choose

def portChart : PartialDiffeo StateIso.Space.toOpenManifold SmoothCylinder :=
  haveI : Nonempty SmoothCylinder.X := ⟨portOrigin⟩
  (openPartialDiffeo isOpen_univ
    (fun p _ => (localDiffeoAt_diffeo (zoom chartRadius).symm _).comp (ambientPortCoords_here p))
    ((zoom chartRadius).symm.injective.comp ambientPortCoords_inj).injOn).symm

lemma portChart_covers : closedDisk 4 ⊆ portChart.source := by
  intro x hx
  obtain ⟨p, e⟩ := reach.choose_spec hx
  refine ⟨p, trivial, ?_⟩
  change (zoom chartRadius).symm (ambientPortCoords p) = _
  change ambientPortCoords p = zoom chartRadius x at e
  rw [e, (zoom chartRadius).symm_apply_apply]

lemma portChart_germ {x} (h : x ∈ portChart.source) :
    ambientPortCoords ∘ portChart =ᶠ[𝓝 x] zoom chartRadius := by
  filter_upwards [portChart.open_source.mem_nhds h] with y i
  have e : (zoom chartRadius).symm (ambientPortCoords (portChart y)) = y := portChart.left_inv i
  exact ((zoom chartRadius).apply_symm_apply _).symm.trans (congrArg (zoom chartRadius) e)

lemma tip_in : (0 : AmbientSpace) ∈ disk 4 := Metric.mem_ball_self one_pos

lemma tip_source : (0 : AmbientSpace) ∈ portChart.source :=
  portChart_covers (Metric.ball_subset_closedBall tip_in)

lemma portChart_tip : portChart (0 : AmbientSpace) = portOrigin := by
  apply ambientPortCoords_inj
  rw [(show ambientPortCoords (portChart (0 : AmbientSpace)) =
        _ from (portChart_germ tip_source).eq_of_nhds),
    zoom_eq, smul_zero, ambientPortCoords_star]

lemma portChart_tendsto_zero : Tendsto portChart (𝓝 (0 : AmbientSpace)) (𝓝 portOrigin) := by
  rw [← portChart_tip]
  exact (localDiffeoAt_partialDiffeo portChart tip_source).continuous

lemma portChart_localCoords :
    euclideanEquiv ∘ localCoords ∘ portChart =ᶠ[𝓝 (0 : AmbientSpace)] zoom chartRadius :=
  ((ray_localCoords.symm.comp_tendsto portChart_tendsto_zero).fun_comp euclideanEquiv).trans
    (portChart_germ tip_source)

def inputBall : InputBall (fillingAmbient OrientedCylinder) where
  c := portChart
  covers := portChart_covers
  pos x hx := by
    have p :
        Manifold.Orientation.PreservesOrientationAt standard OrientedCylinder.orientation portChart
          x :=
      (ambientPortCoords_pos.pointwise (portChart x)).of_comp_left_regular (localDiffeoAt_partialDiffeo portChart hx)
        (((zoom_pos chartRadius).pointwise x).germ (portChart_germ hx).symm)
    exact ⟨p.regular, p.preserves⟩

def pulledCone (u : GenericLink) : TangleCategory.Frame SmoothCylinder :=
  pullFrame SmoothCylinder ambientPortCoords (cone (ConeMovie.boundaryLink u))

lemma pulledCone_neat (u) : Neat (n := 2) SmoothCylinder (pulledCone u) :=
  neat_iff.mpr fun x m => (ambientPortCoords_here x).pull
    (regularFrameAt_of_neat (BallEvaluation.neat4 _) _ ((ambientPortCoords_here x).supp_iff.mp m))

lemma pulledCone_collar (u) {x} (hx : x ∈ portChart.source) :
    pullFrame StateIso.Space.toOpenManifold portChart (pulledCone u) =ᶠ[𝓝 x] cone
      (ConeMovie.boundaryLink u) :=
  ((localDiffeoAt_partialDiffeo portChart hx).smoothAt.pullFrame_near
      (ambientPortCoords_here _).smoothAt _).trans
    ((pullFrame_congr _ (portChart_germ hx)).trans (.of_eq (zoom_cone _ chartRadius)))

lemma pulledCone_closed (u) {x} (hx : x ≠ portOrigin)
    (m : x ∈ closure (Skein.TangleCategory.support (pulledCone u))) :
    x ∈ Skein.TangleCategory.support (pulledCone u) := by
  have i (y) :
      y ∈ Skein.TangleCategory.support (pulledCone u) ↔
        ambientPortCoords y ∈ (ConeMovie.boundaryLink u).cone.support :=
    (ambientPortCoords_here y).supp_iff.trans (ConeMovie.boundaryLink u).cone.frame_ne
  apply (i x).mpr
  refine (ConeMovie.boundaryLink u).cone_closed_away_from_zero
    (fun e => hx (ambientPortCoords_inj (e.trans ambientPortCoords_star.symm))) ?_
  exact (MapsTo.closure (fun y => (i y).mp)
    (continuous_iff_continuousAt.mpr (fun y => (ambientPortCoords_here y).continuous))) m

lemma pulledCone_strip (u) :
    pulledCone u = pullFrame SmoothCylinder portCoords (ambientCone u) :=
  funext fun p => ((ray_here p).smoothAt.pullFrame_comp (localDiffeoAt_diffeo coordinateDiffeo
        _).smoothAt _).symm

lemma pulledCone_initiallyZero (u) : InitiallyZero (pulledCone u) portTime := by
  intro x t i
  rw [pulledCone_strip]
  exact pullFrame_mono (b' := 0) (ambientCone_zero u (sub_nonpos.mpr i))

local notation "pin" => GenericLink.radialCoordinate 0

def coneScale (t : OpenUnit) := (t.val - initialTime)⁻¹ * taper (t.val-initialTime)

lemma scale_bound {t} (i : portTime < t) : 1 ≤ coneScale t := by
  have p : 0 < t.val - initialTime := sub_pos.mpr i
  rw [coneScale, le_inv_mul_iff₀ p, mul_one]
  exact taper_bound _

lemma scale_pos {t} (i : portTime < t) : 0 < coneScale t := one_pos.trans_le (scale_bound i)

lemma scale_one {t : OpenUnit} (i : 3/4 ≤ t.val) : coneScale t = 1 := by
  have j : 1/2 ≤ t.val-initialTime := by unfold initialTime; linarith
  rw [coneScale, taper_high j, inv_mul_cancel₀ (((by norm_num : (0 : ℝ) < 1/2).trans_le j).ne')]

lemma scale_image (x t) : pin (portCoords (x, t)) = coneScale t • boxCoords x := by
  change (t.val-initialTime)⁻¹ • (taper (t.val-initialTime) • boxCoords x - 0) = _
  rw [sub_zero, smul_smul, coneScale]

lemma pulledCone_pos (u x) {t} (i : portTime < t) :
    pulledCone u (x, t) = pullFrame SmoothCylinder (pin ∘ portCoords) (linkFrame u) (x, t) := by
  have p : 0 < (portCoords (x, t)).1 := sub_pos.mpr i
  rw [pulledCone_strip, ← (ray_here _).smoothAt.pullFrame_comp (pin_smooth p)]
  exact pullFrame_mono (ambientCone_pos u p)

lemma pulledCone_hit {u x t} (i : portTime < t)
    (m : (x, t) ∈ Skein.TangleCategory.support (pulledCone u)) :
    coneScale t • boxCoords x ∈ Skein.TangleCategory.support (linkFrame u) := by
  rw [← scale_image]
  exact fun k => m ((pulledCone_pos u x i).trans (pullFrame_mono (b' := 0) k))

lemma pulledCone_timeEmbedding (u) {t} (i : portTime < t) :
    slice (pulledCone u) t =
      pullFrame BoxInterior boxCoords (pullFrame TangleSpace (magnify _ (scale_pos i))
          (linkFrame u)) := by
  funext x
  have p : 0 < (portCoords (x, t)).1 := sub_pos.mpr i
  refine (pullFrame_mono (pulledCone_pos u x i)).trans ?_
  have dg := (pin_smooth p).comp (ray_here (x, t)).smoothAt
  refine back_square (timeEmbedding_smooth t x) dg
    (boxCoords_here x).smoothAt (localDiffeoAt_diffeo (magnify _ (scale_pos i)) _).smoothAt
    ?_ _
  exact .of_forall fun y => scale_image y t

lemma contract {r : ℝ} (i : r ∈ Icc 0 1) {v} (m : v ∈ range boxCoords) :
    r • v ∈ range boxCoords := by
  obtain ⟨⟨y, x⟩, rfl⟩ := m
  have hx : r • x.val ∈ Band := (convex_Ioo (-1 : ℝ) 1).smul_mem_of_zero_mem
    (by norm_num) x.prop i
  have hy : r • y.val ∈ disk 2 := (convex_ball _ _).smul_mem_of_zero_mem
    (Metric.mem_ball_self one_pos) y.prop i
  exact ⟨(⟨_, hy⟩, ⟨_, hx⟩), Prod.ext rfl (map_smul TangleCategory.planeEquiv r y.val)⟩

lemma contracts {t} (i : portTime < t) : (coneScale t)⁻¹ ∈ Icc 0 1 :=
  ⟨inv_nonneg.mpr (scale_pos i).le, inv_le_one_of_one_le₀ (scale_bound i)⟩

lemma boxCoords_open : Topology.IsOpenEmbedding boxCoords :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (boxCoords_here x).continuous)
      TangleCategory.boxChart.inj
    (fun s i => LocalDiffeoAt.isOpen_image s i (fun x _ => boxCoords_here x))

variable {a : ClosedTangle} {u : GenericLink}

lemma PresentsLink.pulledCone_allSlicesSharp (h : PresentsLink a u) :
    AllSlicesSharp (pulledCone u) := by
  intro t
  rcases le_or_gt t portTime with i|i
  · exact sharpSlice_of_zero (fun x => pulledCone_initiallyZero u x t i)
  constructor
  · intro x m
    rw [pulledCone_timeEmbedding u i, (boxCoords_here x).supp_iff,
        (localDiffeoAt_diffeo _ _).supp_iff]
    exact pulledCone_hit i m
  · rw [pushFrame_id (pulledCone_timeEmbedding u i).symm]
    · exact ((magnify_diag _ (scale_pos i)).sharpProjection rfl).mpr (linkFrame_sharp u)
    · intro v m
      rw [(localDiffeoAt_diffeo _ _).supp_iff, linkFrame_supp] at m
      have w : coneScale t • v ∈ range boxCoords := h.covers m
      have k := contract (contracts i) w
      rwa [inv_smul_smul₀ (scale_pos i).ne'] at k

open CylinderMovie

lemma PresentsLink.pulledCone_endCollars (h : PresentsLink a u) :
    TangleEnds StateIso.emptyTangle a (pulledCone u) := by
  constructor
  · exact eventually_startFilter.mpr ⟨portTime, fun t i x => pulledCone_initiallyZero u x t i.le⟩
  · apply eventually_endFilter.mpr
    refine ⟨⟨3/4, by norm_num⟩, fun t i x => ?_⟩
    change 3/4 < t.val at i
    change BoxPoints at x
    have j : portTime < t := show 1/4 < t.val from lt_trans (show 1/4 < (3 : ℝ)/4 by norm_num) i
    have e : pin ∘ portCoords =ᶠ[𝓝 (x, t)] boxCoords ∘ Prod.fst := by
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (eventually_gt_nhds i)] with y p
      exact (scale_image y.1 y.2).trans (by rw [scale_one p.le, one_smul]; rfl)
    have k : SmoothAt SmoothCylinder BoxInterior Prod.fst (x, t) :=
      smoothAt_fst (A := BoxInterior) (B := openUnitInterval)
    rw [pulledCone_pos u x j, pullFrame_germ _ e, ← k.pullFrame_comp (boxCoords_here _).smoothAt,
        h.exact]
    rfl
  · let U := (fun p : ℝ × Projection.Space => p.1 • p.2) '' (Icc 0 1 ×ˢ u.curve.support)
    have i : IsCompact (boxCoords ⁻¹' U) := by
      have r : U ⊆ range boxCoords := image_subset_iff.mpr fun _ w => contract w.1 (h.covers w.2)
      rw [boxCoords_open.isEmbedding.isCompact_iff, image_preimage_eq_of_subset r]
      exact (isCompact_Icc.prod u.regular.1).image (continuous_fst.smul continuous_snd)
    filter_upwards [i.compl_mem_cocompact] with x n t
    rcases le_or_gt t portTime with j|j
    · exact pulledCone_initiallyZero u x t j
    by_contra m
    have k := pulledCone_hit (u := u) j (x := x) m
    rw [linkFrame_supp] at k
    exact n ⟨(_, _), ⟨contracts j, k⟩, inv_smul_smul₀ (scale_pos j).ne' (boxCoords x)⟩

variable {K : BallOperations} {g : Bidegree}

abbrev GradedLabel (K : BallOperations) (u : GenericLink) (g : Bidegree) :=
  K.Label (ConeMovie.boundaryLink u) g

def portLabel (l : StateIso.GradedLabel K u g) : Label K := ⟨_, g, l⟩

def labeledPort (l : StateIso.GradedLabel K u g) : LabelledBall K (fillingAmbient OrientedCylinder) :=
  ⟨inputBall, portLabel l⟩

def generatorDrawing (l : StateIso.GradedLabel K u g) :
    TangleCategory.Filling K (fillingAmbient OrientedCylinder) where
  w := pulledCone u
  neat := pulledCone_neat _
  list := [labeledPort l]
  pair := by simp
  collar i m _ hx := by
    cases (List.mem_singleton.mp m).symm
    exact pulledCone_collar u (portChart_covers hx)

def labelMovie (h : PresentsLink a u) (l : StateIso.GradedLabel K u g) :
    Films K StateIso.emptyTangle a :=
  ⟨generatorDrawing l, (surfaceMovie_iff _).mpr (by
    refine ⟨?_, h.pulledCone_endCollars⟩
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨e, m⟩ := closure_inter_subset_inter_closure _ _ hx
    replace e := (generatorDrawing l).closed_exterior.closure_subset e
    refine ⟨e, pulledCone_closed u ?_ m⟩
    rintro rfl
    exact (generatorDrawing l).exterior_avoids (List.mem_singleton_self _) e ⟨_, tip_in, portChart_tip⟩)⟩

end

end OAI.Geometry.Skein.SignedDisk.StateIso
