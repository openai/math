import OAI.Geometry.ExoticSphere.SurfaceDegree
import OAI.Geometry.Skein.BallEvaluation.Presentation
import OAI.Geometry.Skein.SignedDisk.StateIso.RadialExpansion

/-!
Passing from the closed movie cylinder to space preserves admissibility at infinity.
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

lemma low_positive :
    Manifold.Orientation.PreservesOrientation OrientedCylinder.orientation
      OrientedCylinder.orientation (Prod.map id lower) := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval
      Manifold.Collars.planeCylinder.inside.orientation)
    (Manifold.Orientation.withOpenInterval Manifold.Collars.planeCylinder.inside.orientation) _
  rw [Manifold.Orientation.withOpenInterval_eq]
  exact (Manifold.Orientation.PreservesOrientation.identity _).prod
    ExoticSphere.SurfaceDegree.lower_pos.1

abbrev initialTime : ℝ := 1/4

abbrev portTime : OpenUnit := ⟨initialTime, by norm_num [initialTime]⟩

abbrev timeOrigin : OpenUnit := lower portTime

def normal (t : OpenUnit) : ℝ := 2*t.val - initialTime

private abbrev normTime (t : OpenUnit) := TangleCategory.filmTime.map t

private lemma normTime_band (t : OpenUnit) : normTime t ∈ Band := by
  change 2*t.val - 1 ∈ Ioo (-1) 1
  constructor
  · linarith [t.prop.1]
  · linarith [t.prop.2]

private abbrev width : OpenUnit := ⟨7/8, by norm_num⟩

private def plusReal (c : ℝ) :
    Diffeo Manifold.Orientation.realLine Manifold.Orientation.realLine where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x _
  right_inv x := sub_add_cancel x _
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

def timeDiffeo : Diffeo openUnitInterval Manifold.Orientation.realLine :=
  let f : Diffeo openUnitInterval Manifold.Orientation.realLine :=
    ballToSpace (E := ℝ) width Manifold.Orientation.realLine.atlas.dim normTime
    TangleCategory.filmTime.here TangleCategory.filmTime.inj (by
      intro y
      rw [Real.norm_eq_abs, abs_lt]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl⟩
        exact normTime_band _
      · rintro ⟨l, r⟩
        refine ⟨⟨(y+1)/2, by constructor <;> linarith⟩, ?_⟩
        change 2*((y+1)/2)-1 = y
        ring)
  f.trans (plusReal (1-initialTime))

abbrev clock : OpenUnit → ℝ := timeDiffeo

lemma clock_mono : StrictMono clock := by
  have h : StrictMonoOn (expansionProfile width).run Band :=
    (expansionProfile width).strictMonoOn (convex_Ioo ..)
      (fun _ hx => (expansionProfile.pos _ _).mpr (abs_lt.mpr hx))
  intro t u (k : t.val < u.val)
  exact add_lt_add_left (h (normTime_band t) (normTime_band u)
    (show 2*t.val-1 < 2*u.val-1 by linarith)) (1-initialTime)

def InMovieInterval (t : OpenUnit) := t.val ∈ Ioo (1/16) (7/8)

lemma clock_eq_normalized {t} (h : InMovieInterval t) : clock t = normal t := by
  have le : ‖normTime t‖ ≤ width.val := by
    change |2*t.val-1| ≤ 7/8
    rcases h with ⟨l, r⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change (expansionProfile width).run (normTime t) + (1-initialTime) = _
  rw [expansionProfile.core _ le]
  change 2*t.val-1 + (1-initialTime) = 2*t.val - initialTime
  ring

lemma timeOrigin_mem : InMovieInterval timeOrigin := by
  norm_num [timeOrigin, portTime, InMovieInterval, lower, initialTime]

lemma clock_origin : clock timeOrigin = 0 := by
  rw [clock_eq_normalized timeOrigin_mem]
  norm_num [normal, timeOrigin, lower, portTime, initialTime]

/-- Scale factor for continuing a product end as a cone. -/
def liftSize (s : ℝ) := 1 + Real.smoothTransition (s-2) * (s-1)

lemma liftSize_flat {s} (h : s ≤ 2) : liftSize s = 1 := by
  rw [liftSize, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, add_zero]

lemma liftSize_pos (s) : 0 < liftSize s := by
  rcases le_total s 2 with h|h
  · rw [liftSize_flat h]; exact one_pos
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg
      (Real.smoothTransition.nonneg _) (by linarith))

lemma liftSize_big {s} (h : 3 ≤ s) : liftSize s = s := by
  rw [liftSize, Real.smoothTransition.one_of_one_le (show 1 ≤ s-2 by linarith)]
  ring

lemma liftSize_smooth : ContDiff ℝ ∞ liftSize :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

section
open Real

private def stretchProfile (s x : ℝ) : ℝ :=
  1 - 1/2 * smoothTransition (2-4*s) * smoothTransition (16*x-1)

private lemma stretchProfile_pos (s x) : 0 < stretchProfile s x := by
  unfold stretchProfile
  have : 1/2 * smoothTransition (2-4*s) * smoothTransition (16*x-1) ≤ 1/2 * 1 * 1 := by
    gcongr
    · exact smoothTransition.nonneg _
    · exact smoothTransition.le_one _
    · exact smoothTransition.le_one _
  linarith

private lemma stretchProfile_smooth : ContDiff ℝ ∞ (uncurry stretchProfile) :=
  contDiff_const.sub ((contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)))).mul
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))

private def stretchGrowth (s : ℝ) : RadialProfile where
  profile := stretchProfile s
  smooth := stretchProfile_smooth.comp (contDiff_const.prodMk contDiff_id)
  down := by
    intro a b h
    have p := smoothTransition.nonneg (2-4*s)
    unfold stretchProfile
    gcongr
    exact smoothTransition.monotone (by linarith)
  lo x := (stretchProfile_pos s x).le
  hi x := sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num)
    (smoothTransition.nonneg _)) (smoothTransition.nonneg _))
  base := stretchProfile_pos s 0

def stretchHome (s : ℝ) : Diffeo Manifold.Orientation.realLine Manifold.Orientation.realLine :=
  promote ((stretchGrowth s).run (E := ℝ))
    (fun _ => (stretchGrowth s).here (E := ℝ) Manifold.Orientation.realLine.atlas.dim
        (stretchProfile_pos _ _))
    ⟨fun _ _ => (stretchGrowth s).inj (stretchProfile_pos ..) (stretchProfile_pos ..),
      fun x => let ⟨y, _, e⟩ := (stretchGrowth s).surj x; ⟨y, e⟩⟩

abbrev stretch (s : ℝ) : ℝ → ℝ := stretchHome s

private lemma stretch_eq (s x) : stretch s x = (stretchProfile s (x^2))⁻¹ * x := by
  rw [← sq_abs x]
  rfl

lemma stretch_smooth : ContDiff ℝ ∞ (uncurry stretch) := by
  rw [show uncurry stretch = _ from funext (fun z => stretch_eq z.1 z.2)]
  exact (((stretchProfile_smooth.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))).inv
    (fun _ => (stretchProfile_pos ..).ne')).mul contDiff_snd)

lemma stretch_tip {x : ℝ} (hx : |x| ≤ 1/4) (s) : stretch s x = x := by
  rw [stretch_eq, stretchProfile, smoothTransition.zero_of_nonpos
    (show 16*x^2-1 ≤ 0 by nlinarith [sq_abs x, abs_nonneg x])]
  norm_num

lemma stretch_side {s x} (hs : s ≤ 1/4) (hx : 3/8 ≤ |x|) :
    stretch s x = 2 * x := by
  rw [stretch_eq, stretchProfile, smoothTransition.one_of_one_le
      (show 1 ≤ 2-4*s by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 16*x^2-1 by nlinarith [sq_abs x])]
  norm_num

lemma stretch_off {s} (hs : 1/2 ≤ s) (x) : stretch s x = x := by
  rw [stretch_eq, stretchProfile, smoothTransition.zero_of_nonpos (show 2-4*s ≤ 0 by linarith)]
  norm_num

end

/-- The common spatial diffeo used once base expansion is the identity. -/
def spread (s : ℝ) (z : Projection.Space) : Projection.Space := liftSize s • (stretch s z.1, z.2)

lemma spread_smooth : ContDiff ℝ ∞ (uncurry spread) :=
  (liftSize_smooth.comp contDiff_fst).smul
    ((stretch_smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd)

def resize {c : ℝ} (hc : 0 < c) : Diffeo TangleSpace TangleSpace :=
  ((Units.mk0 c hc.ne') • ContinuousLinearEquiv.refl ℝ Projection.Space).toDiffeomorph

def spreadHome (s : ℝ) : Diffeo TangleSpace TangleSpace :=
  ((productDiffeo ℝ TransversePlane).symm.trans
    (((stretchHome s).prodCongr (Diffeomorph.refl ..)).trans
      (productDiffeo ℝ TransversePlane))).trans (resize (liftSize_pos s))

lemma spread_big {s} (h : 3 ≤ s) (z) : spread s z = s • z := by
  rw [spread, liftSize_big h, stretch_off (show 1/2 ≤ s by linarith)]

lemma spread_mid {s : ℝ} (lo : 1/2 ≤ s) (hi : s ≤ 2) (z) :
    spread s z = z := by
  rw [spread, liftSize_flat hi, stretch_off lo, one_smul]

private def shear :
    Diffeo (Manifold.Orientation.realLine.prod TangleSpace)
      (Manifold.Orientation.realLine.prod TangleSpace) :=
  promote («over» (uncurry spread))
    (fun (s, z) => by
      have h :
          SmoothAt (Manifold.Orientation.realLine.prod TangleSpace) TangleSpace (uncurry spread)
            (s, z) :=
        let k : SmoothAt MovieSpace TangleSpace (uncurry spread) (s, z) :=
          (smoothAt_self_iff _ _ _ _).mpr (.of_forall fun _ => spread_smooth.contDiffAt)
        k.comp (f := id) (B := MovieSpace) (A := Manifold.Orientation.realLine.prod TangleSpace) (localDiffeoAt_diffeo (productDiffeo ℝ Projection.Space) _).smoothAt
      exact h.localDiffeoAt_over (localDiffeoAt_diffeo (spreadHome s) z))
    ⟨by
      rintro ⟨s, x⟩ ⟨t, y⟩ e
      obtain rfl : s = t := congrArg Prod.fst e
      exact Prod.ext rfl ((spreadHome s).injective (congrArg Prod.snd e)),
      fun (s, x) => ⟨(s, (spreadHome s).symm x), Prod.ext rfl ((spreadHome s).apply_symm_apply x)⟩⟩

variable (r : OpenUnit)

def unscaledCoords : Diffeo SmoothCylinder MovieSpace :=
  (((base r).prodCongr timeDiffeo).trans (Diffeomorph.prodComm ..)).trans
    (shear.trans (productDiffeo ℝ Projection.Space))

lemma unscaledCoords_eq (x t) :
    unscaledCoords r (x, t) = (clock t, spread (clock t) (base r x)) := rfl

lemma unscaledCoords_core (x t) (h : thickness x ≤ r.val) :
    unscaledCoords r (x, t) = (clock t, spread (clock t) (boxCoords x)) := by
  rw [unscaledCoords_eq, base_core h]

lemma unscaledCoords_top (x t) (h : 3 ≤ clock t) :
    unscaledCoords r (x, t) = (clock t, clock t • (base r x : Projection.Space)) := by
  rw [unscaledCoords_eq, spread_big h]

def localCoords : CylinderPoints → SpaceTime := fun (x, t) => (t.val - initialTime, boxCoords x)

abbrev portOrigin : CylinderPoints := (center, portTime)

lemma localCoords_pos :
    Manifold.Orientation.PreservesOrientation OrientedCylinder.orientation standard
      (euclideanEquiv ∘ localCoords) := by
  let v : SpaceTime := (-initialTime, 0)
  have e : euclideanEquiv ∘ localCoords = move (euclideanEquiv v) ∘ euclideanCoords := by
    funext p
    change euclideanEquiv (p.2.val - initialTime, boxCoords p.1) = euclideanEquiv _ +
      euclideanEquiv (p.2.val, boxCoords p.1)
    rw [← map_add]
    exact congrArg _ <| Prod.ext (sub_eq_neg_add ..) (zero_add _).symm
  rw [e]
  exact euclideanCoords_pos.comp (move_pos _)

lemma localCoords_star : localCoords portOrigin = 0 :=
  Prod.ext (sub_self _) boxCoords_center

private lemma safe :
    ∀ᶠ p : CylinderPoints in 𝓝 portOrigin,
      clock (lower p.2) = p.2.val - initialTime ∧ clock (lower p.2) ≤ 1/4 := by
  have ct : ContinuousAt (fun p : CylinderPoints => lower p.2) portOrigin :=
    ExoticSphere.SurfaceDegree.lower_pos.2.continuous.continuousAt.comp continuousAt_snd
  filter_upwards [ct.eventually (continuous_subtype_val.continuousAt
      (isOpen_Ioo.mem_nhds timeOrigin_mem)),
    ct.eventually (timeDiffeo.continuous.continuousAt.eventually
      (eventually_le_nhds (show clock timeOrigin < 1/4 by rw [clock_origin]; norm_num)))]
      with p h k
  refine ⟨(clock_eq_normalized h).trans ?_, k⟩
  change 2*(p.2.val/2) - initialTime = _
  ring

lemma unscaledCoords_localCoords :
    (unscaledCoords r : CylinderPoints → SpaceTime) ∘ Prod.map id lower =ᶠ[𝓝 portOrigin]
      localCoords := by
  have thin : thickness center < r.val := by rw [thickness_center]; exact r.prop.1
  have small : |(boxCoords center).1| < 1/4 := by rw [boxCoords_center]; change |(0:ℝ)| < _; norm_num
  have ct : ContinuousAt boxCoords center := (boxCoords_here center).continuous
  filter_upwards [safe,
    (continuousAt_fst (p := portOrigin)).eventually
      (thickness_ct.continuousAt.eventually (eventually_lt_nhds thin)),
    (continuousAt_fst (p := portOrigin)).eventually
      (ct.fst.abs.eventually (eventually_lt_nhds small))]
    with p h i j
  change unscaledCoords r (p.1, lower p.2) = (p.2.val - initialTime, boxCoords p.1)
  rw [unscaledCoords_core _ _ _ i.le, spread,
    liftSize_flat (h.2.trans (by norm_num)), one_smul, stretch_tip j.le, h.1]

lemma unscaledCoords_pos :
    Manifold.Orientation.PreservesOrientation OrientedCylinder.orientation standard
      (euclideanEquiv ∘ unscaledCoords r) :=
  positive_of_positiveAt ((unscaledCoords r).trans coordinateDiffeo) _ <|
    (low_positive.pointwise portOrigin).of_comp_right
      ((localCoords_pos.pointwise _).germ ((unscaledCoords_localCoords r).symm.fun_comp
            euclideanEquiv))

abbrev abscissa (b : ℝ) : SpaceTime := (0, b, 0)

lemma offset {f : BoxPoints → BoxPoints} (cf : Continuous f) {b : ℝ} (hb : |b| = 1)
    (sq : ∀ x, boxCoords (f x) = (((boxCoords x).1+b)/2, (boxCoords x).2)) :
    ∀ᶠ r in atTop, (unscaledCoords r : CylinderPoints → SpaceTime) ∘
      Prod.map f lower =ᶠ[𝓝 portOrigin]
      fun p => abscissa b + localCoords p := by
  have side : 3/8 < |(boxCoords (f center)).1| := by
    rw [sq, boxCoords_center]
    change 3/8 < |(0+b)/2|
    rw [zero_add, abs_div, hb]
    norm_num
  have ct : Continuous boxCoords :=
    continuous_iff_continuousAt.mpr fun x => (boxCoords_here x).continuous
  filter_upwards [thickness_bound (s := {f center}) isCompact_singleton] with r hr
  have h := hr _ (mem_singleton (f center))
  have k : ContinuousAt (fun p : CylinderPoints => f p.1) portOrigin :=
    (cf.comp continuous_fst).continuousAt
  filter_upwards [safe,
    k.eventually (thickness_ct.continuousAt.eventually (eventually_lt_nhds h)),
    k.eventually (ct.fst.abs.continuousAt.eventually (eventually_gt_nhds side))]
    with p g i j
  change unscaledCoords r (f p.1, lower p.2) = _
  rw [unscaledCoords_core _ _ _ i.le, spread, liftSize_flat (g.2.trans (by norm_num)), one_smul,
    stretch_side g.2 j.le, g.1, sq]
  change (_, 2*(((boxCoords p.1).1+b)/2), (boxCoords p.1).2) =
    (0+_, b+(boxCoords p.1).1, (0 : TransversePlane) + _)
  rw [zero_add, zero_add]
  congr 2
  ring

end

end OAI.Geometry.Skein.SignedDisk.StateIso

/-! Admissibility at space-time infinity is preserved, iff. -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

abbrev linkFrame (u : GenericLink) : TangleCategory.Frame TangleSpace := ConeMovie.link u

lemma linkFrame_supp (u) : TangleCategory.support (linkFrame u) = u.curve.support := Set.ext (ConeMovie.mem_link u)

structure PresentsLink (a : ClosedTangle) (u : GenericLink) : Prop where
  exact : pullFrame BoxInterior boxCoords (linkFrame u) = a.w
  covers : u.curve.support ⊆ range boxCoords

variable {a : ClosedTangle} {u : GenericLink}

lemma PresentsLink.image (h : PresentsLink a u) :
    boxCoords '' TangleCategory.support (a.w : TangleCategory.Frame BoxInterior) = u.curve.support := by
  have k (x) :
      x ∈ TangleCategory.support (a.w : TangleCategory.Frame BoxInterior) ↔ boxCoords x ∈ u.curve.support := by
    rw [← linkFrame_supp]
    exact (boxCoords_here x).same (congrFun h.exact x)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (k x).mp hx
  · intro y hy
    obtain ⟨x, rfl⟩ := h.covers hy
    exact ⟨x, (k x).mpr hy, rfl⟩

def SupportBound (a : ClosedTangle) (r : OpenUnit) :=
  ∀ z ∈ TangleCategory.support (a.w : TangleCategory.Frame BoxInterior), thickness z < r.val

lemma supportBound (a : ClosedTangle) : ∀ᶠ r in atTop, SupportBound a r :=
  thickness_bound (compact a)

lemma PresentsLink.pullback_linkFrame (h : PresentsLink a u) {r} (hr : SupportBound a r) :
    pullFrame BoxInterior (base r) (linkFrame u) = a.w := by
  funext x
  by_cases hx : x ∈ TangleCategory.support (a.w : TangleCategory.Frame BoxInterior)
  · exact (pullFrame_germ _ (base_near (hr x hx))).trans (congrFun h.exact x)
  · rw [show a.w x = 0 from not_not.mp hx]
    by_contra hn
    have m := (localDiffeoAt_diffeo (base r) x).supp_iff.mp hn
    rw [linkFrame_supp, ← h.image] at m
    obtain ⟨y, hy, k⟩ := m
    cases (base r).injective ((base_core (hr y hy).le).trans k)
    exact hx hy

abbrev ambientCone (u : GenericLink) : TangleCategory.Frame MovieSpace :=
  pullFrame MovieSpace coordinateDiffeo (cone (ConeMovie.boundaryLink u))

lemma ambientCone_supp (u : GenericLink) (x : SpaceTime) :
    x ∈ TangleCategory.support (ambientCone u) ↔ x ∈ (u.Cone 0).support :=
  (localDiffeoAt_diffeo coordinateDiffeo x).supp_iff.trans
    ((FramedLink.cone (ConeMovie.boundaryLink u)).frame_ne.trans (ConeMovie.copy_cone u x).1)

local notation "pin" => GenericLink.radialCoordinate 0

lemma pin_smooth {x : SpaceTime} (hx : 0 < x.1) : SmoothAt MovieSpace TangleSpace pin x :=
  (smoothAt_self_iff _ _ _ _).mpr ((continuousAt_fst.eventually
    (eventually_gt_nhds hx)).mono fun _ p => GenericLink.smoothAt_radialCoordinate p)

lemma ambientCone_pos (u : GenericLink) {x : SpaceTime} (hx : 0 < x.1) :
    ambientCone u x = pullFrame MovieSpace pin (linkFrame u) x := by
  have k := ((ConeMovie.copy_cone u x).trans (GenericLink.radial_pullback hx)).2
  rw [ambientCone, pullFrame_eq, coordinateDiffeo_d, pullFrame_eq,
    show derivAt MovieSpace TangleSpace pin x = fderiv ℝ pin x from d_self MovieSpace.atlas.dim TangleSpace.atlas.dim _ _]
  apply ContinuousLinearMap.ext
  intro v
  have e :
      planeEquiv.symm ((ConeMovie.boundaryLink u).cone.frame (euclideanEquiv x)
          (euclideanEquiv v)) =
      u.curve.conormal (pin x) (fderiv ℝ pin x v) := DFunLike.congr_fun k v
  exact (Projection.planeEquiv.apply_symm_apply _).symm.trans (congrArg Projection.planeEquiv e)

lemma ambientCone_zero (u : GenericLink) {x : SpaceTime} (hx : x.1 ≤ 0) : ambientCone u x = 0 :=
  by_contradiction fun m => hx.not_gt (GenericLink.shell ((ambientCone_supp u x).mp m)).1

variable (r : OpenUnit)

abbrev terminalCone (u : GenericLink) (r : OpenUnit) : TangleCategory.Frame SmoothCylinder :=
  pullFrame SmoothCylinder (unscaledCoords r) (ambientCone u)

open CylinderMovie

attribute [local irreducible] timeDiffeo base unscaledCoords
lemma PresentsLink.terminalCone_eventually (h : PresentsLink a u) (hr : SupportBound a r) (x t)
    (ht : 3 < clock t) :
    terminalCone u r (x, t) = constantFrame a (x, t) := by
  have high (z : BoxPoints) (s) (hs : 3 < clock s) :
      pin (unscaledCoords r (z, s)) = base r z := by
    rw [unscaledCoords_top _ _ _ hs.le]
    change (clock s)⁻¹ • (clock s • (base r z : Projection.Space) - 0) = _
    rw [sub_zero, inv_smul_smul₀ (show clock s ≠ 0 by linarith only [hs])]
  have e : pin ∘ unscaledCoords r =ᶠ[𝓝 (x, t)] (base r) ∘ Prod.fst :=
    ((timeDiffeo.continuous.comp continuous_snd).continuousAt.eventually
      (eventually_gt_nhds ht)).mono fun p => high p.1 p.2
  have p : 0 < (unscaledCoords r (x,t)).1 := by rw [unscaledCoords_eq]; exact lt_trans (by norm_num) ht
  calc
    _ = pullFrame SmoothCylinder (unscaledCoords r) (pullFrame MovieSpace pin (linkFrame u)) (x, t) :=
      pullFrame_mono (ambientCone_pos u p)
    _ = pullFrame SmoothCylinder Prod.fst (pullFrame BoxInterior (base r) (linkFrame u)) (x, t) := by
      rw [(localDiffeoAt_diffeo _ _).smoothAt.pullFrame_comp (pin_smooth p), pullFrame_germ _ e]
      exact (smoothAt_fst.pullFrame_comp (localDiffeoAt_diffeo _ _).smoothAt _).symm
    _ = _ := by rw [h.pullback_linkFrame hr]; rfl

lemma to_cone (x : CylinderPoints) :
    x ∈ TangleCategory.support (terminalCone u r) ↔ unscaledCoords r x ∈ (u.Cone 0).support :=
  (localDiffeoAt_diffeo (unscaledCoords r) x).supp_iff.trans (ambientCone_supp u _)

lemma PresentsLink.terminalCone_endCollars (h : PresentsLink a u) (hr : SupportBound a r) :
    TangleEnds StateIso.emptyTangle a (terminalCone u r) := by
  constructor
  · apply eventually_startFilter.mpr
    refine ⟨timeOrigin, fun t ht x => by_contradiction fun m => ?_⟩
    have pos := (GenericLink.shell ((to_cone (u := u) r (x, t)).mp m)).1
    rw [unscaledCoords_eq] at pos
    exact ((clock_mono ht).trans_eq clock_origin).not_gt pos
  · apply eventually_endFilter.mpr
    obtain ⟨t, e⟩ : ∃ t, clock t = 3 := timeDiffeo.surjective _
    exact ⟨t, fun s hs x => h.terminalCone_eventually r hr _ _ (e ▸ clock_mono hs)⟩
  · obtain ⟨s, hs, i⟩ := GenericLink.compact_bound_cone u 0 3
    have k := (hs.image (unscaledCoords r).symm.continuous).image continuous_fst
    filter_upwards [k.compl_mem_cocompact, smallScale a] with x hx e t
    rcases lt_or_ge 3 (clock t) with p|p
    · rw [h.terminalCone_eventually r hr x t p]
      exact pullFrame_mono e
    · by_contra m
      apply hx
      refine ⟨(x, t), ⟨unscaledCoords r (x, t), i _ ((to_cone r _).mp m) ?_,
        (unscaledCoords r).symm_apply_apply _⟩, rfl⟩
      rw [unscaledCoords_eq]
      exact p

private lemma restrictedCone_eq (L) (x) : restrictedCone L x = cone L (ballInclusion x) :=
  congrFun (BallEvaluation.back_inc _) x

private lemma flared (L : FramedLink) (w : TangleCategory.Frame ballInterior) :
    BallEvaluation.ConicalNearBoundary L w ↔ w =ᶠ[cocompact ballInterior.X] restrictedCone L := by
  constructor
  · intro h
    let d : Set AmbientSpace := {y | BallEvaluation.extendByCone L w y ≠ cone L y}
    have sub : closure d ⊆ disk 4 := by
      intro z hz
      by_contra zn
      obtain ⟨y, e, m⟩ := mem_closure_iff_nhds.mp hz _ (h z zn)
      exact m e
    have k : IsCompact (closure d) :=
      (isCompact_closedBall (0 : AmbientSpace) 1).of_isClosed_subset isClosed_closure
        (sub.trans Metric.ball_subset_closedBall)
    have k' : IsCompact (ballInclusion ⁻¹' closure d) := by
      apply (show Topology.IsEmbedding ballInclusion from .subtypeVal).isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (show closure d ⊆ range ballInclusion from
        fun y hy => ⟨⟨y, sub hy⟩, rfl⟩)]
    filter_upwards [k'.compl_mem_cocompact] with x hx
    rw [restrictedCone_eq, ← BallEvaluation.tail_inc L w x]
    exact by_contradiction (fun m => hx (subset_closure (show ballInclusion x ∈ d from m)))
  · intro h z zn
    obtain ⟨s, k, i⟩ := mem_cocompact.mp h
    have e : z ∉ ballInclusion '' s := by rintro ⟨x,_,rfl⟩; exact zn x.prop
    filter_upwards
      [(k.image (show Continuous
            ballInclusion from continuous_subtype_val)).isClosed.isOpen_compl.mem_nhds e]
      with y hy
    by_cases m : y ∈ disk 4
    · let x : ballInterior.X := ⟨y, m⟩
      have kx : w x = restrictedCone L x := i (fun n => hy ⟨x, n, rfl⟩)
      exact (BallEvaluation.tail_inc L w x).trans (kx.trans (restrictedCone_eq ..))
    · rw [BallEvaluation.extendByCone, dite_eq_right m]

private lemma cocompact_back {A B : OpenManifold 4} (f : Diffeo A B)
    (w w' : TangleCategory.Frame B) :
    pullFrame A f w =ᶠ[cocompact A.X] pullFrame A f w' ↔ w =ᶠ[cocompact B.X] w' := by
  rw [← f.toHomeomorph.map_cocompact]
  exact (eventually_congr (.of_forall fun x => (localDiffeoAt_diffeo f x).cancel))

private lemma back_trans {A B C : OpenManifold 4} (f : Diffeo A B) (g : Diffeo B C)
    (w : TangleCategory.Frame C) :
    pullFrame A (f.trans g) w = pullFrame A f (pullFrame B g w) :=
  funext fun x => ((localDiffeoAt_diffeo f x).smoothAt.pullFrame_comp
      (localDiffeoAt_diffeo g _).smoothAt w).symm

variable (c : OpenUnit)

def unscaledDiffeo : Diffeo SmoothCylinder StateIso.Space.toOpenManifold :=
  (unscaledCoords r).trans coordinateDiffeo

def cylinderToEuclidean : Diffeo SmoothCylinder StateIso.Space.toOpenManifold :=
  (unscaledDiffeo r).trans (zoom c)

def scaledDiffeo : Diffeo SmoothCylinder MovieSpace :=
  (cylinderToEuclidean r c).trans coordinateDiffeo.symm

def cylinderToBall : OrientedDiffeo OrientedCylinder OrientedBall where
  diffeo := (cylinderToEuclidean r c).trans radialDiffeo.symm
  pos := ((unscaledCoords_pos r).comp (zoom_pos c)).comp
    (radialDiffeo_pos.inverse radialDiffeo.symm_apply_apply radialDiffeo.surjective)

lemma cylinderToEuclidean_scaledDiffeo (p : CylinderPoints) :
    cylinderToEuclidean r c p = euclideanEquiv (scaledDiffeo r c p) :=
  (coordinateDiffeo.apply_symm_apply _).symm

lemma cylinderToEuclidean_eq (p : CylinderPoints) :
    cylinderToEuclidean r c p = c.val • euclideanEquiv (unscaledCoords r p) := rfl

lemma scaledDiffeo_eq (p : CylinderPoints) :
    scaledDiffeo r c p = c.val • (unscaledCoords r p : SpaceTime) := by
  apply euclideanEquiv.injective
  rw [← cylinderToEuclidean_scaledDiffeo, cylinderToEuclidean_eq, map_smul]

lemma back_unscaledDiffeo (u : GenericLink) :
    pullFrame SmoothCylinder (unscaledDiffeo r) (cone (ConeMovie.boundaryLink u)) =
      terminalCone u r :=
  back_trans ..

lemma back_cylinderToBall (u : GenericLink) :
    pullFrame SmoothCylinder (cylinderToBall r c).diffeo (restrictedCone
        (ConeMovie.boundaryLink u)) = terminalCone u r := by
  change pullFrame SmoothCylinder (((unscaledDiffeo r).trans (zoom c)).trans radialDiffeo.symm) _ =
    _
  rw [← radialDiffeo_cone, back_trans, back_trans (unscaledDiffeo r)]
  change pullFrame SmoothCylinder (unscaledDiffeo r) (pullFrame StateIso.Space.toOpenManifold
      (zoom c)
    (send radialDiffeo (pullFrame ballInterior radialDiffeo _))) = _
  rw [send_return, zoom_cone, back_unscaledDiffeo]

variable {K : BallOperations}

lemma PresentsLink.spans (h : PresentsLink a u) (hr : SupportBound a r) :
    (cylinderToBall r c).RespectsRelations (Films K StateIso.emptyTangle a)
      (ballFillings K (ConeMovie.boundaryLink u)) := by
  intro s
  rw [surfaceMovie_iff, endCollars_iff (h.terminalCone_endCollars r hr),
    BallEvaluation.ballFillings_geo, and_comm (a := BallEvaluation.ConicalNearBoundary _ _), flared,
    (cylinderToBall r c).closed, ← cocompact_back (cylinderToBall r c).diffeo,
    (cylinderToBall r c).back_pushforwardDrawing, back_cylinderToBall]

def ConicalImage (u : GenericLink) (w : TangleCategory.Frame SmoothCylinder) (r c : OpenUnit) :=
  ConicalOutside (ConeMovie.boundaryLink u) (send (cylinderToEuclidean r c) w)

lemma PresentsLink.eventually_conicalImage (h : PresentsLink a u) (hr : SupportBound a r)
    (s : Films K StateIso.emptyTangle a) :
    ∀ᶠ c in atBot, ConicalImage u s.val.w r c := by
  have e :
      send (unscaledDiffeo r) s.val.w =ᶠ[cocompact AmbientSpace] cone
        (ConeMovie.boundaryLink u) := by
    rw [← cocompact_back (unscaledDiffeo r), return_send, back_unscaledDiffeo]
    exact (endCollars_iff (h.terminalCone_endCollars r hr)).mp (endCollars s)
  filter_upwards [conicalOutside e] with c hc
  rw [send_step] at hc
  exact hc

lemma ConicalImage.frame {s : TangleCategory.Filling K (fillingAmbient OrientedCylinder)}
    (h : ConicalImage u s.w r c)
    {D : BallOperation K (ConeMovie.boundaryLink u)} (e : TangleCategory.Represents D
        ((cylinderToBall r c).pushforwardDrawing s)) :
    (D.d.surface.frame : TangleCategory.Frame StateIso.Space.toOpenManifold) =
      send (cylinderToEuclidean r c) s.w :=
  ConicalOutside.frame h e (send_step (cylinderToEuclidean r c) radialDiffeo.symm _).symm

end

end OAI.Geometry.Skein.SignedDisk.StateIso
