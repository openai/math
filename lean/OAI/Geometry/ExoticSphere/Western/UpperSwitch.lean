import OAI.Geometry.ExoticSphere.Western.PairedSwitches

/-!
Angular coordinates identify the resolutions and framings of the upper crossing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Diagram

namespace UpperSwitch

variable (c : Bool)

def torusMap (u h : ℝ) : Torus :=
  (spin ((1-u)/2 + multiplicity c * h), spin h)

lemma torusMap_pos' :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.torusOrientation
    (fun p : Base => torusMap c p.1 p.2) := by
  rw [angles_tail, ← Manifold.Orientation.rightFirst_neg_left]
  apply Manifold.Orientation.positive_of
  rintro ⟨u, h⟩
  have neg :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg (fun u : ℝ => (1-u)/2 + multiplicity c * h) :=
    Manifold.Orientation.negative_real (by fun_prop) (fun _ => by simp; norm_num)
  have sx : SmoothAt floorPlane smoothCircle
      (fun p : Base => spin ((1-p.1)/2 + multiplicity c * p.2)) (u, h) :=
    let k := smoothAt_of_smooth (g := fun x => (1-x)/2) (by fun_prop)
    (((k _).comp smoothAt_fst).add
      ((smoothAt_const (B := R) (multiplicity c : ℝ)).mul smoothAt_snd)).wrap
  exact Manifold.Orientation.positiveAt_skew_left sx ((neg.comp spin_positive.neg).pointwise u)
    (spin_positive.pointwise h)

lemma torusMap_torusChart : TorusChart (torusMap c) (multiplicity c) 1 where
  pos := by
    have sw :=
      Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation
    rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_no] at sw
    · exact sw.comp (torusMap_pos' c)
    · simp
  inj := by
    rintro ⟨h, u⟩ ⟨hh, hu⟩ ⟨k, v⟩ ⟨hk, hv⟩ e
    change torusMap c u h = torusMap c v k at e
    obtain ⟨x, y⟩ := Prod.mk.inj e
    obtain rfl := eq_of_spin y (verticalRange_gap hh hk)
    have eq : (1-u)/2 + multiplicity c * h = (1-v)/2 + multiplicity c * h := by
      apply eq_of_spin x
      obtain ⟨l, r⟩ := abs_le.mp (margin_gap hu hv)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have : u = v := by linarith
    rw [this]
  affineFiber u := ⟨(1-u)/2, 0, fun _ => by simp [torusMap]⟩

/-! ## Q coordinates -/

def angularOffset (k : ℝ) := (endpoint c - 1) * (k/3)

lemma angularOffset_rule (k) : multiplicity c * angularOffset c k = -k/6 := by
  cases c <;> norm_num [multiplicity, angularOffset, endpoint] <;> ring

lemma angularOffset_smooth : ContDiff ℝ ∞ (angularOffset c) := by unfold angularOffset; fun_prop

lemma angularOffset_interpolate (a b t) :
    interpolate (angularOffset c a) (angularOffset c b) t = angularOffset c
      (interpolate a b t) := by
  unfold interpolate Diagram.mix angularOffset; ring

def torusPoint (a k : ℝ) : Torus := (spin (a/2-k/6), spin (angularOffset c k))

lemma torusMap_angularOffset (u k) : torusMap c u (angularOffset c k) = torusPoint c (1-u) k := by
  rw [torusMap, torusPoint, angularOffset_rule, neg_div, sub_eq_add_neg (_/2)]

lemma orbitAngle_torusPoint (a k s) :
    orbitAngle c (torusPoint c a k, s) = spin (a/2) := by
  rw [torusPoint, orbitAngle_at, angularOffset_rule]
  congr 1; ring

lemma torusPoint_period (a k) : torusPoint c (a+2) k = torusPoint c a k := by
  rw [torusPoint, show (a+2)/2-k/6 = (a/2-k/6)+1 by ring, spin_period]
  rfl

lemma torusPoint_add {a b k} (h : b = a+2) : torusPoint c a k = torusPoint c b k := by
  rw [h, torusPoint_period]

lemma torusPoint_zero : torusPoint c 0 0 = p₀ := by
  simp [torusPoint, p₀, angularOffset, Manifold.PlanarIsotopy.spin_zero]

lemma chord_torusPoint (x : ℝ) :
    chord c false 1 (1-x) 0 = torusPoint c (3*x) (3*x) := by
  change (spin (1-(1-x)+0), spin (endpoint c + (1-endpoint c)*(1-x))) = _
  rw [torusPoint,show endpoint c + (1-endpoint c)*(1-x) = angularOffset c (3*x)+1 by unfold angularOffset; ring,
    spin_period,show 1-(1-x)+0 = 3*x/2 - 3*x/6 by ring]

lemma torusPoint_three : torusPoint c 3 3 = p₁ c := by
  simpa only [mul_one, sub_self, chord10] using (chord_torusPoint c 1).symm

lemma fiberAngle_diag (a s) : fiberAngle c (torusPoint c a a, s) = 1 := by
  change spin (a/2-a/6) * spin (angularOffset c a) ^ (2*multiplicity c) = 1
  rw [spin_pow, ← Manifold.PlanarIsotopy.spin_add, Nat.cast_mul, mul_assoc, angularOffset_rule,
      Nat.cast_ofNat,
    show a/2-a/6 + 2*(-a/6) = 0 by ring,Manifold.PlanarIsotopy.spin_zero]

lemma smoothAt_torusPoint {a k : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hk : ContDiff ℝ ∞ k) (t) :
    SmoothAt R (smoothCircle.prod smoothCircle) (fun x => torusPoint c (a x) (k x)) t :=
  (smoothAt_of_smooth ((ha.div_const _).sub (hk.div_const _)) _).wrap.pair
    (smoothAt_of_smooth ((angularOffset_smooth c).comp hk) _).wrap

lemma angularOffset_mem {k} (lo : 0 ≤ k) (hi : k ≤ 3) : angularOffset c k ∈ verticalRange.op := by
  cases c <;> constructor <;> norm_num [angularOffset, endpoint, verticalRange] <;> linarith

def upperCrossing : Crossing where
  center := 5/8
  halfWidth := 1/32
  transitionWidth := stepRadius
  deep := le_rfl
  wide := by norm_num [stepRadius]
  pos := true
  heightA := angularOffset c 1
  heightB := angularOffset c 2
  heightC := angularOffset c 0
  heightD := angularOffset c 3
  heightAC := interpolate (angularOffset c 1) (angularOffset c 0)
  heightBD := interpolate (angularOffset c 2) (angularOffset c 3)
  valid_heightAC := by apply interpolate_height <;> apply angularOffset_mem <;> norm_num
  valid_heightBD := by apply interpolate_height <;> apply angularOffset_mem <;> norm_num
  heightAC_zero := interpolate0 ..
  heightAC_one := interpolate1 ..
  heightBD_zero := interpolate0 ..
  heightBD_one := interpolate1 ..
  «over» := by cases c <;> norm_num [interpolate,angularOffset,endpoint,Diagram.mix]
  transition := smoothStep
  monotoneTransition := smoothStep_monotoneTransition
  tails := smoothStep_tails
  torusMap := torusMap c

lemma fits : (upperCrossing c).CompatibleFrame (upperFraming c) := by
  apply TorusChart.fits (torusMap_torusChart c)
  · change Icc (5/8 - 1/32) (5/8 + 1/32) ⊆ _
    exact Icc_subset_Icc (by norm_num) (by norm_num)
  intro p hp
  have h : 5/8-1/32 ≤ p.2 := hp.1
  rw [upperFraming, ite_eq_left (by linarith)]
  simp [chartVertical, ThroughLinks.vertical]

def inner (t : ℝ) := torusPoint c (smoothStep t) (2-smoothStep t)

def outer (t : ℝ) := torusPoint c (smoothStep t) (3*smoothStep t)

lemma crossing (s v) (hv : v = smoothStep (s-5/8)) :
    (upperCrossing c).heightSlices 1 s =
      {torusPoint c (1-v) (1-v), torusPoint c (2+v) (2+v)} := by
  rw [(upperCrossing c).heightSlices_cross]
  dsimp only [upperCrossing]
  rw [← hv, angularOffset_interpolate, angularOffset_interpolate, torusMap_angularOffset,
      torusMap_angularOffset, sub_sub_cancel,
    show interpolate 1 0 v = 1-v by unfold interpolate Diagram.mix; ring,
    show interpolate 2 3 v = 2+v by unfold interpolate Diagram.mix; ring]
  rw [torusPoint_add c (show 2+v = v+2 by ring)]

lemma through (s v) (hv : v = smoothStep (s-5/8)) :
    (upperCrossing c).heightSlices 0 s =
      {torusPoint c 0 (2-2*v), torusPoint c (-1) (1+2*v)} := by
  change (upperCrossing c).heightSlices (smoothingIndex (upperCrossing c).pos) s = _
  rw [(upperCrossing c).heightSlices_through]
  dsimp only [upperCrossing]
  rw [← hv, angularOffset_interpolate, angularOffset_interpolate, torusMap_angularOffset,
      torusMap_angularOffset, sub_zero, sub_self,
    show interpolate 1 3 v = 1+2*v by unfold interpolate Diagram.mix; ring,
    show interpolate 2 0 v = 2-2*v by unfold interpolate Diagram.mix; ring,
    torusPoint_add c (show (1:ℝ) = -1+2 by norm_num),pair_comm]

lemma switched (s) :
    (upperCrossing c).heightSlices 2 s =
      capSlices (5/8) (-1) (inner c) s ∪ capSlices (5/8) 1 (outer c) s := by
  change (upperCrossing c).heightSlices (smoothingIndex (!(upperCrossing c).pos)) s = _
  rw [(upperCrossing c).heightSlices_switch, ← capSlices_rev _ _ (inner c),
      ← capSlices_rev _ _ (outer c)]
  dsimp only [upperCrossing]
  apply congrArg₂ (· ∪ ·)
  · apply capSlices_congr
    intro t _
    rw [angularOffset_interpolate, torusMap_angularOffset, inner, smoothStep_neg]
    congr 1
    unfold interpolate Diagram.mix
    ring
  · apply capSlices_congr
    intro t _
    rw [angularOffset_interpolate, torusMap_angularOffset, outer, smoothStep_neg]
    congr 1
    unfold interpolate Diagram.mix
    ring

def bridge (t : ℝ) := torusPoint c (1+smoothStep t) (1+smoothStep t)

def upperSlices (i : Fin 3) :=
  spliceAt (9/16) (capSlices (1/2) 1 (bridge c)) ((upperCrossing c).heightSlices i)

def diagonal (t : ℝ) := torusPoint c (3*wideStep t) (3*wideStep t)

def singleParameter (t : ℝ) := 2-smoothStep t + 2*(smoothStep (t-1/8) - smoothStep (-t-1/8))

def single (t : ℝ) := torusPoint c (-smoothStep t) (singleParameter t)

lemma diagonal_upperArc (t) : diagonal c t = upperArc c false (-t) := by
  change _ = chord c false 1 (wideStep (-t)) 0
  rw [wideStep_neg, chord_torusPoint]
  rfl

variable {t s : ℝ}

lemma near_bound (hs : s ≤ 9/16) (e : capHeight (1/2) 1 t = s) : |t| ≤ 1/16 := by
  rw [← roundedAbs_le (by norm_num [stepRadius])]
  unfold capHeight at e
  linarith

lemma near_diag (ht : |t| ≤ 1/16) : diagonal c t = bridge c t := by
  rw [diagonal, bridge, wideStep_mid ht, show 3*((smoothStep t+1)/3) = 1+smoothStep t by ring]

lemma near_single (ht : |t| ≤ 1/16) : single c t = bridge c (-t) := by
  obtain ⟨l, r⟩ := abs_le.mp ht
  have h : t-1/8 ≤ -stepRadius := by unfold stepRadius; linarith
  have h' : -t-1/8 ≤ -stepRadius := by unfold stepRadius; linarith
  rw [single, singleParameter, bridge, smoothStep_left h, smoothStep_left h', smoothStep_neg,
    show 2-smoothStep t + 2*(0-0) = 1+(1-smoothStep t) by ring]
  exact torusPoint_add c (by ring)

lemma far_diag (ht : 1/16 ≤ t) :
    3*wideStep t = 2+smoothStep (t-1/8) := by
  have h : stepRadius ≤ t := by unfold stepRadius; linarith
  rw [wideStep, smoothStep_right h, smoothStep_right (show stepRadius ≤ t+1/8 by linarith)]
  ring

lemma far_diag_neg (ht : 1/16 ≤ t) :
    3*wideStep (-t) = 1-smoothStep (t-1/8) := by
  rw [wideStep_neg, mul_sub, far_diag ht]; ring

lemma far_singleParameter (ht : 1/16 ≤ t) :
    singleParameter t = 1+2*smoothStep (t-1/8) := by
  have h : stepRadius ≤ t := by unfold stepRadius; linarith
  rw [singleParameter, smoothStep_right h, smoothStep_left (show -t-1/8 ≤ -stepRadius by linarith)]
  ring

lemma far_singleParameter_neg (ht : 1/16 ≤ t) :
    singleParameter (-t) = 2-2*smoothStep (t-1/8) := by
  have h : stepRadius ≤ t := by unfold stepRadius; linarith
  rw [singleParameter, neg_neg, smoothStep_left (neg_le_neg h), smoothStep_left
      (show -t-1/8 ≤ -stepRadius by linarith)]
  ring

lemma far_single (ht : 1/16 ≤ t) :
    single c t = torusPoint c (-1) (1 + 2 * smoothStep (t-1/8)) := by
  rw [single, smoothStep_right (by unfold stepRadius; linarith), far_singleParameter ht]

lemma far_single_neg (ht : 1/16 ≤ t) :
    single c (-t) = torusPoint c 0 (2 - 2 * smoothStep (t-1/8)) := by
  rw [single, smoothStep_left (by unfold stepRadius; linarith), neg_zero, far_singleParameter_neg ht]

lemma upperSlices_crossing_diag : upperSlices c 1 = capSlices (1/2) 1 (diagonal c) := by
  funext s
  unfold upperSlices spliceAt
  split
  next hs =>
    exact capSlices_congr (fun _ e => (near_diag c (near_bound hs e)).symm)
  next hs =>
    have ht : 1/16 ≤ s-1/2 := by linarith
    rw [capSlices_outer sign_one (show stepRadius ≤ s-1/2 by unfold stepRadius; linarith) (by ring),
      diagonal, far_diag_neg ht, diagonal, far_diag ht]
    exact crossing c _ _ (by rw [show s-1/2-1/8 = s-5/8 by ring])

lemma upperSlices_crossing : upperSlices c 1 = capSlices (1/2) 1 (upperArc c false) := by
  rw [upperSlices_crossing_diag, show diagonal c = _ from funext (diagonal_upperArc c),
      capSlices_rev]

lemma upperSlices_through : upperSlices c 0 = capSlices (1/2) 1 (single c) := by
  funext s
  unfold upperSlices spliceAt
  split
  next hs =>
    rw [← capSlices_rev _ _ (bridge c)]
    exact capSlices_congr (fun _ e => (near_single c (near_bound hs e)).symm)
  next hs =>
    have ht : 1/16 ≤ s-1/2 := by linarith
    rw [capSlices_outer sign_one (show stepRadius ≤ s-1/2 by unfold stepRadius; linarith) (by ring),
      far_single_neg c ht, far_single c ht]
    exact UpperSwitch.through c _ _ (by rw [show s-1/2-1/8 = s-5/8 by ring])

def upperCaps := pairedCaps (1/2) (9/16) (5/8) (bridge c) (inner c)

lemma upperSlices_switched :
    upperSlices c 2 = unionSlices (capSlices (5/8) 1 (outer c)) (upperCaps c) := by
  funext s
  unfold upperSlices unionSlices upperCaps pairedCaps spliceAt
  split
  next hs =>
    rw [capSlices_plus_empty (show s ≤ 5/8 by linarith), empty_union]
  next => rw [switched, union_comm]

/-! ## Sweeps for Q -/

lemma sweep_bridge :
    AngularArc (orbitAngle c) (bridge c) (torusPoint c 1 1) (torusPoint c 2 2)
      (1/2) stepRadius where
  smoothAt _ := smoothAt_torusPoint c (contDiff_const.add smoothStep_smooth) (contDiff_const.add smoothStep_smooth) _
  deep := le_rfl
  tails := by
    have h := smoothStep_tails.map (fun x => torusPoint c (1+x) (1+x))
    norm_num at h
    exact h
  ne := by norm_num
  short := by norm_num
  phase := by
    refine ⟨1/2, fun t s => ?_⟩
    rw [bridge, orbitAngle_torusPoint]
    congr 1; ring

lemma sweep_inner :
    AngularArc (orbitAngle c) (inner c) (torusPoint c 2 2) (torusPoint c 1 1) (1/2) stepRadius where
  smoothAt _ := smoothAt_torusPoint c smoothStep_smooth (contDiff_const.sub smoothStep_smooth) _
  deep := le_rfl
  tails := by
    have h := smoothStep_tails.map (fun x => torusPoint c x (2-x))
    norm_num at h
    rw [torusPoint_add c (show (2 : ℝ) = 0+2 by norm_num)] at h
    exact h
  ne := by norm_num
  short := by norm_num
  phase := by
    refine ⟨0, fun t s => ?_⟩
    rw [inner, orbitAngle_torusPoint]
    congr 1; ring

lemma upperCaps_intermediateCircle :
    IntermediateCircle (orbitAngle c) (upperCaps c) (1/2) (5/8) := by
  apply (sweep_bridge c).intermediateCircle (sweep_inner c) (w := 1/16) <;> norm_num [stepRadius]

lemma sweep_outer :
    AngularArc (orbitAngle c) (outer c) p₀ (p₁ c) (1/2) stepRadius where
  smoothAt _ := smoothAt_torusPoint c smoothStep_smooth (contDiff_const.mul smoothStep_smooth) _
  deep := le_rfl
  tails := by
    have h := smoothStep_tails.map (fun x => torusPoint c x (3*x))
    rw [mul_zero, mul_one, torusPoint_zero, torusPoint_add c (show (3 : ℝ) = 1+2 by norm_num),
        torusPoint_three] at h
    exact h
  ne := by norm_num
  short := by norm_num
  phase := by
    refine ⟨0, fun t s => ?_⟩
    rw [outer, orbitAngle_torusPoint]
    congr 1; ring

lemma singleParameter_smooth : ContDiff ℝ ∞ singleParameter :=
  (contDiff_const.sub smoothStep_smooth).add (contDiff_const.mul
    ((smoothStep_smooth.comp (by fun_prop)).sub (smoothStep_smooth.comp (by fun_prop))))

lemma singleParameter_tails : Tails singleParameter reach 0 3 := by
  constructor
  · intro t ht
    have h : 1/16 ≤ -t := by unfold reach stepRadius at ht; linarith
    rw [← neg_neg t, far_singleParameter_neg h, smoothStep_right (by unfold reach at ht; linarith)]
    norm_num
  · intro t ht
    rw [far_singleParameter (by unfold reach stepRadius at ht; linarith), smoothStep_right (by unfold reach at ht; linarith)]
    norm_num

lemma sweep_single :
    AngularArc (orbitAngle c) (single c) p₀ (p₁ c) (-1/2) reach where
  smoothAt _ := smoothAt_torusPoint c smoothStep_smooth.neg singleParameter_smooth _
  deep := reach_deep
  tails := by
    constructor
    · intro t ht
      rw [single, (smoothStep_tails.mono reach_deep).left t ht, singleParameter_tails.left t ht,
          neg_zero, torusPoint_zero]
    · intro t ht
      rw [single, (smoothStep_tails.mono reach_deep).right t ht, singleParameter_tails.right t ht,
        torusPoint_add c (show (1 : ℝ) = -1+2 by norm_num), torusPoint_add c (show (3 : ℝ) = 1+2 by norm_num),
        torusPoint_three]
  ne := by norm_num
  short := by norm_num
  phase := by
    refine ⟨0, fun t s => ?_⟩
    rw [single, orbitAngle_torusPoint]
    congr 1; ring

lemma sweep_single_x {w} (h : reach ≤ w) (z e) :
    AngularChange (xProj ∘ trim z e (single c) w) (-1) := by
  apply angularChange_trim (fun t => -smoothStep t / 2 - singleParameter t / 6)
  · exact (smoothStep_smooth.continuous.neg.div_const _).sub
      (singleParameter_smooth.continuous.div_const _)
  · intros; rfl
  · rw [smoothStep_right (reach_deep.trans h), smoothStep_left (neg_le_neg (reach_deep.trans h)),
      singleParameter_tails.right w h, singleParameter_tails.left _ (neg_le_neg h)]
    norm_num

variable {c} {T : HeightSlices} {b : CappedSide c (-1) yProj}

lemma highResolution_switch (h : CapLayer b T (1/2)) :
    HighResolutionView c (trace (unionSlices T (upperSlices c 2))) := by
  obtain ⟨q, d, e, f, -⟩ := (sweep_outer c).capLayer (z := 5/8) (w := 3/8) sign_one
    (by norm_num) (by norm_num [stepRadius]) (by norm_num)
  obtain ⟨q', d', k⟩ := d.extend e (upperCaps_intermediateCircle c) (.inl ⟨rfl, rfl, rfl⟩)
  rw [← k] at f
  rw [upperSlices_switched]
  exact ⟨h.split d' (by norm_num), rfl, .inl f⟩

lemma highResolution_single (h : CapLayer b T (1/2)) :
    HighResolutionView c (trace (unionSlices T (upperSlices c 0))) := by
  have width : reach < 1/2 := by norm_num [reach,stepRadius]
  obtain ⟨q, d, e, f, k⟩ := (sweep_single c).capLayer (z := 1/2) sign_one (by norm_num)
    width (by norm_num)
  have x := sweep_single_x c width.le (1/2) 1
  rw [← k] at x
  rw [upperSlices_through]
  exact ⟨h.split d (by norm_num), rfl, .inr ⟨f, x, e⟩⟩

lemma upperSwitch_stroke (h : CapLayer b T (1/2)) :
    SkeinTriple (upperFraming c) (fun i => trace (unionSlices T (upperSlices c i))) := by
  apply Crossing.LocalModel.stroke (T := fun i => unionSlices T (upperSlices c i)) _ (fits c)
  intro s
  unfold unionSlices upperSlices spliceAt
  dsimp only
  split
  next hs =>
    right
    refine ⟨?_, fun _ => rfl⟩
    change 1/32 < |s-5/8|
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  next hs =>
    left
    intro i
    rw [h.empty_left (by linarith), empty_union]

lemma upperSwitch_flat (h : CapLayer b T (1/2)) :
    SeparatedHighStrands c (trace (unionSlices T (upperSlices c 1))) := by
  rw [upperSlices_crossing_diag]
  constructor
  · rintro ⟨p,s⟩ (k|k)
    · have := h.span (p, s) k
      dsimp at this ⊢
      linarith
    · exact (capSlices_plus k).ne'
  · rintro ⟨p,s⟩ (k|k) l
    · have := h.span (p, s) k
      linarith
    · change p ∈ capSlices (1/2) 1 (diagonal c) s at k
      obtain ⟨t, _, rfl⟩ := k
      exact fiberAngle_diag ..

end UpperSwitch
end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
