module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LegSpec
import OAI.MathematicalPhysics.NewtonianGravity.GeographicPrimitive
import OAI.MathematicalPhysics.NewtonianGravity.Two.Cartan
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

namespace OAI.MathematicalPhysics.NewtonianGravity

noncomputable section

open OAI.MathematicalPhysics.NewtonianGravity in
local instance : FastBox (Center 3) := {}

namespace Two.Turn.Space

open Triple Euler Geographic ContinuousLinearMap
open scoped Real RealInnerProductSpace FastNormed FastBox

variable (m : Wedge)

/-! ### Label algebra -/

lemma push_pull (v) : push m (pull m v) = v := by
  rw [pull_apply, push_apply]
  vector [Real.sin_sq_add_cos_sq (m.theta .B)]

lemma pull_push (v) : pull m (push m v) = v := by
  rw [push_apply, pull_apply]
  vector [Real.sin_sq_add_cos_sq (m.theta .B)]

lemma map_push (f) (v) : mapQ f (push m v) = push m (mapQ f v) := by
  simp only [push_apply, mapQ_apply, map_sub, map_add, map_smul]

lemma map_pull (f) (v) : mapQ f (pull m v) = pull m (mapQ f v) := by
  simp only [pull_apply, mapQ_apply, map_sub, map_add, map_smul]

lemma pairing_push (v z) : pairing 3 v (push m z) = pairing 3 (pull m v) z := by
  rw [push_apply, pull_apply, pairing_apply, pairing_apply]
  vector

lemma pairing_push_push (v z) : pairing 3 (push m v) (push m z) = pairing 3 v z := by
  rw [pairing_push, pull_push]

lemma J_push (v z) : J (push m v, push m z) = J (v, z) := by
  rw [push_apply, push_apply]
  unfold J
  vector [Real.sin_sq_add_cos_sq (m.theta .B)]

lemma push_plane (i) (v) : push m (mapQ i (cartQ v)) = mapQ i (m.frame.push v) := by
  let c := Real.cos (m.theta .B)
  let s := Real.sin (m.theta .B)
  have hv : v.1 • m.frame.e + v.2 • m.frame.f =
      (c • v.1 - s • v.2, s • v.1 + c • v.2) := by
    simp only [Wedge.frame, Prod.smul_mk, smul_eq_mul]
    dsimp only [c, s]
    vector
  rw [PFrame.push_apply, hv, push_apply]
  simp only [mapQ_apply, cartQ_apply, map_sub, map_smul, map_add, c, s]

lemma pull_plane (i) (v) : pull m (mapQ i v) = mapQ i (cartQ (m.frame.pull v)) := by
  let c := Real.cos (m.theta .B)
  let s := Real.sin (m.theta .B)
  obtain ⟨z, rfl⟩ := cartQ.surjective v
  have hv : (herm m.frame.e z, herm m.frame.f z) =
      (c • z.1 + s • z.2, c • z.2 - s • z.1) := by
    dsimp only [Wedge.frame, herm, c, s]
    vector
  rw [PFrame.pull_apply, ContinuousLinearEquiv.symm_apply_apply, hv, pull_apply]
  simp only [mapQ_apply, cartQ_apply, map_sub, map_smul, map_add, c, s]

/-! ### Constraints -/

def raw (s : Side) (ρ h : ℝ) (z : FullPort) : Pt 3 :=
  (shape m z, push m (vel m s ρ h z, p z.2))

lemma body_eq (s ρ h z) :
    body m s ρ h z = (dilation ρ).pt (raw m s ρ h z) := by
  rw [Scale.pt_apply, dilation_pos, dilation_vel]
  rfl

variable {m} (hm : m.Pos) (s : Side)

include hm in
lemma slice_ord (ρ h z) : slice m s ρ h z = Split.A.ord m (cut m s ρ h z) :=
  (Split.ord_A hm _).symm

namespace On

variable {ρ h : ℝ} {z : FullPort} (hz : On m ρ h z)
include hz

lemma cut_dom : cut m s ρ h z ∈ Split.A.dom m := by
  have h0 := Split.A.pt_mem_dom m (pos_dilation hz.pos) (z := raw m s ρ h z)
  rw [dilation_mass, one_smul] at h0
  rw [cut, Split.A.mapPt_mem_dom _ (isRot_attFrame (Or.inr rfl) _).norm_map,
    body_eq, h0]
  exact hz.dom

lemma H_raw : Split.A.H m (raw m s ρ h z) = h * ρ ^ 2 := by
  have hv : ‖vel m s ρ h z‖ ^ 2 = rad m ρ h z + ‖tang ρ z‖ ^ 2 := by
    have hs (t : ℝ) : (s.time t) ^ 2 = t ^ 2 := by cases s <;> simp
    rw [vel, norm_add_sq_real, real_inner_smul_left, tang, inner_self_spin,
      mul_zero, mul_zero, add_zero, norm_smul, norm_axis (by decide), mul_one,
      Real.norm_eq_abs, sq_abs, hs, Real.sq_sqrt hz.rad_pos.le]
  rw [Split.H, raw, K_eq, pairing_push_push, pairing_apply]
  dsimp only
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv, rad]
  vector

lemma H_cut : Split.A.H m (cut m s ρ h z) = h := by
  have h0 := Split.A.H_pt m (pos_dilation hz.pos) (raw m s ρ h z)
  rw [dilation_mass, one_smul] at h0
  rw [cut, Split.A.H_mapPt _ (isRot_attFrame (Or.inr rfl) _).norm_map, body_eq,
    h0, hz.H_raw, dilation_energy]
  vector [hz.pos]

lemma J_raw : J (raw m s ρ h z) = bodyJ ρ z := by
  -- No axial momentum is left for X; it's all carried by Y.
  have hp : ⟪wedge (w z.2) (p z.2), front 3⟫ = Center.area 3 z.2.1 := by
    rw [front_three, inner_axis_right (by decide : 0 < 3)]
    change wedge (w z.2) (p z.2) 0 = _
    rw [wedge_three_zero, w_one, w_two, p_one, p_two, Center.area_three]
  have ha : ⟪axis 3 0, bodyJ ρ z - wedge (w z.2) (p z.2)⟫ = 0 := by
    rw [real_inner_comm, ← front_three, inner_sub_left, hp, bodyJ, real_inner_smul_left,
      inner_attBodyJ_front, inv_mul_cancel_left₀ hz.pos.ne', sub_self]
  rw [raw, shape, J_push, J]
  dsimp only
  rw [vel, map_add, map_smul, wedge_self, smul_zero, zero_add, tang,
    spin_three, wedge_wedge', real_inner_self_eq_norm_sq, norm_axis (by decide),
    one_pow, one_smul, ha, zero_smul, sub_zero, sub_add_cancel]

lemma J_body :
    J (body m s ρ h z) = attBodyJ z.1 (ρ * Center.area 3 z.2.1) := by
  rw [body_eq, Scale.J_pt (pos_dilation hz.pos), dilation_action, hz.J_raw,
    bodyJ, smul_inv_smul₀ hz.pos.ne']

include hm

lemma mom : regJ (slice m s ρ h z) = FullPort.mom ρ z := by
  rw [slice_ord hm, Split.regJ_ord _ hm (hz.cut_dom s), cut, J_mapPt, hz.J_body]
  rfl

lemma ordinary : (slice m s ρ h z).Ordinary := by
  rw [slice_ord hm, Split.ordinary_ord _ hm]
  exact hz.cut_dom s

lemma read : (slice m s ρ h z).read none = cut m s ρ h z := by
  rw [slice_ord hm, Split.read_ord _ hm (hz.cut_dom s), Split.change_self _ hm]

end On

/-! ### Yaw -/

section
variable (m) (θ : ℝ)

lemma yaw_fst (z) :
    (FullPort.yaw θ z).1 = Center.pack 3 ((θ, 0), 0) + z.1 :=
  add_comm z.1 _

lemma yaw_snd (z) : (FullPort.yaw θ z).2 = z.2 := add_zero z.2

lemma shape_yaw (z) : shape m (FullPort.yaw θ z) = shape m z := by
  rw [shape, yaw_snd, shape]

lemma tang_yaw (ρ z) : tang ρ (FullPort.yaw θ z) = tang ρ z := by
  unfold tang bodyJ
  rw [yaw_snd, yaw_fst, attBodyJ_shift (Or.inr rfl)]

lemma rad_yaw (ρ h z) : rad m ρ h (FullPort.yaw θ z) = rad m ρ h z := by
  rw [rad, shape_yaw, tang_yaw, yaw_snd, rad]

variable {m} in
lemma On.yaw {ρ h z} (hz : On m ρ h z) : On m ρ h (FullPort.yaw θ z) := by
  refine ⟨hz.pos, ?_, ?_, ?_⟩
  · change |z.1.2.1 + 0| < _
    rw [add_zero]
    exact hz.latitude
  · rw [shape_yaw]
    exact hz.dom
  · rw [rad_yaw]
    exact hz.rad_pos

lemma cut_yaw (ρ h z) :
    cut m s ρ h (FullPort.yaw θ z) = mapPt (azimuth 3 θ) (cut m s ρ h z) := by
  rw [cut, yaw_fst, attFrame_shift (Or.inr rfl), body, shape_yaw, vel,
    rad_yaw, tang_yaw, yaw_snd, cut, mapPt_mapPt]
  rfl

variable {m}

include hm in
lemma slice_yaw (ρ h z) :
    slice m s ρ h (FullPort.yaw θ z) = mapR (azimuth 3 θ) (slice m s ρ h z) := by
  rw [slice_ord hm, slice_ord hm, cut_yaw,
    Split.mapR_ord _ hm (isRot_azimuth (Or.inr rfl) _).norm_map]

end

/-! ### Reflections -/

include hm in
lemma slice_reflect (ρ h) {z z' : FullPort} {R : V 3 →L[ℝ] V 3}
    (hR : IsOrth R)
    (ha : R (axis 3 0) = axis 3 0)
    (hf : attFrame z'.1 * R = R * attFrame z.1)
    (hj : bodyJ ρ z' = wedgeMap R (bodyJ ρ z))
    (hw : w z'.2 = R (w z.2))
    (hp : p z'.2 = R (p z.2)) :
    slice m s ρ h z' = mapR R (slice m s ρ h z) := by
  have ht : tang ρ z' = R (tang ρ z) := by
    unfold tang
    rw [hj, hw, hp, ← wedgeMap_wedge, ← map_sub, ← hR.spin_wedgeMap, ha]
  have hq : shape m z' = mapQ R (shape m z) := by
    unfold shape
    rw [map_push, mapQ_apply, hw]
    dsimp only
    rw [ha]
  have hr : rad m ρ h z' = rad m ρ h z := by
    rw [rad, hq, Split.U_mapQ _ _ hR.norm_map, ht, hp, hR.norm_map, hR.norm_map, rad]
  have hv : vel m s ρ h z' = R (vel m s ρ h z) := by
    unfold vel
    rw [hr, ht, map_add, map_smul, ha]
  have hb : body m s ρ h z' = mapPt R (body m s ρ h z) := by
    simp only [body, mapPt_apply, map_smul, map_push, hq, hv, hp]
    rfl
  change (attFrame z'.1).comp R = R.comp (attFrame z.1) at hf
  rw [slice_ord hm, slice_ord hm, Split.mapR_ord _ hm hR.norm_map,
    cut, hb, mapPt_mapPt, cut, mapPt_mapPt, hf]

lemma ext3 {x y : V 3}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

include hm in
lemma slice_meridian (ρ h z) :
    slice m s ρ h (FullPort.meridian z) = mapR (flipAxis 3 1) (slice m s ρ h z) := by
  change slice m s ρ h ((Center.meridian 3) z.1, (Center.meridian 3) z.2.1, z.2.2) = _
  refine slice_reflect hm s ρ h (isOrth_flipAxis _ _) (by simp) (attFrame_meridian z.1) ?_ ?_ ?_
  · simp only [bodyJ, Center.area_meridian, mul_neg, attBodyJ_meridian, map_smul]
  all_goals apply ext3 <;> simp [Center.meridian_three]

include hm in
lemma slice_equator (ρ h z) :
    slice m s ρ h (FullPort.equator z) = mapR (flipAxis 3 2) (slice m s ρ h z) := by
  change slice m s ρ h ((Center.equator 3) z.1, (Center.equator 3) z.2.1, z.2.2) = _
  refine slice_reflect hm s ρ h (isOrth_flipAxis _ _) (by simp) (attFrame_equator z.1) ?_ ?_ ?_
  · simp only [bodyJ, Center.area_equator, mul_neg, attBodyJ_equator, map_smul]
  all_goals apply ext3 <;> simp [Center.equator_three]

/-! ### Compatibility with planar cuts -/

section
variable (m) (ρ h j : ℝ) (z : W)

lemma w_plane :
    w (FullPort.plane (j, z)).2 = planeIncl (cart z.w) := by
  change w (Center.incl z.1, z.2) = _
  apply ext3 <;> simp [Center.incl_apply, W.w]

lemma p_plane :
    p (FullPort.plane (j, z)).2 = planeIncl (cart z.p) := by
  change p (Center.incl z.1, z.2) = _
  apply ext3 <;> simp [Center.incl_apply, W.p]

lemma cart_plane (v) :
    planeIncl (cart v) = v.re • axis 3 0 + v.im • axis 3 1 := by
  apply ext3 <;> simp [axis_apply]

lemma frame_plane : attFrame (FullPort.plane (j, z)).1 = 1 := by
  change attFrame (Center.incl (0, j)) = _
  rw [attFrame_incl, azimuth_zero]

lemma bodyJ_plane : bodyJ ρ (FullPort.plane (j, z)) = (j / ρ) • north 3 := by
  change ρ⁻¹ • attBodyJ (Center.incl (0, j)) (ρ * Center.area 3 (Center.incl z.1)) = _
  rw [Center.area_incl, mul_zero, attBodyJ_incl, smul_smul, div_eq_inv_mul]

lemma tang_plane :
    tang ρ (FullPort.plane (j, z)) = PFrame.spin (j / ρ) z • axis 3 1 := by
  rw [tang, bodyJ_plane, w_plane, p_plane, wedge_planeIncl, wedge_two,
    cart_zero, cart_one, cart_zero, cart_one]
  rw [← sub_smul, spin_three, map_smul, smul_apply, north_three, cross_axis_20]
  unfold PFrame.spin
  vector

lemma shape_plane :
    shape m (FullPort.plane (j, z)) = mapQ planeIncl (m.frame.push (1, z.w)) := by
  rw [shape, w_plane, ← push_plane, mapQ_apply, cartQ_apply]
  simp only [cart_plane 1, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]

lemma rad_plane :
    rad m ρ h (FullPort.plane (j, z)) = m.frame.rad (h * ρ ^ 2) (j / ρ) z := by
  rw [rad, shape_plane, Split.U_mapQ _ _ norm_planeIncl, p_plane, norm_planeIncl,
    LinearIsometryEquiv.norm_map, tang_plane, norm_smul, norm_axis (by decide),
    mul_one, Real.norm_eq_abs, sq_abs]
  rfl

lemma on_plane :
    On m ρ h (FullPort.plane (j, z)) ↔ m.frame.On ρ h j z := by
  have hd : shape m (FullPort.plane (j, z)) ∈ Split.A.domQ m ↔
      m.frame.push (1, z.w) ∈ Split.A.domQ m := by
    rw [shape_plane, Split.mapQ_mem_domQ _ _ norm_planeIncl]
  constructor
  · intro hz
    refine ⟨hz.pos, hd.mp hz.dom, ?_⟩
    rw [← rad_plane]
    exact hz.rad_pos
  · intro hz
    refine ⟨hz.pos, ?_, hd.mpr hz.dom, ?_⟩
    · change |(0 : ℝ)| < _
      rw [abs_zero]
      exact Real.pi_div_two_pos
    · rw [rad_plane]
      exact hz.rad

lemma vel_plane :
    vel m s ρ h (FullPort.plane (j, z)) =
      planeIncl (cart (m.frame.vel s (h * ρ ^ 2) (j / ρ) z)) := by
  rw [vel, rad_plane, tang_plane, cart_plane]
  rfl

lemma cut_plane :
    cut m s ρ h (FullPort.plane (j, z)) = mapPt planeIncl (m.frame.cut s ρ h j z) := by
  have hid (v : Pt 3) : mapPt 1 v = v := rfl
  rw [cut, frame_plane, hid, body, shape_plane, vel_plane, p_plane, PFrame.cut, mapPt_apply]
  simp only [map_smul, ← push_plane, cartQ_apply]
  rfl

variable {m}

include hm in
lemma slice_plane :
    slice m s ρ h (FullPort.plane (j, z)) =
      mapR planeIncl (m.frame.slice s ρ h (j, z)) := by
  rw [slice_ord hm, cut_plane, ← Split.mapR_ord _ hm norm_planeIncl, Split.ord_A hm]
  rfl

end

/-! ### Dilation -/

section
variable (m) {σ : ℝ} (hσ : 0 < σ)

/-- Same attitude, momenta in physical units scaled by σ. -/
def dilate (σ : ℝ) (z : FullPort) : FullPort :=
  (Center.scaleP 3 σ z.1, z.2)

include hσ

lemma red_eq_dilate (ρ j z) :
    FullPort.red (σ * ρ) (σ * j, z) = dilate σ (FullPort.red ρ (j, z)) := by
  simp only [dilate, FullPort.red, mul_assoc, scaleP_reducedAtt (Or.inr rfl) hσ.ne']

lemma tang_dilate (ρ z) : tang (σ * ρ) (dilate σ z) = tang ρ z := by
  simp only [tang, dilate, bodyJ, mul_assoc, attBodyJ_scaleP]
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ hσ.ne']

lemma rad_dilate (ρ h z) :
    rad m (σ * ρ) h (dilate σ z) = rad m ρ (h * σ ^ 2) z := by
  rw [rad, tang_dilate hσ, mul_pow, ← mul_assoc]
  rfl

variable {m} in
lemma on_scale {ρ h j z}
    (hz : On m ρ (h * σ ^ 2) (FullPort.red ρ (j, z))) :
    On m (σ * ρ) h (FullPort.red (σ * ρ) (σ * j, z)) := by
  rw [red_eq_dilate hσ]
  refine ⟨mul_pos hσ hz.pos, hz.latitude, hz.dom, ?_⟩
  rw [rad_dilate _ hσ]
  exact hz.rad_pos

lemma cut_dilate (ρ h z) :
    cut m s (σ * ρ) h (dilate σ z) =
      (dilation σ).pt (cut m s ρ (h * σ ^ 2) z) := by
  have hv : vel m s (σ * ρ) h (dilate σ z) = vel m s ρ (h * σ ^ 2) z := by
    rw [vel, rad_dilate _ hσ, tang_dilate hσ, vel]
  rw [cut, cut, Scale.pt_mapPt]
  simp only [body, hv, Scale.pt_apply, dilation_pos, dilation_vel,
    mul_pow, mul_inv, smul_smul]
  simp only [dilate, attFrame_scaleP]
  rfl

variable {m}

include hm in
lemma red_scale (ρ h j z) :
    red m s (σ * ρ) h (σ * j, z) =
      (dilation σ).rpt m (red m s ρ (h * σ ^ 2) (j, z)) := by
  rw [red, Function.comp_apply, red_eq_dilate hσ, slice_ord hm, cut_dilate _ _ hσ,
    red, Function.comp_apply, slice_ord hm, Scale.rpt_ord hm (pos_dilation hσ),
    dilation_mass, one_smul]

end

/-! ### Analyticity -/

open Filter
open scoped Topology ContDiff

lemma analytic_shape (m : Wedge) (z : FullPort) : AnalyticAt ℝ (shape m) z := by
  unfold shape
  cd

abbrev Args := ℝ × ℝ × FullPort

namespace On

variable {ρ h : ℝ} {z : FullPort} (hz : On m ρ h z)
include hz

lemma fullOK : FullOK z.1 := hz.latitude

lemma analytic_bodyJ :
    AnalyticAt ℝ (fun x : ℝ × FullPort => bodyJ x.1 x.2) (ρ, z) := by
  have hu : AnalyticAt ℝ (fun x : ℝ × FullPort => x.1 * Center.area 3 x.2.2.1) (ρ, z) := by
    cd [FullPort.area_analytic z.2.1]
  have hr : AnalyticAt ℝ (fun x : ℝ × FullPort => x.1⁻¹) (ρ, z) := by
    cd
    exact hz.pos.ne'
  exact hr.fun_smul (AnalyticAt.ngAttBodyJ (AnalyticAt.ngFst (AnalyticAt.ngSnd analyticAt_id)) hu
    hz.fullOK)

lemma analytic_tang :
    AnalyticAt ℝ (fun x : ℝ × FullPort => tang x.1 x.2) (ρ, z) := by
  unfold tang
  cd [hz.analytic_bodyJ]

include hm

lemma analytic_rad :
    AnalyticAt ℝ (fun x : Args => rad m x.1 x.2.1 x.2.2) (ρ, h, z) := by
  unfold rad
  cd [(Split.A.ncAt_U hm hz.dom).analyticAt, analytic_shape m z, hz.analytic_tang]

lemma analytic_vel :
    AnalyticAt ℝ (fun x : Args => vel m s x.1 x.2.1 x.2.2) (ρ, h, z) := by
  have hs (t : ℝ) : AnalyticAt ℝ s.time t := by
    cases s
    · exact analyticAt_id
    · exact analyticAt_id.neg
  unfold vel
  cd [hs, hz.analytic_rad hm, hz.analytic_tang]
  exact hz.rad_pos.ne'

lemma analytic_body :
    AnalyticAt ℝ (fun x : Args => body m s x.1 x.2.1 x.2.2) (ρ, h, z) := by
  unfold body
  cd [analytic_shape m z, hz.analytic_vel hm s]
  exact hz.pos.ne'

lemma analytic_cut :
    AnalyticAt ℝ (fun x : Args => cut m s x.1 x.2.1 x.2.2) (ρ, h, z) := by
  have hf : AnalyticAt ℝ attFrame z.1 := AnalyticAt.ngAttFrame analyticAt_id
  unfold cut
  cd [(ncAt_mapPt (attFrame z.1)).analyticAt, hf, hz.analytic_body hm s]

lemma analytic_slice :
    AnalyticAt ℝ (fun x : Args => slice m s x.1 x.2.1 x.2.2) (ρ, h, z) := by
  simp only [slice_ord hm]
  cd [Split.A.analyticAt_ord hm (hz.cut_dom s), hz.analytic_cut hm s]

lemma eventually_args :
    ∀ᶠ x : Args in 𝓝 (ρ, h, z), On m x.1 x.2.1 x.2.2 := by
  have hc : ContinuousAt (fun x : Args => shape m x.2.2) (ρ, h, z) :=
    (analytic_shape m z).continuousAt.comp (x := (ρ, h, z)) (f := fun x : Args => x.2.2)
      continuousAt_snd.snd
  filter_upwards [
    continuousAt_fst.eventually (lt_mem_nhds hz.pos),
    continuousAt_snd.snd.fst.snd.fst.abs.eventually (gt_mem_nhds hz.latitude),
    hc.eventually ((Split.A.isOpen_domQ m 3).mem_nhds hz.dom),
    (hz.analytic_rad hm).continuousAt.eventually (lt_mem_nhds hz.rad_pos)]
    with x hp hl hd hr
  exact ⟨hp, hl, hd, hr⟩

lemma eventually : ∀ᶠ y in 𝓝 z, On m ρ h y :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    (hz.eventually_args hm)

lemma analytic_body' : AnalyticAt ℝ (body m s ρ h) z := by
  cd [hz.analytic_body hm s]

lemma analytic_cut' : AnalyticAt ℝ (cut m s ρ h) z := by
  cd [hz.analytic_cut hm s]

end On

/-! ### Normal mode -/

lemma pos_f (m : Wedge) (s : Side) (ρ h z) :
    (pull m (cut m s ρ h z).1).2 = ρ ^ 2 • attFrame z.1 (w z.2) := by
  simp only [cut, body, shape, mapPt_apply, map_smul, map_push, pull_push]
  rfl

lemma vel_f (m : Wedge) (s : Side) (ρ h z) :
    (pull m (cut m s ρ h z).2).2 = ρ⁻¹ • attFrame z.1 (p z.2) := by
  simp only [cut, body, mapPt_apply, map_smul, map_push, pull_push]
  rfl

lemma dx_unique {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x v : E} {f g : E → F} {a b : F}
    (hf : Dx x v f a) (hg : Dx x v g b) (h : ∀ x, f x = g x) : a = b := by
  rw [← hf.eq, ← hg.eq, funext h]

lemma dx_normal {z : FullPort} {h : ℝ} (hz : z.2 = 0) (v) (r : ℝ)
    (L : Port 3 →L[ℝ] V 3) :
    Dx (h, z) v (fun x => r • attFrame x.2.1 (L x.2.2))
      (r • attFrame z.1 (L v.2.2)) := by
  have hx := (Dx.id (h, z) v).snd
  have hd := (dx_attFrame (Or.inr rfl) hx.fst).clm_apply (hx.snd.clm_comp L)
  exact (hd.congr (by simp only [hz, map_zero, zero_add])).const_smul r

include hm in
lemma normal {ρ h z} (hz : On m ρ h z) (h0 : z.2 = 0) (v : ℝ × FullPort) :
    let d := fderiv ℝ (fun x => cut m s ρ x.1 x.2) (h, z) v
    (pull m d.1).2 = ρ ^ 2 • attFrame z.1 (w v.2.2) ∧
    (pull m d.2).2 = ρ⁻¹ • attFrame z.1 (p v.2.2) := by
  have hd : DifferentiableAt ℝ (fun x => cut m s ρ x.1 x.2) (h, z) := by
    cd [hz.analytic_cut hm s]
  have hf := Dx.fderiv hd v
  exact ⟨dx_unique (hf.fst.clm_comp (pull m)).snd (dx_normal h0 v _ w) (fun _ => pos_f ..),
    dx_unique (hf.snd.clm_comp (pull m)).snd (dx_normal h0 v _ p) (fun _ => vel_f ..)⟩

/-! ### Calculation using Liouville forms -/

open Symp

def pointL : Bil (Pt 3) :=
  (pairing 3).flip.bilinearComp (snd ..) (fst ..)

lemma pointL_apply (x v) : pointL x v = pairing 3 v.1 x.2 := by
  rw [pointL, bilinearComp_apply]
  rfl

lemma liouville_pt : IsLiouville pointL (form 3) := by
  intro u v
  rw [form_apply, pointL_apply, pointL_apply]

/-- Regroup to apply the primitive rotation identity in the Geographic library. -/
def group (x : Pt 3) : Rays 3 :=
  ((x.1.1, x.2.1), (x.1.2, x.2.2))

lemma dx_group {z v : FullPort} {f : FullPort → Pt 3} {a} (hf : Dx z v f a) :
    Dx z v (fun x => group (f x)) (group a) :=
  (hf.fst.fst.prodMk hf.snd.fst).prodMk (hf.fst.snd.prodMk hf.snd.snd)

lemma group_liouville (x v : Pt 3) : raysLiouville 3 (group x) (group v) = pointL x v := by
  rw [raysLiouville_apply, liouville_apply, liouville_apply, pointL_apply, pairing_apply]
  rfl

def portL : Bil (Port 3) :=
  prodForm (centerLiouville 3) (liouville ℝ)

lemma portL_apply (x v) : portL x v = ⟪w v, p x⟫ := by
  rw [portL, prodForm_apply, centerLiouville_apply, Center.inner_qq_pp (Or.inr rfl),
    Center.pair1_three, Center.pair1_three, Center.pair2_three, Center.pair2_three,
    liouville_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [w_zero, w_one, w_two, p_zero, p_one, p_two, Real.inner_apply]
  vector

def fullL (ρ : ℝ) : Bil FullPort :=
  prodForm (centerLiouville 3) (ρ • portL)

lemma liouville_port : IsLiouville portL (portForm 3) :=
  (isLiouville_center 3).prod (isLiouville_canon ℝ)

lemma liouville_full (ρ) : IsLiouville (fullL ρ) (FullPort.formAt ρ) := by
  refine (isLiouville_center 3).prod ?_
  intro u v
  simp only [smul_apply, ← smul_sub, liouville_port u v]

lemma db_pos {ρ h z v b} (hb : Dx z v (body m s ρ h) b) :
    b.1 = ρ ^ 2 • push m (0, w v.2) := by
  have hshape := ((Dx.const z v (axis 3 0)).prodMk
    ((Dx.id z v).snd.clm_comp w)).clm_comp (push m)
  exact dx_unique hb.fst (hshape.const_smul _) fun _ => rfl

namespace On

variable {ρ h : ℝ} {z : FullPort} (hz : On m ρ h z)

lemma body_identity {v b} (hb : Dx z v (body m s ρ h) b) :
    pointL (body m s ρ h z) b = ρ * portL z.2 v.2 := by
  rw [pointL_apply, db_pos s hb, body, portL_apply]
  dsimp only
  rw [map_smul, map_smul, smul_apply, pairing_push_push, pairing_apply]
  dsimp only
  rw [inner_zero_left]
  vector

include hm hz

lemma primitive_cut (v) :
    pointL (cut m s ρ h z) (fderiv ℝ (cut m s ρ h) z v) = fullL ρ z v := by
  -- Frame variation contributes exactly the Liouville form in the attitude.
  have hb := Dx.fderiv (hz.analytic_body' hm s).differentiableAt v
  have hc := Dx.fderiv (hz.analytic_cut' hm s).differentiableAt v
  have hrot := primitive_attitude (Or.inr rfl) (Dx.id z v).fst hz.fullOK
    (dx_group hb) (hz.J_body s) (dx_group hc)
  rw [show rotate (attFrame z.1) (group (body m s ρ h z)) = group (cut m s ρ h z)
      from rfl, group_liouville, group_liouville, body_identity s hb] at hrot
  rw [fullL, prodForm_apply]
  exact hrot

lemma preserves_cut :
    Preserves (FullPort.formAt ρ) (form 3) (fderiv ℝ (cut m s ρ h) z) :=
  (liouville_full ρ).preserves liouville_pt (hz.analytic_cut' hm s).contDiffAt
    ((hz.eventually hm).mono fun _ hy => hy.primitive_cut hm s)

/-! ### The full charts -/

lemma cutAt : CutAt ω m h (FullPort.formAt ρ) (slice m s ρ h) z := by
  rw [funext (slice_ord hm s ρ h)]
  exact CutAt.of_ord le_top hm (FullPort.isSymp_formAt hz.pos.ne')
    (Or.inr rfl) finrank_fullPort ((hz.eventually hm).mono fun _ hy =>
      ⟨(hy.analytic_cut' hm s).contDiffAt, hy.cut_dom s, hy.H_cut s, hy.preserves_cut hm s⟩)

lemma cartan {n : ℕ∞ω} (hn : 1 ≤ n) : CartanAt n m h ρ (slice m s ρ h) z where
  scale_pos := hz.pos
  cut := (hz.cutAt hm s).mono hn le_top
  latitude := hz.latitude
  mom := (hz.eventually hm).mono fun _ hy => hy.mom hm s
  yaw := .of_forall fun _ => slice_yaw hm s ..
  meridian := .of_forall fun _ => slice_meridian hm s ..
  equator := .of_forall fun _ => slice_equator hm s ..

end On

include hm in
lemma twin {ρ h z} (hz : m.frame.On ρ h 0 (0, z)) :
    TwinAt m h ρ (m.frame.slice s ρ h) (red m s ρ h) z := by
  have h0 := (on_plane m ..).mpr hz
  exact ⟨_, h0.cartan hm s (by decide), rfl,
    .of_forall fun u => (slice_plane hm s ρ h u.1 u.2).symm⟩

public theorem spec : Spec :=
  fun {m} hm =>
  { pos := hm
    push_pull := push_pull m
    pull_push := pull_push m
    map_push := map_push m
    map_pull := map_pull m
    pairing_push := pairing_push m
    push_plane := push_plane m
    pull_plane := pull_plane m
    open_on := isOpen_iff_mem_nhds.mpr fun _ h => On.eventually_args hm h
    analytic_cut := On.analytic_cut hm
    analytic_slice := On.analytic_slice hm
    cartan := fun s _ _ _ hz => hz.cartan hm s le_top
    cut_dom := On.cut_dom
    ordinary := On.ordinary hm
    read := On.read hm
    pos_f := pos_f m
    vel_f := vel_f m
    pos_df := fun s _ _ _ hz h0 v => (normal hm s hz h0 v).1
    vel_df := fun s _ _ _ hz h0 v => (normal hm s hz h0 v).2
    on_yaw := On.yaw
    cut_yaw := cut_yaw m
    slice_yaw := fun s θ _ _ _ _ => slice_yaw hm s θ ..
    on_plane := on_plane m
    cut_plane := cut_plane m
    slice_plane := fun s _ _ _ _ _ => slice_plane hm s ..
    twin := twin hm
    on_scale := fun hσ => on_scale hσ
    red_scale := fun s _ _ _ _ _ hσ _ => red_scale hm s hσ .. }

end Two.Turn.Space

/-!
## Transitions (`Leg`)

Proof of `Leg.Spec` (see `LegSpec.lean`). Continue a given planar passage
lifted to space, using the full cuts. The yaw recorded as a fee for
the planar passage goes into the output longitude. We work with the
germ of the resulting transition in **all** the full cut variables
(plus energy), and track:

* compatibility with nearby planar passages (by local uniqueness);
* behavior of the differential near axial data (via reflections,
  conservation and symplecticity);
* realization by reduced passages for data with vertical momentum.
-/

namespace Two.Turn.Leg

open Triple Euler Filter FullPort
open scoped Topology ContDiff FastNormed FastBox

variable {m : Wedge} (hm : m.Pos)
variable {s : Side} {ρ : ℝ} {s' : Side} {ρ' : ℝ}
variable {h j : ℝ} {x y : FullPort} {t : ℝ}

include hm

/-! ### Reduction -/

/-- Vertical momentum on the output side, too: remove the yaw to put
the output on the reduced section; also scale. -/
lemma reduce (hx : Space.On m ρ h x) (hy : Space.On m ρ' h y)
    (hp : Pass m h (Space.slice m s ρ h x) (Space.slice m s' ρ' h y) t)
    {k H : ℝ} {w : Port 3} (hk : 0 < k) (hh : h = H * k ^ 2)
    (hw : RedOK ρ (j, w)) (he : x = red ρ (j, w)) :
    Hop m H (Space.red m s (k * ρ) H (k * j, w))
      (Space.red m s' (k * ρ') H (k * j, y.2))
      (k ^ 3 * t, y.1.1.1) := by
  subst x
  have hJ : mom ρ' y = j • north 3 := by
    rw [← hy.mom hm s', hp.angular hm, hx.mom hm s, mom_red hw]
  obtain ⟨-, hf⟩ := red_of_mom hw.j_ne hy.latitude hJ
  have hop : Hop m h (Space.red m s ρ h (j, w))
      (Space.red m s' ρ' h (j, y.2)) (t, y.1.1.1) := by
    simp only [Hop, Space.red, Function.comp_apply]
    rw [← Space.slice_yaw hm s' y.1.1.1, hf]
    exact hp
  have hop' := (hop_dilation_iff hm hk).mpr hop
  subst h
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hk.ne')] at hop'
  rw [Space.red_scale hm s hk, Space.red_scale hm s' hk]
  exact hop'

/-! ### Full continuation -/

lemma eventually_on (hx : Space.On m ρ h x) :
    ∀ᶠ p in 𝓝 (h, x), Space.On m ρ p.1 p.2 :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hx.eventually_args hm)

lemma aim (s : Side) (hx : Space.On m ρ h x) :
    CutAimAt ω (fun _ => m) id (Space.slice m s ρ) h x := by
  refine ⟨.const, .id, ?_, (eventually_on hm hx).mono fun _ hx' =>
    ⟨_, hx'.cutAt hm s⟩⟩
  exact (CAt.const.prodMk CAt.id).chainTo (AnalyticAt.cAt (hx.analytic_slice hm s))

abbrev Branch (L : Leg) (m : Wedge) (s : Side) (ρ : ℝ) (s' : Side) (ρ' h : ℝ)
    (x : FullPort) : Prop :=
  ∀ᶠ p in 𝓝 (h, x), L.At m s ρ s' ρ' p.1 p.2

theorem exists_branch (hx : Space.On m ρ h x) (hy : Space.On m ρ' h y)
    (hp : Pass m h (Space.slice m s ρ h x) (Space.slice m s' ρ' h y) t) :
    ∃ L : Leg, L.Branch m s ρ s' ρ' h x ∧ L.out h x = y ∧ L.time h x = t := by
  have hgood := (eventually_on hm hx).mono fun p hx' => (hx'.cutAt hm s).good
  have ha := (aim hm s' hy).comp (q := (h, x)) cAt_fst
  obtain ⟨f, e, hf, he, cf, ce, hpass⟩ :=
    ha.exists_continuation (aim hm s hx).joint hgood hp
  refine ⟨⟨Function.curry f, Function.curry e⟩, ?_, hf, he⟩
  subst y
  have ht := continuousAt_fst.prodMk cf.continuousAt
  filter_upwards [eventually_on hm hx, ht.eventually (eventually_on hm hy),
    cf.eventually, ce.eventually, hpass] with p hx' hy' cf' ce' hp'
  exact ⟨cf'.contDiffAt.analyticAt, ce'.contDiffAt.analyticAt, hx', hy', hp',
    reduce hm hx' hy' hp'⟩

variable {L : Leg}

namespace Branch

variable (hb : L.Branch m s ρ s' ρ' h x)
variable {ι : Type} {l : Filter ι} {p : ι → ℝ × FullPort} (ht : Tendsto p l (𝓝 (h, x)))
include hb ht

omit hm in
lemma tendsto_out : Tendsto (fun i => L.out (p i).1 (p i).2) l (𝓝 (L.out h x)) :=
  hb.self_of_nhds.analytic.continuousAt.tendsto.comp ht

omit hm in
lemma tendsto_time : Tendsto (fun i => L.time (p i).1 (p i).2) l (𝓝 (L.time h x)) :=
  hb.self_of_nhds.analytic_time.continuousAt.tendsto.comp ht

/-- Uniqueness of target and time locally. -/
lemma match_pass {y : ι → FullPort} {t : ι → ℝ}
    (hy : Tendsto y l (𝓝 (L.out h x))) (he : Tendsto t l (𝓝 (L.time h x)))
    (hp : ∀ᶠ i in l, Pass m (p i).1 (Space.slice m s ρ (p i).1 (p i).2)
      (Space.slice m s' ρ' (p i).1 (y i)) (t i)) :
    ∀ᶠ i in l, L.out (p i).1 (p i).2 = y i ∧ L.time (p i).1 (p i).2 = t i := by
  apply eventually_and.mpr
  exact (aim hm s' hb.self_of_nhds.target).unique ht.fst_nhds (hb.tendsto_out ht) hy
    (by simpa only [sub_self] using (hb.tendsto_time ht).sub he)
    ((ht.eventually hb).mono fun i hi => hi.pass) hp

end Branch

/-! ### Axial behavior -/

omit hm in
lemma axial_of_fixed (hmx : x = meridian x) (he : x = equator x) :
    ∃ v, x = axial v := by
  change x = ((-x.1.1, x.1.2), (-x.2.1.1, x.2.1.2), x.2.2) at hmx
  change x = ((x.1.1, -x.1.2), (x.2.1.1, -x.2.1.2), x.2.2) at he
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩, e⟩
  replace hmx := hmx.symm
  replace he := he.symm
  simp only [Prod.mk.injEq, neg_eq_self, and_true, true_and] at hmx he
  rw [hmx.1, hmx.2, he.1, he.2]
  exact ⟨e, rfl⟩

variable {w v : Pair}

lemma Branch.axial_value (hb : L.Branch m s ρ s' ρ' h (axial w))
    (h₀ : L.out h (axial w) = axial v) :
    ∀ᶠ p in 𝓝 (h, w), ∃ u, L.out p.1 (axial p.2) = axial u := by
  -- At a nearby axial input, compare the branch to its reflection.
  have ht : Tendsto (fun p => (p.1, axial p.2)) (𝓝 (h, w)) (𝓝 (h, axial w)) :=
    continuousAt_fst.prodMk (axial_continuous.continuousAt.comp continuousAt_snd)
  have fixed (F : FullPort →L[ℝ] FullPort) (i : ℕ)
      (hfix : ∀ w, F (axial w) = axial w)
      (hf : ∀ a r h z,
        Space.slice m a r h (F z) = mapR (flipAxis 3 i) (Space.slice m a r h z)) :
      ∀ᶠ p in 𝓝 (h, w), L.out p.1 (axial p.2) = F (L.out p.1 (axial p.2)) := by
    have hF := F.continuous.tendsto (L.out h (axial w))
    rw [show F (L.out h (axial w)) = L.out h (axial w) from h₀.symm ▸ hfix v] at hF
    refine (hb.match_pass hm ht (hF.comp (hb.tendsto_out ht)) (hb.tendsto_time ht)
      ?_).mono fun _ hp => hp.1
    filter_upwards [ht.eventually hb] with p hp
    have hp' := (pass_map_iff hm (isOrth_flipAxis 3 i).norm_map).mpr hp.pass
    rw [← hf, ← hf] at hp'
    rw [hfix] at hp'
    exact hp'
  filter_upwards [
    fixed meridian 1 meridian_axial (Space.slice_meridian hm),
    fixed equator 2 equator_axial (Space.slice_equator hm)]
    with p hm' he
  exact axial_of_fixed hm' he

/-- At axial data, the derivative respects reflection, and latitude
variations do not affect the port output (tilt identity from
symplecticity and the linearized momentum law). -/
lemma Branch.axial_at (hb : L.Branch m s ρ s' ρ' h (axial w))
    (h₀ : L.out h (axial w) = axial v) :
    L.AxialAt h (axial w) := by
  have ha : Aligned ρ ρ' (L.out h) w := by
    have hx := hb.self_of_nhds
    have hd : DifferentiableAt ℝ (fun x => (h, x)) (axial w) :=
      (differentiableAt_const h).prodMk differentiableAt_id
    exact (hx.source.cartan hm s (n := ω) le_top).alignment
      (Space.On.cartan hm s' (h₀ ▸ hx.target) le_top)
      (e := L.time h)
      (hx.analytic.differentiableAt.comp _ hd) (hx.analytic_time.differentiableAt.comp _ hd)
      h₀ ((hd.continuousAt.eventually hb).mono fun _ h => h.pass)
  constructor
  · intro t z
    have ht : (((0, (t, 0)), z) : FullPort) =
        (((0, 0), (t, 0)), 0) + ((0, 0), z) := by
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    rw [ht, map_add, ha.tilt, Prod.snd_add, zero_add]
    rfl
  · intro z
    let f := L.out h
    have hgerm : f ∘ equator =ᶠ[𝓝 (axial w)] equator ∘ f := ha.eqr
    have hd := ha.diff.hasFDerivAt
    have hde : HasFDerivAt f (fderiv ℝ f (axial w)) (equator (axial w)) := by
      rw [equator_axial]
      exact hd
    have heq := (hde.comp _ equator.hasFDerivAt).unique
      ((equator.hasFDerivAt.comp _ hd).congr_of_eventuallyEq hgerm)
    have hz := DFunLike.congr_fun heq (0, z)
    have he : equator (0, z) = (0, Port.equator 3 z) := Prod.ext ((Center.equator 3).map_zero) rfl
    rw [ContinuousLinearMap.comp_apply, he] at hz
    exact congrArg Prod.snd hz

lemma Branch.eventually_axial (hb : L.Branch m s ρ s' ρ' h (axial w))
    (h₀ : L.out h (axial w) = axial v) :
    ∀ᶠ p in 𝓝 (h, w), L.AxialAt p.1 (axial p.2) := by
  have ht : Tendsto (fun p => (p.1, axial p.2)) (𝓝 (h, w)) (𝓝 (h, axial w)) :=
    continuousAt_fst.prodMk (axial_continuous.continuousAt.comp continuousAt_snd)
  filter_upwards [ht.eventually hb.eventually_nhds, hb.axial_value hm h₀] with p hp ⟨u, hu⟩
  exact Branch.axial_at hm hp hu

/-! ### Planar compatibility -/

variable {δ : Pair}

lemma lift {z z' : W}
    (hp : Hop m h (m.frame.slice s ρ h (j, z)) (m.frame.slice s' ρ' h (j, z')) δ) :
    Pass m h (Space.slice m s ρ h (plane (j, z)))
      (Space.slice m s' ρ' h (yaw δ.2 (plane (j, z')))) δ.1 := by
  rw [Space.slice_yaw hm, Space.slice_plane hm, Space.slice_plane hm]
  exact hp.plane hm

/-- Tuple (energy, momentum, planar input, planar output, fee). -/
abbrev Data := ℝ × ℝ × W × W × Pair

def left (p : Data) := plane (p.2.1, p.2.2.1)
def right (p : Data) := yaw p.2.2.2.2.2 (plane (p.2.1, p.2.2.2.1))

omit hm in
lemma continuous_left : Continuous left :=
  planeL.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)

omit hm in
lemma continuous_right : Continuous right :=
  (planeL.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd.fst)).add
    (((continuous_snd.snd.snd.snd.snd.prodMk continuous_const).prodMk
      continuous_const).prodMk continuous_const)

lemma Branch.around (hb : L.Branch m s ρ s' ρ' h (plane (j, 0)))
    (ha : L.Planar h j 0 0 δ) :
    L.Around m s ρ s' ρ' h j δ := by
  refine ⟨hb, ha, ?_, ?_⟩
  · let p₀ : Data := (h, j, 0, 0, δ)
    let S := {p : Data | Hop m p.1 (m.frame.slice s ρ p.1 (p.2.1, p.2.2.1))
      (m.frame.slice s' ρ' p.1 (p.2.1, p.2.2.2.1)) p.2.2.2.2}
    apply (eventually_nhdsWithin_iff (s := S)).mp
    have hp : Tendsto id (𝓝[S] p₀) (𝓝 p₀) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hx := hp.fst_nhds.prodMk_nhds ((continuous_left.tendsto _).comp hp)
    have hy : Tendsto right (𝓝[S] p₀) (𝓝 (L.out h (plane (j, 0)))) := by
      rw [ha.out_plane]
      exact (continuous_right.tendsto _).comp hp
    have he : Tendsto (fun p : Data => p.2.2.2.2.1) (𝓝[S] p₀) (𝓝 (L.time h (plane (j, 0)))) := by
      rw [ha.time_plane]
      exact hp.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    refine (hb.match_pass hm hx hy he ?_).mono fun _ h => ⟨h.1, h.2⟩
    exact eventually_mem_nhdsWithin.mono fun _ hp => lift hm hp
  · rintro rfl hδ
    have hf := ha.out_plane
    rw [hδ] at hf
    exact Branch.eventually_axial hm (w := 0) (v := 0) hb (hf.trans (add_zero _))

omit hm in
public theorem spec : Spec := by
  intro m s ρ s' ρ' h j δ hm hx hy hp
  have hx' := (Space.on_plane m ..).mpr hx
  have hy' := ((Space.on_plane m ..).mpr hy).yaw δ.2
  obtain ⟨L, hb, hL, he⟩ := exists_branch hm hx' hy' (lift hm hp)
  exact ⟨L, hb.around hm ⟨hL, he⟩⟩

end Two.Turn.Leg

end

end OAI.MathematicalPhysics.NewtonianGravity
