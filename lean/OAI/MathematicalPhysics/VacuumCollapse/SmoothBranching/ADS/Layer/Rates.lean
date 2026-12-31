module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Settings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Rates and domains near tags

At standard parts of exterior tags, the reflecting chart is regular; at
positive depth, incident data are read on the scale of r₀.

Here we work in the sparse scene. Its scales satisfy

`m ≪ M ≪ r₀ ≪ h ≪ 1`

with power gaps. We use losses polynomial in the inverse of one
of the last three small parameters (`MP`, `RP`, `P`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped DecArith RealArith Ultra.Auction
open _root_.Set _root_.Filter
open Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

attribute [local price_def] r0 zeta eps

section
variable [Request] [Design] [Scene]

/-- Losses polynomial in 1/r₀. -/
abbrev RP : Budget := .poly 0 r0⁻¹

variable [Sparse]

/-! ## Scales -/

lemma tiny_h : h ≺ 1 := by price []

omit [Request] [Design] [Scene] [Sparse] in
private lemma makeGap {x y : Hy ℝ}
    (hx : ∀ c : ℝ, Ev (c < x⁻¹))
    (h : ∀ c : ℝ, Ev (x⁻¹ ^ c * |y| < |(1 : ℝ)|)) :
    Huge 0 x⁻¹ ∧ y ≺[.poly 0 x⁻¹] 1 := by
  have hu : Huge 0 x⁻¹ := by
    intro c hc
    obtain ⟨a, ha⟩ := std_zero_iff.mp hc
    filter_upwards [ha, hx a] with i e h' using lt_of_eq_of_lt e h'
  refine ⟨hu, hu.strict_poly_iff.mpr ?_⟩
  intro c hc
  obtain ⟨a, ha⟩ := std_zero_iff.mp hc
  filter_upwards [ha, h a] with i e h' using e.symm ▸ h'

lemma gap_h : Huge 0 h⁻¹ ∧ r0 ≺[P] 1 :=
  makeGap (by intro c; price []) (by intro c; price [])

lemma gap_r0 : Huge 0 r0⁻¹ ∧ M ≺[RP] 1 :=
  makeGap (by intro c; price []) (by intro c; price [])

lemma gap_M : Huge 0 M⁻¹ ∧ m ≺[MP] 1 :=
  makeGap (by intro c; price []) (by intro c; price [])

lemma same_h : h⁻¹ ≐[P] 1 := gap_h.1.same_poly
lemma same_r0 : r0⁻¹ ≐[RP] 1 := gap_r0.1.same_poly
lemma same_M : M⁻¹ ≐[MP] 1 := gap_M.1.same_poly

lemma tiny_r0 : r0 ≺[P] 1 := gap_h.2
lemma tiny_M : M ≺[RP] 1 := gap_r0.2
lemma tiny_m : m ≺[MP] 1 := gap_M.2

lemma le_r0 : P ≤ RP :=
  (gap_h.1.poly_le_iff (Budget.poly_powers ..)).mpr (by price [same_r0])
lemma le_M : RP ≤ MP :=
  (gap_r0.1.poly_le_iff (Budget.poly_powers ..)).mpr (by price [same_M])

lemma tiny_eps : eps ≺[MP] 1 := by price [tiny_m]
lemma tiny_zeta : zeta ≺[MP] 1 := by price [tiny_m]

lemma near_r0 : Near (𝓝 0) r0 := near_zero_iff.mpr tiny_r0.strict
lemma near_M : Near (𝓝 0) M := near_zero_iff.mpr tiny_M.strict
lemma near_m : Near (𝓝 0) m := near_zero_iff.mpr tiny_m.strict
lemma near_eps : Near (𝓝 0) eps := near_zero_iff.mpr tiny_eps.strict
lemma near_zeta : Near (𝓝 0) zeta := near_zero_iff.mpr tiny_zeta.strict

lemma near_sq_eps : Near (𝓝 0) √eps := by
  simpa only [Real.sqrt_zero] using near_eps.map_nhds Real.continuous_sqrt.continuousAt

end

/-! ## Annular scaling -/

lemma cd_sinc {k : ℕ∞ω} : ContDiff ℝ k Real.sinc := by
  rw [show Real.sinc = fun r => -(deriv S3.cs (r^2)) * 2 by
    ext r; rw [S3.deriv_cs_sq]; rarith]
  rw [contDiff_iff_contDiffAt]
  intro r
  exact ((((S3.analytic_cs (r ^ 2)).deriv.contDiffAt).comp r
    (contDiffAt_id.pow _)).neg).mul contDiffAt_const

variable [Request] [Design] [Scene] [Sparse]
variable {k : ℕ}

namespace Plan
variable {X : Hy ℝ} {x : ℝ}

lemma near_radius_inc (L : Plan) (hX : Near (𝓝 x) X) (hx : 0 < x) :
    NearJet k L.inc.toRadius (fun _ => 0) X x := by
  have a := (NearJet.const (n := k) near_r0 hX).div (NearJet.id hX) hx.ne'
  apply (a.post Real.contDiff_arctan.contDiffAt).congr
  · filter_upwards [hX.ev_pos hx] with i e
    filter_upwards [eventually_gt_nhds e] with d hd
    simpa [Plan.inc, Boost.toRadius] using Real.arctan_inv_of_pos (div_pos hd r0_pos)
  · simp

namespace Ok
variable {j : ℕ} {L : Plan} (h : L.Ok j)
include h

/-- At positive incident depth, sin x / r₀ tends smoothly to 1/X. -/
lemma sin_inc (hX : Near (𝓝 x) X) (hx : 0 < x) :
    NearJet k (fun d => Real.sin (L.inc.toRadius d) / r0) (fun d => d⁻¹) X x := by
  apply (((L.near_radius_inc hX hx).post Real.contDiff_cos.contDiffAt).div
    (NearJet.id hX) hx.ne').congr
  · filter_upwards [hX.ev_pos hx] with i e
    filter_upwards [eventually_gt_nhds e] with d hd
    have hs := Real.sin_pos_of_mem_Ioo (L.inc.range_toRadius d)
    have eq := h.reg_inc.depth_radius d
    change r0 * _ = d at eq
    rw [← mul_div_assoc, div_eq_iff hs.ne'] at eq
    rw [div_eq_div_iff hd.ne' r0_pos.ne']
    rarith [eq]
  · simp [one_div]

lemma radius_inc (hX : Near (𝓝 x) X) (hx : 0 < x) :
    NearJet k (fun d => L.inc.toRadius d / r0) (fun d => d⁻¹) X x := by
  apply ((h.sin_inc hX hx).div ((L.near_radius_inc hX hx).post cd_sinc.contDiffAt)
    (by simp)).congr
  · filter_upwards with i
    filter_upwards with d
    have hr := L.inc.range_toRadius d
    rw [div_right_comm, ← sinc_mul_self, mul_div_cancel_left₀ _ (sinc_pos hr.1.le hr.2).ne']
  · simp

lemma near_ratio (hX : Near (𝓝 x) X) (hx : 0 < x) :
    Near (𝓝 x⁻¹) (L.inc.toRadius X / r0) :=
  (h.radius_inc (k := 0) hX hx).near

lemma radius_lt {c : ℝ} (hx : 0 < x) (hc : 1 < x * c) :
    Ev (L.inc.toRadius x < c * r0) := by
  have hc' : x⁻¹ < c := by rw [← one_div, div_lt_iff₀ hx, mul_comm]; exact hc
  filter_upwards [(h.near_ratio (.const _) hx).ev_lt (.const _) hc'] with i e
    using (div_lt_iff₀ r0_pos).mp e

lemma lt_radius {c : ℝ} (hx : 0 < x) (hc : x * c < 1) :
    Ev (c * r0 < L.inc.toRadius x) := by
  filter_upwards [Near.ev_lt (.const c) (h.near_ratio (.const _) hx)
    (by rwa [← one_div, lt_div_iff₀ hx, mul_comm])] with i e using (lt_div_iff₀ r0_pos).mp e

end Ok

lemma depth_ann (L : Plan) (hX : Near (𝓝 x) X) (hx : x ≠ 0) :
    NearJet k (fun r => L.inc.toDepth (r0 * r)) (fun r => r⁻¹) X x := by
  have a : NearJet k (fun r => r0 * r) (fun _ => 0) X x := by
    simpa only [zero_mul] using (NearJet.const (n := k) near_r0 hX).mul (NearJet.id hX)
  apply ((a.post Real.contDiff_cos.contDiffAt).div
    ((a.post cd_sinc.contDiffAt).mul (NearJet.id hX)) (by simpa)).congr
  · filter_upwards with i
    filter_upwards with r
    rw [Boost.toDepth, ← sinc_mul_self, mul_left_comm _ r0,
      show L.inc.μ = r0 from rfl,
      ← mul_div_assoc, mul_div_mul_left _ _ r0_pos.ne']
  · simp [one_div]

lemma radius_ref (L : Plan) (hX : Near (𝓝 x) X) :
    NearJet k L.ref.toRadius (fun _ => π / 2) X x := by
  have h := (NearJet.fixed hX (c := π / 2)).sub
    (((NearJet.id (n := k) hX).mul (NearJet.const near_m hX)).post
      Real.contDiff_arctan.contDiffAt)
  unfold Boost.toRadius
  simpa [Plan.ref, div_eq_mul_inv] using h

end Plan

lemma Plan.startX_jet (L : Plan) {U : Hy ℝ} {u : ℝ} (hU : Near (𝓝 u) U) :
    NearJet k startX (fun _ => 0.5) U u := by
  have a : NearJet k (fun v => 2 - eps * v) (fun _ => 2) U u := by
    simpa only [zero_mul, sub_zero] using (NearJet.fixed hU (c := (2:ℝ))).sub
      ((NearJet.const (n := k) near_eps hU).mul (NearJet.id hU))
  apply (a.andThen (L.depth_ann a.near (by rarith))).congr
  · filter_upwards with i
    filter_upwards with v
    rw [show r0 * (2 - eps * v) = 2 * r0 - m * v by
      rw [mul_sub, ← mul_assoc, mul_comm r0 eps, eps_mul, mul_comm r0]]
    rfl
  · filter_upwards with v
    norm_num

lemma Plan.near_startX (L : Plan) {U : Hy ℝ} {u : ℝ} (hU : Near (𝓝 u) U) :
    Near (𝓝 0.5) (startX U) :=
  (L.startX_jet (k := 0) hU).near

/-! ## Tags and domains -/

variable {t : Hy (V 4)} {z : V 4} {j : ℕ} {L : Plan}

namespace ExteriorTag
variable (ht : ExteriorTag t z)
include ht

section
omit [Request] [Design] [Scene] [Sparse]

lemma jet_depth : NearJet k depth depth t z :=
  (cd_depth ht.pos₀).nearJet ht.near
lemma jet_angle : NearJet k angle angle t z :=
  (cd_angle ht.pos₀).nearJet ht.near

lemma jet_u : NearJet k (fun y => y 0) (fun y => y 0) t z :=
  cd_zero.contDiffAt.nearJet ht.near

end

lemma source_inc (h : L.Ok j) : Ev (L.inc.rig.Source L.inc.α t) :=
  Rig.source_near (zero_lt_one.trans h.C).ne' near_sq_eps (.of_forall h.reg_inc.ang)
    ht.near ht.pos₀

lemma source_ref (L : Plan) : Ev (L.ref.rig.Source L.ref.α t) :=
  Rig.source_near one_ne_zero near_m (.of_forall m_pos) ht.near ht.pos₀

lemma jet_N_inc (L : Plan) : NearJet k L.inc.N (fun _ => 1) t z := by
  simpa only [zero_mul, add_zero] using! (NearJet.fixed ht.near (c := (1:ℝ))).add
    ((NearJet.const (n := k) near_sq_eps ht.near).mul
      ((L.first.cd_L ht.pos₀).nearJet ht.near))

lemma jet_N_ref (L : Plan) : NearJet k L.ref.N (fun _ => 1) t z := by
  simpa only [zero_mul, add_zero] using! (NearJet.fixed ht.near (c := (1:ℝ))).add
    ((NearJet.const (n := k) near_m ht.near).mul
      ((L.last.cd_L ht.pos₀).nearJet ht.near))

lemma jet_x_inc (h : L.Ok j) (hpos : 0 < depth z) :
    NearJet k (fun s => L.inc.x s / r0) (fun s => (depth s)⁻¹) t z :=
  ht.jet_depth.andThen (h.radius_inc ht.near_depth hpos)

lemma jet_sin_inc (h : L.Ok j) (hpos : 0 < depth z) :
    NearJet k (fun s => Real.sin (L.inc.x s) / r0) (fun s => (depth s)⁻¹) t z :=
  ht.jet_depth.andThen (h.sin_inc ht.near_depth hpos)

lemma jet_ray_inc (h : L.Ok j) (hpos : 0 < depth z) :
    NearJet k (fun s => r0⁻¹ • L.inc.ray s) (fun s => (depth s)⁻¹ • angle s) t z := by
  simpa only [Boost.ray, smul_smul, div_eq_inv_mul] using
    (ht.jet_x_inc (k := k) h hpos).smul ht.jet_angle

lemma jet_x_ref (L : Plan) : NearJet k L.ref.x (fun _ => π / 2) t z :=
  ht.jet_depth.andThen (L.radius_ref ht.near_depth)

lemma near_x_ref (L : Plan) : Near (𝓝 (π / 2)) (L.ref.x t) :=
  (ht.jet_x_ref (k := 0) L).near

lemma jet_ray_ref (L : Plan) :
    NearJet k L.ref.ray (fun s => (π / 2) • angle s) t z :=
  (ht.jet_x_ref L).smul ht.jet_angle

lemma jet_zoom : NearJet k zoom (rescale 0) t z :=
  ((NearJet.const near_zeta ht.near).prodMk (NearJet.id ht.near)).post
    (cd_rescale contDiffAt_fst contDiffAt_snd ht.pos₀)

omit [Sparse] in
lemma focus : Ev (Focus t) := ht.nonneg.mono Focus.of_nonneg

lemma near_zero_inc : Near (𝓝 0) (depth (zoom t)) := by
  apply Near.congr (x := zeta * depth t)
  · simpa only [zero_mul] using near_zeta.mul ht.near_depth
  · exact ht.focus.mono fun h => h.depth_zoom.symm

lemma zoom_tag : IncidentTag (zoom t) (rescale 0 z) where
  near := (ht.jet_zoom (k := 0)).near
  nonneg := by
    filter_upwards [ht.nonneg, ht.focus] with i h hf
    rw [hf.depth_zoom]
    exact mul_nonneg zeta_pos.le h
  upper := (ht.near_zero_inc.ev_lt (.const 0.506) (by darith)).mono le_of_lt

lemma switch (h : L.Ok j) : Ev (L.Switch t) := by
  filter_upwards [ht.focus, ht.zoom_tag.source_inc h, ht.source_ref L] with i
    using Plan.Switch.mk

lemma jet_ratio (L : Plan) : NearJet k L.ratio (fun _ => 1) t z := by
  simpa only [div_one] using!
    ((ht.jet_zoom (k := k)).andThen (ht.zoom_tag.jet_N_inc L)).div (ht.jet_N_ref L)
      one_ne_zero

lemma x_ref_lower (L : Plan) (c : ℝ) : Ev (c * r0 < L.ref.x t) :=
  ((Near.const c).mul near_r0).ev_lt (ht.near_x_ref L) (by rarith [Real.pi_pos])

lemma range_ref (L : Plan) : Ev (L.ref.x t ∈ Icc (1.96 * r0) (π / 2)) := by
  filter_upwards [ht.x_ref_lower L 1.96, ht.nonneg] with i h h'
    using ⟨h.le, L.reg_ref.radius_le_half.mpr h'⟩

lemma box_ref (L : Plan) : Ev (L.ref.ray t ∈ box) := by
  filter_upwards [ht.range_ref L, ht.pos] with i h hp
  simpa only [box, mem_ofPred_eq, L.ref.rad_ray hp] using h

lemma bridge_ref (L : Plan) {n : Hy Nav} (hn : Tame n) :
    Ev (L.ref.Bridge n t (L.ref.point n t)) := by
  filter_upwards [ht.source_ref L, hn.sound, ht.pos, ht.range_ref L] with i hs hn hp hr
    using ⟨L.reg_ref.link hn hp hr, hs⟩

end ExteriorTag

namespace IncidentTag
variable (ht : IncidentTag t z)
include ht

lemma x_lower (h : L.Ok j) : Ev (1.97 * r0 < L.inc.x t) := by
  filter_upwards [h.lt_radius (x := 0.506) (c := 1.97) (by darith) (by darith), ht.upper]
    with i e he using lt_of_lt_of_le e (h.reg_inc.radius_anti.antitone he)

lemma range_inc (h : L.Ok j) : Ev (L.inc.x t ∈ Icc (1.96 * r0) (π / 2)) := by
  filter_upwards [ht.x_lower h, ht.nonneg] with i e he
    using ⟨by darith [r0_pos, e], h.reg_inc.radius_le_half.mpr he⟩

lemma box_inc (h : L.Ok j) : Ev (L.inc.ray t ∈ box) := by
  filter_upwards [ht.range_inc h, ht.pos] with i hr hp
  simpa only [box, mem_ofPred_eq, L.inc.rad_ray hp] using hr

lemma bridge_inc (h : L.Ok j) {n : Hy Nav} (hn : Tame n) :
    Ev (L.inc.Bridge n t (L.inc.point n t)) := by
  filter_upwards [ht.source_inc h, hn.sound, ht.pos, ht.range_inc h] with i hs hn hp hr
    using ⟨h.reg_inc.link hn hp hr, hs⟩

omit ht in
lemma x_leg (h : L.Ok j) (ht' : Ev (0.32 ≤ depth t)) :
    Ev (L.inc.x t < 3.2 * r0) := by
  filter_upwards [h.radius_lt (x := 0.32) (c := 3.2) (by darith) (by darith), ht']
    with i e he using lt_of_le_of_lt (h.reg_inc.radius_anti.antitone he) e

lemma leg (h : L.Ok j) {n : Hy Nav} (hn : Tame n) (ht' : Ev (0.32 ≤ depth t)) :
    Ev (n.shoot =ᶠ[𝓝 (L.inc.ray t)] fun z => tx (rad z) z) := by
  filter_upwards [hn.sound, ht.box_inc h, ht.pos, x_leg h ht'] with i hn hy hp hr
    using hn.leg _ hy ((L.inc.rad_ray hp).le.trans hr.le)

end IncidentTag

/-! ## Location in the exterior -/

variable {n : Hy Nav}

lemma Tame.timing (hn : Tame n) (c : ℝ) (hc : 0 < c) :
    Ev (∀ y ∈ box, |n.shoot y 0 - rad y| < c * r0) := by
  rw [ev_forall]
  intro y
  rw [ev_imp]
  intro hy
  have h : ‖n.shoot y 0 - rad y‖ ≲[.base] M ^ (0.001 : ℝ) :=
    ((hn.jets y hy).apply 0).val
  price [h, hc]

lemma tiny_mul_m {x : Hy ℝ} {a c : ℝ} (hx : Near (𝓝 a) x) (hc : 0 < c) :
    Ev (|m * x| < c * r0) := by
  obtain ⟨C, -, h⟩ := hx.bounded
  price [h, hc]

lemma ExteriorTag.margin (ht : ExteriorTag t z) (hn : Tame n)
    {b : Hy Boost} (hr : Ev (b.ray t ∈ box)) :
    Ev (|b.point n t 0 - b.x t| < 0.01 * r0) := by
  filter_upwards [hn.timing 0.005 (by darith), hr, ht.pos,
    tiny_mul_m ht.near_time (show 0 < 0.005 by darith)] with i t₁ hbox hp t₂
  specialize t₁ _ hbox
  rw [b.rad_ray hp, abs_lt] at t₁
  rw [abs_lt] at t₂
  rw [Boost.point_zero, abs_lt]
  constructor <;> darith [t₁, t₂]

lemma ExteriorTag.margin_ref (ht : ExteriorTag t z) (L : Plan) (hn : Tame n) :
    Ev (|L.ref.point n t 0 - L.ref.x t| < 0.01 * r0) := ht.margin hn (ht.box_ref L)

lemma IncidentTag.margin_inc (ht : IncidentTag t z) (h : L.Ok j) (hn : Tame n) :
    Ev (|L.inc.point n t 0 - L.inc.x t| < 0.01 * r0) := ht.margin hn (ht.box_inc h)

private lemma ExteriorTag.shoe_of (ht : ExteriorTag t z) (hn : Tame n)
    {b : Hy Boost} (hr : Ev (b.ray t ∈ box)) (hp : Ev (b.Bridge n t (b.point n t))) :
    Ev (b.point n t ∈ shoe) := by
  filter_upwards [ht.margin hn hr, hr, hp] with i hm hx hl
  rw [abs_lt] at hm
  rw [box, mem_ofPred_eq, b.rad_ray hl.pos] at hx
  rw [shoe, mem_ofPred_eq, hl.radius_eq]
  exact ⟨⟨by darith [hm.1, hx.1, r0_pos], by darith [hm.2, r0_pos]⟩, hx.2⟩

lemma ExteriorTag.shoe_ref (ht : ExteriorTag t z) (L : Plan) (hn : Tame n) :
    Ev (L.ref.point n t ∈ shoe) :=
  ht.shoe_of hn (ht.box_ref L) (ht.bridge_ref L hn)

lemma IncidentTag.shoe_inc (ht : IncidentTag t z) (h : L.Ok j) (hn : Tame n) :
    Ev (L.inc.point n t ∈ shoe) :=
  ht.shoe_of hn (ht.box_inc h) (ht.bridge_inc h hn)

lemma Tame.slope (hn : Tame n) :
    Ev (∀ y ∈ box, 0 < (jacmat n.shoot y *ᵥ dir y) 0) := by
  rw [ev_forall]; intro y; rw [ev_imp]; intro hy
  have h : Ev (‖fderiv ℝ (fun z => n.shoot z - tx (rad z) z) y‖ < 1) := by
    price [(hn.jets y hy).fderiv.val]
  filter_upwards [h, hy, hn.sound] with i h hb hs
  have hp : y ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by darith [r0_pos]) hb.1)
  have hc := contDiffAt_rad (k := 1) hp
  have h' := ContinuousLinearMap.le_opNorm_of_le
    ((norm_le_rad (dir y)).trans (rad_dir hp).le)
    (f := fderiv ℝ (fun z => n.shoot z - tx (rad z) z) y)
  rw [mul_one] at h'
  have a := lt_of_le_of_lt ((norm_le_pi_norm _ 0).trans h') h
  erw [fderiv_fun_sub ((hs.pair hb).cd.differentiableAt (by decide))
      ((hc.tx contDiffAt_id).differentiableAt one_ne_zero),
    sub_apply, Pi.sub_apply,
    fderiv_tx (hc.differentiableAt one_ne_zero) differentiableAt_id,
    tx_zero, fderiv_rad hp, ← rad_sq, rad_dir hp, one_pow,
    Real.norm_eq_abs, abs_lt] at a
  rw [jacmat_mulVec]
  rarith [a.1]

/-! ## Some lemmas on estimates -/

section
omit [Request] [Design] [Scene] [Sparse]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}
variable {b : Budget} {A : Hy ℝ}

lemma bounded_of_near {y : Hy ℝ} {y₀ : ℝ} (hy : Near (𝓝 y₀) y) : y ≲ 1 := by
  obtain ⟨C, -, hc⟩ := hy.bounded
  exact bound_one_iff.mpr ⟨C, hc.mono (fun h => h.le)⟩

lemma jet_of_near (hf : NearJet k f f₀ x x₀) : JetAt b k 1 f x :=
  ⟨hf.cd, b.of_bound (bounded_of_near hf.jnorm)⟩

lemma near_of_jet (hf : JetAt b k A f x) (ht : A ≺[b] 1) (hx : Near (𝓝 x₀) x) :
    NearJet k f (fun _ => 0) x x₀ :=
  NearJet.of_jnorm hx hf.cd (near_zero_iff.mpr
    fun e => ht ((b.of_bound e).trans hf.bound))

lemma near_of_diff (hf : NearJet k f f₀ x x₀)
    (he : JetAt b k A (fun y => g y - f y) x) (ht : A ≺[b] 1) :
    NearJet k g f₀ x x₀ := by
  simpa only [sub_add_cancel, zero_add] using (near_of_jet he ht hf.point).add hf

end

namespace Plan

variable {B G : Hy Rep} {s : Bool}

lemma IncEstimate.near (hb : L.IncEstimate B) (ht : IncidentTag t z) :
    NearJet k (L.inc.atTag B) (fun _ => eta 4) t z :=
  near_of_diff (.fixed ht.near) (hb t z ht k) tiny_r0

lemma Tracks.near (hg : L.Tracks s k B G t) (hb : L.IncEstimate B)
    (ht : IncidentTag t z) :
    NearJet k (L.inc.atTag G) (fun _ => eta 4) t z :=
  near_of_diff (hb.near ht) hg.metric fun e => tiny_eps (e.mono (le_r0.trans le_M))

end Plan

/-! ### Shooting at late radii -/

lemma Tame.jet_shoot (hn : Tame n) {y : Hy (V 3)} {y₀ : V 3} (hy : Ev (y ∈ box))
    (hy' : Near (𝓝 y₀) y) (hne : y₀ ≠ 0) :
    NearJet k n.shoot (fun v => tx (rad v) v) y y₀ :=
  near_of_diff (((contDiffAt_rad hne).tx contDiffAt_id).nearJet hy')
    (hn.jets y hy k) (by price [])

/-- The nominal limit map at the rim. -/
def rim (s : V 4) := tx (π / 2) ((π / 2) • angle s)

lemma ExteriorTag.jet_shoot (ht : ExteriorTag t z) (L : Plan) (hn : Tame n) :
    NearJet k (fun s => n.shoot (L.ref.ray s)) rim t z := by
  let r := π / 2
  have hr : 0 < r := Real.pi_div_two_pos
  have e (s : V 4) (hp : 0 < radius s) : rad (r • angle s) = r := by
    rw [rad_smul, abs_of_pos hr, rad_angle hp, mul_one]

  have hy := ht.jet_ray_ref (k := k) L
  have hz : 0 < rad (r • angle z) := by rw [e z ht.pos₀]; exact hr
  apply (hy.andThen (hn.jet_shoot (ht.box_ref L) hy.near
    (rad_pos_iff.mp hz))).congr (.of_forall .rfl)
  filter_upwards [near_radius ht.pos₀] with s hp
  rw [rim, e s hp]

lemma ExteriorTag.jet_point (ht : ExteriorTag t z) (L : Plan) (hn : Tame n) :
    NearJet k (L.ref.point n) rim t z := by
  have h := ((NearJet.const (n := k) near_m ht.near).mul ht.jet_u).post
    (contDiffAt_id.tx (contDiffAt_const (c := (0 : V 3))))
  simpa only [id_eq, zero_mul, tx_zero_zero, add_zero] using!
    (ht.jet_shoot L hn).add h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
