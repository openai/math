module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Transform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Fill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Final gauges on the exterior

Proof of `TransformAPI`. The centered fill gives an exactly
calibrated comparison geometry; see also `Fill`, `Normal`.
Here we handle the exteriors.

* Cutoffs and blending: pointwise facts for the changes of variables.
* Exterior coordinate estimates: softness in the outer region, so we
  can transfer all-time limit and solution properties.
* Sector comparisons: through these changes, mass comparisons to
  the centered fill with a precise leading term in outgoing sectors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped FilterAll RealLinear Ultra.Grow

open Canvas Launch Ultra Set Filter
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

local notation "η" => eta 4
local notation "X" => V 4
local notation "MatX" => Mat 4 4

/-!
## Cutoffs and blending

Pointwise calculations for the two changes of exterior coordinates.
-/

section

variable [Request] [Design] [Moment]

lemma buffer_pos : 0 < buffer :=
  mul_pos (Real.rpow_pos_of_pos M_pos _) m_pos

variable [BlendAPI]
variable {p : X}

/-! ## Further cutoff for the cap -/

lemma smooth_cbump (hx : 0 < χ p) : ContDiffAt ℝ ∞ cbump p := by
  have hc := smooth_chi hx
  exact (BlendAPI.switch.smooth.contDiffAt.comp _
    ((hc.div_const _).sub contDiffAt_const)).mul (BlendAPI.smooth_blendA.contDiffAt.comp _
      (((contDiffAt_apply _ _ _ _).div hc hx.ne').div_const _))

lemma cmap_near (d : Backdrop) (h : χ p ≤ buffer) :
    cmap d =ᶠ[𝓝 p] id := by
  have hl : χ p < 1.2 * buffer := by rlinear [h, buffer_pos]
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hl)] with q hq
  have hh := (div_lt_iff₀ buffer_pos).mpr hq
  rw [cmap, cbump, BlendAPI.switch.low _ (by rlinear [hh]), zero_mul,
    zero_smul, add_zero, id_eq]

omit [BlendAPI] in
lemma cmap_of_nmap (d : Backdrop) (h : nmap d =ᶠ[𝓝 p] id) :
    cmap d =ᶠ[𝓝 p] id := by
  filter_upwards [h] with q hq
  rw [cmap, hq, id_eq, sub_self, smul_zero, add_zero]

lemma cmap_off (d : Backdrop) (hx : 0 < χ p) (h : 10 ^ 12 * χ p < |p 0|) :
    cmap d =ᶠ[𝓝 p] id := by
  filter_upwards [(continuous_const.mul continuous_chi).continuousAt.eventually_lt
      continuous_time.abs.continuousAt h, continuous_chi.continuousAt.eventually (lt_mem_nhds hx)]
    with q hq hp
  rw [cmap, cbump, BlendAPI.blendA_high]
  · simp
  rw [abs_div]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 12), abs_div, abs_of_pos hp,
    le_div_iff₀ (by positivity), le_div_iff₀ hp]
  change 10 ^ 12 * χ q < |q 0| at hq
  rlinear [hp, hq]

lemma cswitch_high (h : 2 * buffer < χ p) :
    ∀ᶠ q in 𝓝 p, switchFn (χ q / buffer - 1.2) = 1 := by
  filter_upwards [continuous_chi.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact BlendAPI.switch.high _ (by rlinear [(lt_div_iff₀ buffer_pos).mpr hq])

lemma cmap_on (d : Backdrop) (h : 2 * buffer < χ p) (ht : |p 0| < 10 ^ 11 * χ p) :
    cmap d =ᶠ[𝓝 p] nmap d := by
  have hx : 0 < χ p := by rlinear [buffer_pos, h]
  filter_upwards [cswitch_high h, continuous_time.abs.continuousAt.eventually_lt
      (continuous_const.mul continuous_chi).continuousAt ht,
    continuous_chi.continuousAt.eventually (lt_mem_nhds hx)] with q hs hq hp
  rw [cmap, cbump, hs, BlendAPI.blendA_low]
  · rw [mul_one, one_smul, add_sub_cancel]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 12), abs_div, abs_of_pos hp,
    div_le_iff₀ (by positivity), div_le_iff₀ hp]
  change |q 0| < 10 ^ 11 * χ q at hq
  rlinear [hq]

/-! ## Seed blend -/

omit [BlendAPI] in
lemma chi_up (p : X) : χ (m • p) = m * χ p := by
  rw [χ, sp_smul, rad_smul, abs_of_pos m_pos]

omit [BlendAPI] in
lemma chi_down (p : X) : χ (m⁻¹ • p) = χ p / m := by
  rw [χ, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr m_pos), div_eq_inv_mul]

lemma smooth_smap {μ : ℝ} (hm : μ ≤ 2) (h : 9000 * m < χ p) :
    ContDiffAt ℝ ∞ (smap μ) p := by
  have hχ : 0 < χ p := by rlinear [m_pos, h]
  have hb : ContDiffAt ℝ ∞ sbump p :=
    contDiffAt_const.sub (BlendAPI.switch.smooth.contDiffAt.comp _
      ((contDiffAt_const.mul (smooth_chi hχ)).sub contDiffAt_const))
  have he : ContDiffAt ℝ ∞ (fun q => efBlend μ (m⁻¹ • q)) p := by
    have ht : 9000 < χ (m⁻¹ • p) := by rw [chi_down]; exact (lt_div_iff₀ m_pos).mpr h
    exact (BlendAPI.smooth_efBlend (w := (μ, m⁻¹ • p)) hm ht).comp p (f := fun q => (μ, m⁻¹ • q))
      (contDiffAt_const.prodMk (contDiffAt_const.fun_smul contDiffAt_id))
  exact contDiffAt_id.add (hb.smul ((contDiffAt_const.fun_smul he).sub contDiffAt_id))

lemma smap_off (μ : ℝ) (h : 0.1 ≤ χ p) :
    smap μ =ᶠ[𝓝 p] id := by
  filter_upwards [continuous_chi.continuousAt.eventually
    (lt_mem_nhds ((by norm_num : (0.09 : ℝ) < 0.1).trans_le h))] with q hq
  rw [smap, sbump, BlendAPI.switch.high _ (by rlinear [hq]), sub_self, zero_smul, add_zero, id_eq]

lemma smap_on (μ : ℝ) (h : χ p < 0.04) :
    smap μ =ᶠ[𝓝 p] m • (fun q => efBlend μ (m⁻¹ • q)) := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds h)] with q hq
  rw [smap, sbump, BlendAPI.switch.low _ (by rlinear [hq]), sub_zero, one_smul,
    add_sub_cancel, Pi.smul_apply]

lemma smap_core (μ : ℝ) (g : X → MatX) (h : χ (m • p) < 0.04) :
    Coord.pullback (smap μ) g (m • p) =
      Coord.pullback (efBlend μ) (dilate m g) p := by
  have e := smap_on μ h
  have d : fderiv ℝ (smap μ) (m • p) = fderiv ℝ (efBlend μ) p := by
    rw [e.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
      smul_inv_smul₀ m_pos.ne', inv_smul_smul₀ m_pos.ne']
  rw [Coord.pullback, e.self_of_nhds, Pi.smul_apply, inv_smul_smul₀ m_pos.ne',
    Coord.pullback, dilate, jacmat, jacmat]
  simp only [pd, d]

/-! Shape of the displacement, including both signs of time. -/

def widenR (p : X) : ℝ :=
  blendA (p 0 / χ p) * (1 + 0.25 * frac p)

def radiusB (p : X) : ℝ := χ p + m * widenR p

omit [BlendAPI] in
lemma ratio_down (s : ℝ) :
    (m⁻¹ • p) 0 / (s / m) = p 0 / s := by
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, div_div_div_cancel_right₀ m_pos.ne']

omit [BlendAPI] in
lemma radius_down (p : X) :
    blendRadius (m⁻¹ • p) = radiusB p / m := by
  rw [blendRadius]
  rw [← χ, chi_down, ratio_down, radiusB, add_div, mul_div_cancel_left₀ _ m_pos.ne', widenR,
    frac, div_mul_eq_div_div, div_div_eq_mul_div]
  ring

omit [BlendAPI] in
lemma smap_diff (μ : ℝ) (p : X) :
    smap μ p - p =
      sbump p • tx ((blendB (p 0 / radiusB p) - 1) * lag μ (radiusB p))
        ((m * widenR p) • dir (sp p)) := by
  rw [smap, add_sub_cancel_left, efBlend, radius_down, ratio_down,
    sp_smul, dir_smul (inv_pos.mpr m_pos), ← tx_smul, smul_smul, mul_div_cancel₀ _ m_pos.ne',
    lag, mul_add, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ m_pos.ne',
    mul_left_comm m]
  have ex : radiusB p • dir (sp p) = sp p + (m * widenR p) • dir (sp p) := by
    rw [radiusB, add_smul, χ, rad_smul_dir]
  rw [ex, tx_add, tx_sp, add_sub_cancel_left]

lemma widenR_zero (h : 4 / 10 ≤ |p 0 / χ p|) : widenR p = 0 := by
  rw [widenR, BlendAPI.blendA_high h, zero_mul]

lemma smap_tail (μ : ℝ) (h : 4 / 10 ≤ |p 0 / χ p|) (hx : χ p < 0.04) :
    smap μ p = tx (p 0 + (blendB (p 0 / χ p) - 1) * lag μ (χ p)) (sp p) := by
  rw [← sub_add_cancel (smap μ p) p, smap_diff, sbump,
    BlendAPI.switch.low _ (by rlinear [hx]), radiusB, widenR_zero h, mul_zero, add_zero,
    zero_smul, sub_zero, one_smul]
  calc
    _ = tx _ 0 + tx (p 0) (sp p) := by rw [tx_sp]
    _ = _ := by rw [add_comm (tx _ _), ← tx_add, add_zero]

lemma smap_past (μ : ℝ) (hp : 0 < χ p)
    (hx : χ p < 0.04) (ht : χ p / 2 ≤ p 0) :
    smap μ =ᶠ[𝓝 p] id := by
  have h : 4 / 10 < p 0 / χ p := by rw [lt_div_iff₀ hp]; rlinear [ht, hp]
  have hc : ContinuousAt (fun q : X => q 0 / χ q) p :=
    continuous_time.continuousAt.div continuous_chi.continuousAt hp.ne'
  filter_upwards [hc.eventually
      (lt_mem_nhds h), continuous_chi.continuousAt.eventually (gt_mem_nhds hx)] with q hq hx
  rw [smap_tail μ (hq.le.trans (le_abs_self _)) hx,
    BlendAPI.blendB_high hq.le, sub_self, zero_mul, add_zero, tx_sp, id_eq]

omit [Request] [Design] [Moment] in
lemma blend_negative (s : ℝ) (h : s ≤ -(4 / 10)) : blendB s = -1 := by
  rw [← neg_neg s, blendB_neg, BlendAPI.blendB_high (by rlinear [h])]

lemma smap_future (μ : ℝ) (hp : 0 < χ p)
    (hx : χ p < 0.04) (ht : p 0 ≤ -(χ p / 2)) :
    smap μ =ᶠ[𝓝 p] slide (-2) μ := by
  have h : p 0 / χ p < -(4 / 10) := by rw [div_lt_iff₀ hp]; rlinear [ht, hp]
  have hc : ContinuousAt (fun q : X => q 0 / χ q) p :=
    continuous_time.continuousAt.div continuous_chi.continuousAt hp.ne'
  filter_upwards [hc.eventually
      (gt_mem_nhds h), continuous_chi.continuousAt.eventually (gt_mem_nhds hx)] with q hq hx
  rw [smap_tail μ (by rlinear [hq]) hx,
    blend_negative _ hq.le, show (-1 : ℝ) - 1 = -2 by norm_num, slide, add_ds]

end

/-!
## Exterior coordinate estimates

Softness at unlimited core radii: small displacement, through all
jets on the radial scale. We need this even at unlimited times. The
ratio time / radius may be very large; it appears through switches
which are then locally constant.
-/

section

section
variable {x : Hy X}

/-! ## Switches -/

private lemma patch_tails {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    {K a b : ℝ} (lo : ∀ t < -K, f t = a) (hi : ∀ t > K, f t = b)
    {u : Hy (X → ℝ)} (cts : Ev (ContinuousAt u x))
    (main : u x ≲ 1 → Patch .base x (χ x) 1 u) :
    Patch .base x (χ x) 1 (f ∘ u) := by
  by_cases h : Ev (u x < -K)
  · exact (Patch.fixed a).congr (filter_all _ =>
      ((¡cts).eventually (gt_mem_nhds ¡h)).mono fun _ => lo _)
  by_cases k : Ev (K < u x)
  · exact (Patch.fixed b).congr (filter_all _ =>
      ((¡cts).eventually (lt_mem_nhds ¡k)).mono fun _ => hi _)
  exact (main (by ugrow [h, k])).post_smooth sm

variable [Request] [Design] [Scene]

private lemma patch_ratio (hx : Outer x) {ρ : Hy (X → ℝ)}
    (pr : Patch .base x (χ x) (χ x) ρ) (cr : ρ x ≐ χ x)
    {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    {K a b : ℝ} (lo : ∀ t < -K, f t = a) (hi : ∀ t > K, f t = b) :
    Patch .base x (χ x) 1 (fun q => f (q 0 / ρ q)) := by
  refine patch_tails (u := fun q => q 0 / ρ q) sm lo hi ?_ ?_
  · have hn : Ev (ρ x ≠ 0) := by ugrow [cr, hx.nz]
    exact filter_all _ => continuous_time.continuousAt.div (¡(pr.cd hx.nz 0)).continuousAt ¡hn
  · intro h
    have ht : x 0 ≲ χ x := by ugrow [h, cr, hx.nz]
    exact ((Patch.time ht (.refl _)).div pr hx.nz (Budget.base.of_bound cr.2)).mono
      (by ugrow [])

variable [BlendAPI]

lemma patch_cbump (hx : Outer x) : Patch .base x (χ x) 1 cbump := by
  have hr : Patch .base x (χ x) 1 (fun q => switchFn (χ q / buffer - 1.2)) := by
    by_cases h : Ev (2 * buffer < χ x)
    · exact (Patch.fixed 1).congr (h.mono fun h => cswitch_high h)
    have hb : Ev (0 < buffer) := .of_forall buffer_pos
    have hq := (Patch.chi hx.pos).div (Patch.const_real buffer) (by ugrow [hb]) (.refl _)
    exact ((hq.mono (by ugrow [h, hx.pos])).sub (.fixed 1.2)).post_smooth BlendAPI.switch.smooth
  have ht := patch_ratio (f := fun t => blendA (t / 10 ^ 12)) (K := 10 ^ 12)
    hx (Patch.chi hx.pos) (.refl _)
    (BlendAPI.smooth_blendA.comp (contDiff_id.div_const _))
    (fun _ h => BlendAPI.blendA_high (by rlinear [h]))
    (fun _ h => BlendAPI.blendA_high (by rlinear [h]))
  exact (hr.mul ht).mono (by ugrow [])

lemma patch_sbump (hx : Outer x) : Patch .base x (χ x) 1 sbump :=
  (Patch.fixed 1).sub (((((Patch.chi hx.pos).scale 10).mono (by ugrow [hx.finite])).sub
    (.fixed 0.3)).post_smooth BlendAPI.switch.smooth)

/-! ## The seed blend -/

lemma patch_widen (hx : Outer x) : Patch .base x (χ x) 1 widenR := by
  have ha := patch_ratio hx (Patch.chi hx.pos) (.refl _) BlendAPI.smooth_blendA (K := 1)
    (fun _ h => BlendAPI.blendA_high (by rlinear [h]))
    (fun _ h => BlendAPI.blendA_high (by rlinear [h]))
  have hb := (Patch.fixed 1).add (((patch_frac hx.pos).scale 0.25).mono (by ugrow [hx.frac_tiny]))
  exact (ha.mul hb).mono (by ugrow [])

lemma patch_smap (hx : Outer x) {μ : Hy ℝ} (hm : μ ≲ 1) :
    Patch .base x (χ x) (fee x) (smap μ - id) := by
  have hw := (patch_widen hx).scale m
  have hr : Patch .base x (χ x) (χ x) radiusB :=
    (Patch.chi hx.pos).add (hw.mono (by ugrow [hx.large]))
  have hd : radiusB x - χ x ≺ χ x := by
    simp only [radiusB, add_sub_cancel_left]
    ugrow [hx.large, (patch_widen hx).val₀]
  have hb := (patch_ratio hx hr (by ugrow [hd]) BlendAPI.smooth_blendB (K := 1)
    (fun _ h => blend_negative _ (by rlinear [h]))
    (fun _ h => BlendAPI.blendB_high (by rlinear [h]))).sub (.fixed 1)
  have ht := hb.mul (patch_lag hx hm hr hd)
  have hs := hw.smul (Patch.angular hx.pos)
  exact (((patch_sbump hx).smul (ht.tx (hs.mono (by ugrow [m_fee x])))).mono (by ugrow [])).eq
    (.of_forall (smap_diff μ))

/-! ## Applying with the mass parameter -/

namespace Model

variable {δ : ℝ} {r : Hy Backdrop} (H : Model δ r)
include H

lemma patch_seed_shift [Sparse] (hx : Outer x) :
    Patch bh x (χ x) m (smap r.mass - id) :=
  ((patch_smap hx H.mass_bdd).weaken bh).mono hx.fee_bound

lemma soft_seed (hx : Outer x) : Soft x (smap r.mass) := by
  refine ⟨hx.finite, ⟨_, hx.fee_tiny, patch_smap hx H.mass_bdd⟩, ?_⟩
  have hm : Ev (r.mass ≤ 2) := closed
    (Nearby.widen H.mass (.of_forall le_rfl) (by norm_num))
  have hc : Ev (9000 * m < χ x) := by ugrow [hx.large, hx.pos]
  exact filter_all _ =>
    (continuous_chi.continuousAt.eventually (lt_mem_nhds ¡hc)).mono fun _ => smooth_smap ¡hm

/-! ## Normal map and cap blend -/

variable [NormalAPI]

lemma soft_n (hx : Outer x) (hz : ‖x‖ ≲ χ x) : Soft x (nmap r) := by
  refine ⟨hx.finite, ⟨_, ?_, H.n_radial hx.finite hz⟩,
    H.n_smooth.mono fun h => Eventually.of_forall fun _ => h.contDiffAt⟩
  ugrow [feeN_tiny, hx.nz]

omit H [NormalAPI] in
lemma cutoff (hx : Outer x) {b : Budget} {A : Hy ℝ}
    (h : Patch b x (χ x) A (nmap r - id)) :
    Patch b x (χ x) A (cmap r - id) :=
  ((((patch_cbump hx).weaken b).smul h).mono (by ugrow [])).eq (.of_forall fun _ =>
    add_sub_cancel_left ..)

lemma soft_cap (hx : Outer x) : Soft x (cmap r) := by
  by_cases h : Ev (10 ^ 12 * χ x < |x 0|)
  · exact (Soft.id hx.finite hx.nz).congr (filter_all _ => cmap_off _ ¡(hx.pos) ¡h)
  obtain ⟨_, hd, hp⟩ := (H.soft_n hx (point_bound₀ (.refl _) (by ugrow [h]))).small
  refine ⟨hx.finite, ⟨_, hd, cutoff hx hp⟩, ?_⟩
  exact filter_all _ =>
    (continuous_chi.continuousAt.eventually (lt_mem_nhds ¡(hx.pos))).mono fun _ hz =>
      contDiffAt_id.add ((smooth_cbump hz).smul ((¡(H.n_smooth)).contDiffAt.sub contDiffAt_id))

variable [Gauge.API]

variable [Canvas.API] [EmptyAPI]

/-! ## Outer limiting properties -/

lemma cap_outer : Delay.FarWorld (cap r) := by
  have hd : Delay.FarWorld r.g := by
    refine ⟨?_, H.world.ann_limit, H.world.macro_limit⟩
    intro p hl hp
    have ht : Ev (m * (2 - 2 * δ) ≤ χ p) := by
      change m ≺ χ p at hl
      ugrow [hl, chi_nonneg p]
    exact filter_all _ => (¡(H.world.solution)) _ ⟨¡ht, ¡hp⟩
  simp only [cap_def]
  refine hd.act _ (fun _ hx _ => H.soft_cap hx) fun _ _ h => ?_
  exact h.mono fun h =>
    cmap_of_nmap _ (nmap_far _ (.inl ((by norm_num : (0.04 : ℝ) ≤ 0.8).trans h.le)))

lemma seed_outer : Delay.FarWorld (seed r) := by
  simp only [seed_def]
  exact H.cap_outer.act _ (fun _ hx _ => H.soft_seed hx) fun _ _ h =>
    h.mono fun h => smap_off _ ((by norm_num : (0.1 : ℝ) ≤ 0.8).trans h.le)

end Model
end

/-! ## Core seams -/

variable [Request] [Design]
section
variable [Moment]

lemma up_cont : Continuous (fun p : X => m • p) := continuous_id'.const_smul m

lemma core_def (g : X → MatX) (p : X) :
    corePhysical g p = phys 1 g (m • p) := by
  rw [corePhysical, phys, phys, factor, factor, one_mul, sp_smul, rad_smul, abs_of_pos m_pos]
  rfl

variable [BlendAPI] [Gauge.API]

lemma cap_buffer (r : Backdrop) {p : X} (hp : χ p ≤ buffer) :
    cap r =ᶠ[𝓝 p] r.g := by
  rw [cap_def]
  exact inside_act_id (cmap_near r hp) _

lemma cap_buffer_core (r : Backdrop) {p : X} (hp : m * χ p ≤ buffer) :
    corePhysical (cap r) =ᶠ[𝓝 p] corePhysical r.g := by
  have h := cap_buffer r ((chi_up p).trans_le hp)
  filter_upwards [(up_cont.tendsto p).eventually h] with q hq
  rw [core_def, core_def, phys, phys, hq]

omit [Request] [Design] [Gauge.API] [Moment] in
lemma n_off (r : Backdrop) {p : X} (hp : 0.1 ≤ χ p) :
    nmap r =ᶠ[𝓝 p] id :=
  nmap_far _ (.inl ((by norm_num : (0.04 : ℝ) ≤ 0.1).trans hp))

lemma cap_off (r : Backdrop) {p : X} (hp : 0.1 ≤ χ p) :
    cap r =ᶠ[𝓝 p] r.g := by
  rw [cap_def]
  exact inside_act_id (cmap_of_nmap _ (n_off _ hp)) _

omit [Request] [Design] [Moment] in
lemma filled_off (r : Backdrop) {p : X} (hp : 0.1 ≤ χ p) :
    filled r =ᶠ[𝓝 p] r.fill := inside_act_id (n_off _ hp) _

lemma seed_off (r : Backdrop) {p : X} (hp : 0.1 ≤ χ p) :
    seed r =ᶠ[𝓝 p] cap r := by
  rw [seed_def]
  exact inside_act_id (smap_off _ hp) _

omit [Gauge.API] in
lemma seed_core (r : Backdrop) {p : X} (hp : m * χ p ≤ 0.03) :
    corePhysical (seed r) =ᶠ[𝓝 p]
      Coord.pullback (efBlend r.mass) (corePhysical (cap r)) := by
  have h : χ (m • p) < 0.04 := ((chi_up p).trans_le hp).trans_lt (by norm_num)
  rw [seed_def]
  filter_upwards [(continuous_chi.comp up_cont).continuousAt.eventually
    (gt_mem_nhds h)] with q hq
  rw [core_def, (inside_phys _ _ (hq.trans (by norm_num))).self_of_nhds, smap_core _ _ hq,
    Coord.pullback, Coord.pullback, core_def]
  rfl

end

variable [Scene]

lemma buffer_large : m ≺ buffer := by
  unfold buffer
  ugrow [M_tiny, ev_M_pos, ev_m_pos]

lemma ev_buffer_pos : Ev (0 < buffer) := .of_forall buffer_pos

variable [BlendAPI] [Gauge.API]

lemma cap_limited {r : Hy Backdrop} {p : Hy X} (hp : χ p ≲ 1) :
    Ev (corePhysical (cap r) =ᶠ[𝓝 p] corePhysical r.g) :=
  (show Ev (m * χ p ≤ buffer) by ugrow [buffer_large, ev_buffer_pos, hp]).mono
    fun h => cap_buffer_core _ h

variable [Canvas.API] [EmptyAPI] [NormalAPI]

lemma Model.cap_world {δ : ℝ} {r : Hy Backdrop} (H : Model δ r) :
    World δ (cap r) where
  solution := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    by_cases h : χ p ≲ m
    · have hc : Ev (χ p ≤ buffer) := by ugrow [buffer_large, ev_buffer_pos, h]
      exact filter_all _ => Canvas.API.solution_congr ((¡(H.world.solution)) p ¡hp)
        (cap_buffer _ ¡hc).symm
    · exact H.cap_outer.solution h (hp.mono fun h => h.2)
  ring_limit {p} hp := by
    have he := cap_limited (r := r) (chi_bound_of_le (ev_and.mp hp).2)
    have e : Ev (‖corePhysical (cap r) p - schw p‖ = ‖corePhysical r.g p - schw p‖) :=
      he.mono fun h => by rw [h.self_of_nhds]
    ugrow [H.world.ring_limit hp, e]
  ring_bounded := by
    have hd : Ev (m * 3.4 ≤ buffer) := by ugrow [buffer_large, ev_buffer_pos]
    filter_upwards [H.world.ring_bounded, hd] with _ h hd
    obtain ⟨B, hB⟩ := h
    refine ⟨B, fun p hp hq => ?_⟩
    rw [jnorm_congr (cap_buffer_core _ ((mul_le_mul_of_nonneg_left hq m_pos.le).trans hd))]
    exact hB p hp hq
  core_limit hl hp hq := by
    obtain ⟨_, hd, h⟩ := H.world.core_limit hl hp hq
    exact ⟨_, hd, h.congr ((cap_limited hp).mono fun e => e.sub .rfl)⟩
  ann_limit := H.cap_outer.ann_limit
  macro_limit := H.cap_outer.macro_limit

end

/-!
## Sector comparisons

Track the leading mass as we change coordinates.

* On comparison cones we show that the cap and centered gauges are
  sufficiently close even where the cap cutoff is active. This comes
  from an improved bound on the **linear** part at zero.
* On the sector facing the second seed exit we additionally pick up
  a shear from the blend. This changes only the cross term; time
  reversal will recover the original mass convention.
-/

section

variable [Request] [Design] [Scene]

/-! ## Comparison regions -/

structure Cone (x : Hy X) (radius width ratio : ℝ) : Prop where
  beyond : m ≺[bh] χ x
  radial : Ev (χ x ≤ radius)
  time : Ev (|x 0| ≤ width)
  slope : Ev (|x 0| ≤ ratio * χ x)
  small : radius < 1

abbrev InputCone (x : Hy X) := Cone x 0.2 0.5 (10 ^ 10)
abbrev CapCone (x : Hy X) := Cone x 0.15 0.025 (5 * 10 ^ 9)
abbrev SeedCone (x : Hy X) := Cone x 0.11 0.015 (2 * 10 ^ 9)

variable {x y : Hy X}

namespace Cone

variable {c t k C T K : ℝ}

lemma inside (hx : Cone x c t k) : Ev (χ x < 1) := looser hx.radial hx.small

lemma one (hx : Cone x c t k) : Ev (χ x ≤ 1) := closed hx.inside

lemma outer (hx : Cone x c t k) : Outer x := .one (by ugrow [hx.beyond]) hx.one

lemma finite (hx : Cone x c t k) : χ x ≲ 1 := hx.outer.finite

lemma norm (hx : Cone x c t k) : ‖x‖ ≲ χ x :=
  point_bound₀ (.refl _) (by ugrow [hx.slope])

lemma tube (hx : Cone x c t k) : Ev (x ∈ Canvas.tube t) := tube_bounds.mpr ⟨hx.outer.wall, hx.time⟩

lemma grow (hx : Cone x c t k) (hy : Nearby x y)
    (hc : c < C := by norm_num) (ht : t < T := by norm_num) (hk : k < K := by norm_num)
    (h : C < 1 := by norm_num) :
    Cone y C T K where
  beyond := by ugrow [hx.beyond, hy.down]
  radial := closed (hy.chi_lt hx.radial hc)
  time := closed (hy.time_lt hx.finite hx.time ht)
  slope := (hy.slope hx.slope hk).mono fun h => h.le
  small := h

lemma flip (hx : Cone x c t k) : Cone (timeFlip x) c t k := by
  constructor
  · simpa only [chi_flip] using hx.beyond
  · simpa only [chi_flip] using hx.radial
  · simpa only [timeFlip_coord, abs_neg] using hx.time
  · simpa only [chi_flip, timeFlip_coord, abs_neg] using hx.slope
  · exact hx.small

lemma self_near (hx : Cone x c t k) : Nearby x x :=
  ⟨by simp only [sub_self, norm_zero]; ugrow [hx.outer.nz]⟩

lemma larger (hx : SeedCone x) : CapCone x := hx.grow hx.self_near

end Cone

namespace Model

variable [BlendAPI] [NormalAPI]

variable {δ : ℝ} {r : Hy Backdrop} (H : Model δ r)
include H

/-! ## Cost of cap gauge on comparison cones -/

lemma n_gain (hx : CapCone x) {B : Hy ℝ}
    (hm : m ≲[bh] B) (hc : M ^ (0.41 : ℝ) * χ x ≲[bh] B) :
    Patch bh x (χ x) (B * χ x) (nmap r - id) :=
  H.n_second hx.finite hx.norm hc hm

lemma cap_gain (hx : CapCone x) :
    Patch bh x (χ x) (χ x * χ x) (cmap r - id) :=
  cutoff hx.outer (H.n_gain hx (by ugrow [hx.beyond]) (by ugrow [M_tiny, ev_M_pos]))

lemma cutoff_loss (hx : CapCone x) :
    Patch bh x (χ x) (m * χ x) (cmap r - nmap r) := by
  by_cases h : Ev (2 * buffer < χ x)
  · apply Patch.zero.congr
    filter_upwards [h, hx.slope, hx.outer.pos] with _ h hs hp
    filter_upwards [cmap_on r h (by rlinear [hs, hp])] with q hq
    rw [Pi.sub_apply, hq, sub_self]
  have hc : χ x ≲ buffer := by ugrow [h, hx.outer.pos]
  unfold buffer at hc
  have hn := H.n_gain hx (.refl _) (by ugrow [hc, M_tiny, ev_M_pos])
  exact (cutoff hx.outer hn).trans hn.swap

/-! ## Cap comparison -/

omit [BlendAPI] [NormalAPI] in
lemma input_leads (hx : InputCone x) :
    Leads x (phys 1 r.g) (phys 1 r.fill) 1 r.mass :=
  leads_one_iff.mpr (H.leading (hx.radial.and (hx.time.and hx.slope)) hx.beyond)

variable [Canvas.API] [EmptyAPI]

lemma gauge_fill (hx : CapCone x) :
    Patch bh x (χ x) m (Coord.pullback (cmap r) (phys 1 r.fill) - phys 1 (filled r)) := by
  have hc := H.soft_cap hx.outer
  have hn := H.soft_n hx.outer hx.norm
  have hp := hc.reg.pullback_diff hn.reg (H.cutoff_loss hx) (fun _ hz =>
    let hd : InputCone _ := hx.grow (hc.near.between hn.near hz)
    ((H.orig_patch hd.tube hx.finite).phys hd.one hx.finite).weaken bh)
  exact (hp.mono (by ugrow [])).congr ((inside_phys_ev _ _ hx.inside).mono
    fun h => EventuallyEq.rfl.sub h)

lemma cap_leads (hx : CapCone x) :
    Leads x (phys 1 (cap r)) (phys 1 (filled r)) 1 r.mass := by
  have hs := H.soft_cap hx.outer
  have hi := H.input_leads (hx.grow hs.near)
  simp only [cap_def]
  refine (hi.deform hs H.mass_bdd (H.cap_gain hx) ?_ ?_).congr (inside_phys_ev _ _ hx.inside)
  · ugrow [hx.outer.frac_mul, m_err x]
  · simpa only [sub_self, sub_zero] using (H.gauge_fill hx).mono (bh.of_bound (m_err x))

lemma cap_bound (hx : CapCone x) :
    Patch bh x (χ x) (frac x) (phys 1 (cap r) - phys 1 (filled r)) :=
  (H.cap_leads hx).compare hx.outer H.mass_bdd

/-! ## Seed comparison -/

variable [Gauge.API]

lemma filled_eta (hx : CapCone x) :
    Patch bh x (χ x) (χ x) (phys 1 (filled r) - fun _ => η) :=
  H.lined.eta_bound hx.one (weaker hx.time) hx.norm

variable [Sparse]

lemma seed_bound (hx : SeedCone x) :
    Patch bh x (χ x) (frac x) (phys 1 (seed r) - phys 1 (filled r)) := by
  have hs := H.soft_seed hx.outer
  have hp := (hs.pullback (H.cap_bound (hx.grow hs.near))).mono
    (bh.of_bound hs.near.frac_same.1)
  simp only [pullback_sub] at hp
  simp only [seed_def]
  refine (hp.trans ?_).congr ((inside_phys_ev _ _ hx.inside).mono fun h => h.sub .rfl)
  refine (hs.reg.pullback_sub (A := 1) (H.patch_seed_shift hx.outer) ?_).mono
    (by unfold frac; ugrow [])
  intro z hz
  have hy : CapCone z := hx.grow (hs.near.along_rev hz)
  exact ((H.lined.patch (tube_mono hy.tube) hx.finite).phys hy.one hx.finite).weaken bh

lemma seed_future (hx : SeedCone x) (hc : Ev (χ x < 0.04)) (ht : Ev (x 0 ≤ -(χ x / 2))) :
    Leads x (phys 1 (seed r)) (phys 1 (filled r)) (-1) r.mass := by
  have hs := H.soft_seed hx.outer
  have hp := H.cap_leads (hx.grow hs.near)
  simp only [seed_def]
  rw [show (-1 : ℝ) = 1 + -2 by norm_num]
  exact (hp.shear_change hs H.mass_bdd _ (H.patch_seed_shift hx.outer)
    (patch_slide_jac _ hx.outer H.mass_bdd
      (filter_all _ => smap_future _ ¡(hx.outer.pos) ¡hc ¡ht)) (fun _ hz =>
        H.filled_eta (hx.grow (hs.near.along_rev hz)))).congr (inside_phys_ev _ _ hx.inside)

omit [Sparse] in
lemma seed_past (hx : SeedCone x) (hc : Ev (χ x < 0.04)) (ht : Ev (χ x / 2 ≤ x 0)) :
    Leads x (phys 1 (seed r)) (phys 1 (filled r)) 1 r.mass := by
  simp only [seed_def]
  refine (H.cap_leads hx.larger).congr ?_
  filter_upwards [hx.outer.pos, hc, ht] with _ hp hc ht
  filter_upwards [inside_act_id (smap_past r.mass hp hc ht) (cap r)] with q hq
  rw [phys, phys, hq]

end Model

/-! ## Putting both ends together -/

structure Rough (g f : Hy (X → MatX)) : Prop where
  bound {p : Hy X} (hp : SeedCone p) :
    Patch bh p (χ p) (frac p) (phys 1 g - phys 1 f)
  far {p : Hy X} : Ev (p ∈ Canvas.tube 0.5 ∧ 0.1 ≤ χ p) → AllJetAt bh m (g - f) p

structure Comparison (g f : Hy (X → MatX)) (μ : Hy ℝ) : Prop extends Rough g f where
  leading {p : Hy X} (hp : SeedCone p) (hc : Ev (χ p < 0.04)) (ht : Ev (χ p / 2 ≤ p 0)) :
    Leads p (phys 1 g) (phys 1 f) 1 μ

lemma Rough.flipped {g f : Hy (X → MatX)} (h : Rough g f) :
    Rough (rev g) (rev f) where
  bound hp := by
    simpa only [rev_sub, ← phys_rev, frac, chi_flip] using (h.bound hp.flip).rev
  far hp := by
    simp only [← rev_sub]
    obtain ⟨ht, hr⟩ := ev_and.mp hp
    exact jet_rev (h.far ((tube_flip ht).and (by simpa only [chi_flip] using hr)))

namespace Model

variable [BlendAPI] [NormalAPI] [Sparse] [Canvas.API] [EmptyAPI] [Gauge.API]
variable {δ : ℝ} {r : Hy Backdrop} (H : Model δ r)
include H

omit [Sparse] in
lemma cap_comparison : Comparison (cap r) (filled r) r.mass where
  bound hp := H.cap_bound hp.larger
  leading hp _ _ := H.cap_leads hp.larger
  far hp := (H.far hp).congr (filter_all _ =>
    (cap_off _ (¡hp).2).sub (filled_off _ (¡hp).2))

lemma seed_comparison : Comparison (seed r) (filled r) r.mass where
  bound := H.seed_bound
  leading := H.seed_past
  far hp := (H.cap_comparison.far hp).congr (filter_all _ => (seed_off _ (¡hp).2).sub .rfl)

lemma flipped_comparison : Comparison (rev (seed r)) (rev (filled r)) r.mass := by
  refine ⟨H.seed_comparison.toRough.flipped, ?_⟩
  intro p hp hc ht
  simpa only [neg_neg, ← phys_rev] using
    (H.seed_future hp.flip (by simpa only [chi_flip])
      (by simpa only [timeFlip_coord, chi_flip, neg_le_neg_iff])).rev

end Model

/-! ## Returning to macroscopic comparisons -/

lemma central_cone (hx : Ev (x ∈ central)) (hs : Ev (|x 0| ≤ 10 ^ 9 * χ x))
    (hl : m ≺[bh] χ x) : SeedCone x where
  beyond := hl
  radial := central_radius hx
  time := central_time hx
  slope := hs.mono fun h => by rlinear [h]
  small := by norm_num

namespace Comparison

variable {g f : Hy (X → MatX)} {μ : Hy ℝ} (h : Comparison g f μ)
include h

lemma annular (hx : Ev (x ∈ central ∧ |x 0| ≤ 10 ^ 9 * χ x))
    (hl : m ≺[bh] χ x) :
    Patch bh x (χ x) (frac x) (phys 1 g - phys 1 f) :=
  let ⟨hc, hs⟩ := ev_and.mp hx
  h.bound (central_cone hc hs hl)

lemma outgoing (hx : Ev (x ∈ central ∧ χ x / 2 ≤ x 0 ∧ x 0 ≤ 10 ^ 9 * χ x))
    (hl : m ≺[bh] χ x) :
    Patch bh x (χ x) (err x) (phys 1 g - phys 1 f - massFront μ) := by
  obtain ⟨hc, hs⟩ := ev_and.mp hx
  have ht : Ev (χ x ≤ 0.03) := central_radius hc
  exact leads_one_iff.mp (h.leading (central_cone hc (hs.mono fun h => by rlinear [h]) hl)
    (looser ht) (ev_and.mp hs).1)

lemma macro_diff [Sparse] [Canvas.API] (hx : Ev (x ∈ short ∧ r0 / 1000 ≤ χ x)) :
    AllJetAt b0 m (g - f) x := by
  obtain ⟨hs, hr⟩ := ev_and.mp hx
  have ht : Ev (|x 0| ≤ 0.015) := short_time hs
  by_cases hc : Ev (0.1 ≤ χ x)
  · exact (h.far ((short_tube hs).and hc)).mono_budget bh_le_b0
  have hc' : Ev (χ x < 0.1) := by ugrow [hc]
  have ha : SeedCone x :=
    ⟨by ugrow [hr, ev_r0_pos, m_r0], weaker (closed hc'), ht,
      hx.mono fun h => by rlinear [h.1.1, h.2], by norm_num⟩
  have hl : 1 ≲[b0] χ x := by ugrow [hr, ev_r0_pos, same_r0]
  exact (((h.bound ha).of_phys_sub ha.one ha.finite).relax bh_le_b0).jet hl |>.mono
    (by unfold frac; ugrow [hl])

end Comparison

end

/-! ## Assembly -/

variable [Request] [Design] [Scene]
variable [Sparse] [Canvas.API]

lemma Comparison.align {g f : Hy (X → MatX)} {b : Hy (X → ℝ)} {μ : Hy ℝ}
    (h : Comparison g f μ) (line : Lined f b) :
    Alignment g f b μ where
  fill_basic := ev_forall.mpr fun _ => ev_imp.mpr fun hx => line.basic (short_tube hx)
  fill_close hx := line.close (short_tube hx)
  centered := line.centered
  gauss_cost := line.cost
  residual := line.residual
  far := h.macro_diff
  annular := h.annular
  leading := h.outgoing

variable [Gauge.API] [EmptyAPI] [BlendAPI] [NormalAPI]

lemma Model.result {δ : ℝ} {r : Hy Backdrop} (H : Model δ r) (st : Hy (Use → Station)) :
    Result δ r (stage r st) where
  N_small := H.N_small
  N_zero := by simp only [N_def]; exact H.n_zero
  N_far := by
    simp only [N_def]
    exact .of_forall fun _ hp => inside_ident (n_off _ (by rlinear [hp]))
  cap_far := .of_forall fun _ hp => cap_off _ (by rlinear [hp])
  cap_near := .of_forall fun _ => cap_buffer _
  world := H.cap_world
  same_far := .of_forall fun _ hp => (seed_off _ (by rlinear [hp])).symm
  seed_blend := .of_forall fun _ _ => seed_core _
  seed_solution := H.seed_outer.solution
  alignment u := by
    simp only [stage, N_def]
    match u with
    | .cap => exact H.cap_comparison.align H.lined
    | .seed .past => exact H.seed_comparison.align H.lined
    | .seed .future => exact H.flipped_comparison.align H.lined.rev

public theorem transform_api : TransformAPI where
  result := Model.result

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Map.transform_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
