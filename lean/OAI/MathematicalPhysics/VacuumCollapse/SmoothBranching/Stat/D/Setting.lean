module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Plot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Splitting into frequency sectors (V.D1)

Spacetime frequency split in the normal form. Main formulas
`Valid.split`, `Valid.emits_gen`: for actual unit frequencies,
writing `P` for an annular projection,

    P = ell E + Σ R Uᵀ
    ell lift = (τ - gen) R

Here `ell` is the principal symbol at frequency `(τ,ξ)`; sum over
the two branches. `U` and `gen` are purely spatial-frequency symbols.

The setting has sharp geometry without the time compression. We first
construct homogeneous symbols without compression or annular localization.
By normalizing directions and taking standard part we then easily get
estimates with all derivatives, even when cost comparisons use a
larger budget to accommodate compression.

* `selector` homogeneous conic cutoff to one characteristic sheet, in
  **natural** time coordinates. The frequency-dependent pieces we put
  together using these cutoffs may be singular off their sectors.
* `buffer` and `wide`: spatial frequency annuli broad enough to capture
  the spatial projection of those cones restricted to **actual**
  (time-compressed) unit frequencies.
* `disp`: putting the phases into standard form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Setting

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Render Micro _root_.Matrix _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section
open scoped RealArith

variable (s : Setting) (σ : Bool) (k : V 4)

/-- Frequency displacement in natural time. -/
def delta : ℝ := k 0 - s.branch σ (sp k)

def window (x : ℝ) : ℝ :=
  Real.smoothTransition (2 + 4*x) * Real.smoothTransition (2 - 4*x)

def selector : ℝ :=
  if s.delta (!σ) k = 0 then 0 else window (s.delta σ k / s.delta (!σ) k)

/-- Elliptic sector. -/
def elliptic : ℝ := 1 - ∑ σ, s.selector σ k

theorem delta_smul {a : ℝ} (ha : 0 ≤ a) :
    s.delta σ (a • k) = a * s.delta σ k := by
  rw [delta, sp_smul, branch_smul _ _ _ ha, delta, Pi.smul_apply, smul_eq_mul, mul_sub]

theorem selector_smul {a : ℝ} (ha : 0 < a) :
    s.selector σ (a • k) = s.selector σ k := by
  simp [selector, delta_smul _ _ _ ha.le, ha.ne', mul_div_mul_left _ _ ha.ne']

theorem elliptic_smul {a : ℝ} (ha : 0 < a) :
    s.elliptic (a • k) = s.elliptic k := by
  simp only [elliptic, selector_smul _ _ _ ha]

theorem window_zero {x : ℝ} (h : 1/2 ≤ |x|) : window x = 0 := by
  rcases le_abs.mp h with h | h
  · rw [window, Real.smoothTransition.zero_of_nonpos (show 2 - 4*x ≤ 0 by rarith [h]), mul_zero]
  · rw [window, Real.smoothTransition.zero_of_nonpos (show 2 + 4*x ≤ 0 by rarith [h]), zero_mul]

theorem window_one {x : ℝ} (h : |x| ≤ 1/4) : window x = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    <;> rarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem window_cd : ContDiff ℝ ∞ window :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

variable {s k σ}

theorem selector_zero (h : |s.delta (!σ) k| ≤ 2 * |s.delta σ k|) :
    s.selector σ k = 0 := by
  unfold selector
  split
  · rfl
  rename_i hn
  apply window_zero
  rw [abs_div, le_div_iff₀ (abs_pos.mpr hn)]
  rarith [h]

theorem selector_one (h : 4 * |s.delta σ k| < |s.delta (!σ) k|) :
    s.selector σ k = 1 := by
  have hp : 0 < |s.delta (!σ) k| := lt_of_le_of_lt (by positivity) h
  rw [selector, ite_eq_right (abs_pos.mp hp)]
  apply window_one
  rw [abs_div, div_le_iff₀ hp]
  rarith [h]

theorem elliptic_zero (h : 4 * |s.delta σ k| < |s.delta (!σ) k|) :
    s.elliptic k = 0 := by
  have he : s.selector (!σ) k = 0 := selector_zero (by
    rw [Bool.not_not]
    rarith [h, abs_nonneg (s.delta σ k)])
  have ho := selector_one h
  cases σ <;> simp only [Bool.not_false, Bool.not_true] at he <;>
    simp [elliptic, he, ho]

/-- Nondegeneracy region for the branch. -/
structure Zone (s : Setting) (σ : Bool) (k : V 4) : Prop where
  spatial : sp k ≠ 0
  away : s.delta (!σ) k ≠ 0

theorem branch_zero (s : Setting) (σ : Bool) : s.branch σ 0 = 0 := by
  simpa using branch_smul s σ 0 (le_refl 0)

theorem delta_eq (h : sp k = 0) :
    s.delta σ k = s.delta (!σ) k := by simp [delta, h, branch_zero]

theorem Valid.zone (h : s.Valid) (hk : k ≠ 0)
    (hz : s.delta σ k = 0) : s.Zone σ k := by
  rw [delta, sub_eq_zero] at hz
  have hn : sp k ≠ 0 := by
    intro e
    apply hk
    rw [← tx_sp k, hz, e, branch_zero]
    simp
  refine ⟨hn, ?_⟩
  rw [delta, hz]
  refine sub_ne_zero.mpr ?_
  cases σ
  · exact (h.distinct hn).ne
  · exact (h.distinct hn).ne'

theorem sector (h : s.Valid) (hk : k ≠ 0)
    (he : 2 * |s.delta σ k| ≤ |s.delta (!σ) k|) :
    s.Zone σ k := by
  by_cases hz : s.delta σ k = 0
  · exact h.zone hk hz
  have hp := abs_pos.mpr hz
  have hl : |s.delta σ k| < |s.delta (!σ) k| := by rarith [he, hp]
  exact ⟨fun e => hl.ne (congrArg _ (delta_eq e)), abs_pos.mp (hp.trans hl)⟩

theorem selector_support (h : s.selector σ k ≠ 0) :
    2 * |s.delta σ k| ≤ |s.delta (!σ) k| :=
  (not_le.mp fun e => h (selector_zero e)).le

theorem covector (s : Setting) (σ : Bool) (k : V 4) :
    s.W *ᵥ k = s.key σ (sp k) + s.delta σ k • s.normal := by
  simpa only [tx_sp, delta] using s.root_offset σ (sp k) (k 0)

open EAlg (quadChar)

theorem Valid.sheet (h : s.Valid)
    (hz : quadChar s.arg.g0 (s.W *ᵥ k) = 0) :
    ∃ σ, s.delta σ k = 0 := by
  rw [← tx_sp k, h.factor true, mul_eq_zero, mul_eq_zero] at hz
  rcases hz with h' | h' | h'
  · exact ⟨true, h'⟩
  · exact ⟨false, h'⟩
  · exact (h.timelike.ne h').elim

theorem elliptic_sector (h : s.Valid) (hk : k ≠ 0)
    (hz : quadChar s.arg.g0 (s.W *ᵥ k) = 0) :
    ∃ σ, 4 * |s.delta σ k| < |s.delta (!σ) k| := by
  obtain ⟨σ, he⟩ := h.sheet hz
  exact ⟨σ, by simpa [he] using abs_pos.mpr (h.zone hk he).away⟩

theorem elliptic_support (h : s.Valid) (hk : k ≠ 0)
    (he : s.elliptic k ≠ 0) :
    quadChar s.arg.g0 (s.W *ᵥ k) ≠ 0 := by
  intro hz
  obtain ⟨σ, hσ⟩ := elliptic_sector h hk hz
  exact he (elliptic_zero hσ)

theorem Zone.crossing (hz : s.Zone σ k) (h : s.Valid) :
    Wave.crossing s.arg.g0 (s.key σ (sp k)) s.normal ≠ 0 := by
  rw [h.crossing]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) h.timelike.ne
  cases σ
  · exact (h.distinct hz.spatial).ne
  · exact (h.distinct hz.spatial).ne'

theorem Zone.sec (hz : s.Zone σ k) (h : s.Valid) :
    Wave.crossingSec s.arg.g0 (s.key σ (sp k)) s.normal (s.delta σ k) ≠ 0 := by
  rw [delta, h.crossingSec]
  exact mul_ne_zero hz.away h.timelike.ne

/-! ## Smooth patching -/

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {x : X} {s : X → Setting} {k : X → V 4}
  (hs : ContDiffAt ℝ ∞ s x) (hk : ContDiffAt ℝ ∞ k x)
  (h : (s x).Valid) (hn : k x ≠ 0)
  (σ : Bool)
include hs hk h

theorem delta_cts :
    ContinuousAt (fun y => (s y).delta σ (k y)) x :=
  (contDiffAt_pi.mp hk 0).continuousAt.sub (branch_cts σ hs hk.sp h)

theorem delta_cd (he : sp (k x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (s y).delta σ (k y)) x :=
  (contDiffAt_pi.mp hk 0).sub (branch_cd σ hs hk.sp h he)

include hn

theorem selector_germ (hz : ¬(s x).Zone σ (k x)) :
    ∀ᶠ y in 𝓝 x, (s y).selector σ (k y) = 0 :=
  ((delta_cts hs hk h (!σ)).abs.eventually_lt
    (continuousAt_const.mul (delta_cts hs hk h σ).abs)
    (not_le.mp fun he => hz (sector h hn he))).mono fun _ e => selector_zero e.le

theorem selector_cd :
    ContDiffAt ℝ ∞ (fun y => (s y).selector σ (k y)) x := by
  by_cases hz : (s x).Zone σ (k x)
  · have hu := (delta_cd hs hk h σ hz.spatial).div (delta_cd hs hk h (!σ) hz.spatial) hz.away
    exact (window_cd.contDiffAt.comp x hu).congr_of_eventuallyEq
      (((delta_cts hs hk h (!σ)).eventually_ne hz.away).mono fun _ e => ite_eq_right e)
  exact contDiffAt_const.congr_of_eventuallyEq (selector_germ hs hk h hn σ hz)

theorem selector_blend {g : X → E}
    (hg : (s x).Zone σ (k x) → ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (s y).selector σ (k y) • g y) x := by
  by_cases hz : (s x).Zone σ (k x)
  · exact (selector_cd hs hk h hn σ).smul (hg hz)
  refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
  filter_upwards [selector_germ hs hk h hn σ hz] with y hy
  rw [hy, zero_smul]

theorem elliptic_blend {g : X → E}
    (hg : quadChar (s x).arg.g0 ((s x).W *ᵥ k x) ≠ 0 → ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (s y).elliptic (k y) • g y) x := by
  by_cases hz : quadChar (s x).arg.g0 ((s x).W *ᵥ k x) = 0
  · obtain ⟨σ, he⟩ := elliptic_sector h hn hz
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.mul (delta_cts hs hk h σ).abs).eventually_lt
      (delta_cts hs hk h (!σ)).abs he] with y hy
    rw [elliptic_zero hy, zero_smul]
  exact (contDiffAt_const.sub (.sum fun τ _ => selector_cd hs hk h hn τ)).smul (hg hz)
end

/-! ## Actual-frequency buffers -/

variable (s) (ν : ℝ) (ξ : V 3)

def rootFreq (s : Setting) (ν : ℝ) (σ : Bool) (ξ : V 3) : V 4 :=
  tx (s.phase ν σ ξ) ξ

def reach : ℝ :=
  max (eucl (s.rootFreq ν true ξ)) (eucl (s.rootFreq ν false ξ))

def rim (d D : ℝ) : ℝ :=
  lpLowSym D ξ * (1 -
    lpLowSym d (s.rootFreq ν true ξ) * lpLowSym d (s.rootFreq ν false ξ))

/-- Spatial frequency cutoff. -/
def buffer : ℝ := s.rim ν ξ (1/32) 4

def wide : ℝ := s.rim ν ξ (1/128) 16

variable {s ν ξ} {d D : ℝ}

structure Edge (d D : ℝ) (s : Setting) (ν : ℝ) (ξ : V 3) : Prop where
  lower : d ≤ s.reach ν ξ
  upper : eucl ξ ≤ 2*D

theorem rim_support (hd : 0 < d) (hD : 0 < D) (hr : s.rim ν ξ d D ≠ 0) :
    Edge d D s ν ξ := by
  obtain ⟨ho, hi⟩ := mul_ne_zero_iff.mp hr
  refine ⟨not_lt.mp fun h => hi ?_, (lpLowSym_support hD ho).le⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp h.le
  rw [lpLowSym_eq_one hd ha, lpLowSym_eq_one hd hb, one_mul, sub_self]

theorem rim_one (hd : 0 < d) (hD : 0 < D)
    (hi : 2*d ≤ s.reach ν ξ) (ho : eucl ξ ≤ D) :
    s.rim ν ξ d D = 1 := by
  rw [rim, lpLowSym_eq_one hD ho, one_mul]
  rcases le_max_iff.mp hi with hi | hi
  · rw [lpLowSym_eq_zero hd hi, zero_mul, sub_zero]
  · rw [lpLowSym_eq_zero hd hi, mul_zero, sub_zero]

theorem wide_one (hh : Edge (1/32) 4 s ν ξ) :
    s.wide ν ξ = 1 :=
  rim_one (by norm_num) (by norm_num)
    (le_trans (by norm_num) hh.lower) (le_trans hh.upper (by norm_num))

theorem wide_buffer (hb : s.buffer ν ξ ≠ 0) : s.wide ν ξ = 1 :=
  wide_one (rim_support (by norm_num) (by norm_num) hb)

theorem reach_least (s : Setting) (ν : ℝ) (σ : Bool) (ξ : V 3) :
    |s.phase ν σ ξ| ≤ s.reach ν ξ ∧ ‖ξ‖ ≤ s.reach ν ξ := by
  have h : eucl (s.rootFreq ν σ ξ) ≤ s.reach ν ξ := by
    cases σ
    · exact le_max_right ..
    · exact le_max_left ..
  have h' := (norm_le_eucl _).trans h
  rw [rootFreq, norm_tx] at h'
  exact max_le_iff.mp h'

def P (k : V 4) : ℝ := lpMother k ^ 2

theorem lpBand_P (k : V 4) {p : ℝ} (hp : p ≠ 1) :
    lpBandSym p k = P (p⁻¹ • k) := by
  rw [lpBandSym, lpBandRoot, ite_eq_right hp, P]

theorem P_support (h : P k ≠ 0) :
    ‖k‖ ∈ Set.Icc (1/4) 2 := by
  have h' : lpBandSym 2 ((2:ℝ) • k) ≠ 0 := by
    rwa [lpBand_P _ (by norm_num), inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨hu, hl⟩ := lpBandSym_support (by norm_num) h'
  rw [eucl_smul, abs_of_pos (by norm_num)] at hu hl
  have hg : eucl k ≤ 2 * ‖k‖ := by
    refine (Angular.eucl_le _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ?_) (norm_nonneg _))
    norm_num
  exact ⟨by rarith [hl (by norm_num), hg], by rarith [hu, norm_le_eucl k]⟩

theorem sp_stretch (ν : ℝ) (k : V 4) : sp (stretch ν k) = sp k := by
  rw [stretch_tx, sp_tx]

theorem delta_stretch (s : Setting) (σ : Bool) (k : V 4) (hv : ν ≠ 0) :
    s.delta σ (stretch ν k) = ν * (k 0 - s.phase ν σ (sp k)) := by
  rw [delta, stretch_tx, phase, mul_sub, mul_div_cancel₀ _ hv]
  simp

theorem selector_reach (hv : ν ≠ 0)
    (hs : s.selector σ (stretch ν k) ≠ 0) :
    ‖k‖ ≤ 3 * s.reach ν (sp k) := by
  have h := selector_support hs
  rw [delta_stretch _ _ _ hv, delta_stretch _ _ _ hv, abs_mul, abs_mul,
    mul_left_comm, mul_le_mul_iff_right₀ (abs_pos.mpr hv)] at h
  have hd := abs_sub_abs_le_abs_sub (k 0) (s.phase ν σ (sp k))
  have hd' := abs_sub (k 0) (s.phase ν (!σ) (sp k))
  obtain ⟨hu,hξ⟩ := reach_least s ν σ (sp k)
  conv_lhs => rw [← tx_sp k, norm_tx, Real.norm_eq_abs]
  exact max_le (by rarith [h, hd, hd', hu, (reach_least s ν (!σ) (sp k)).1])
    (by rarith [hξ, norm_nonneg (sp k)])

theorem buffer_one (hv : ν ≠ 0) (hp : P k ≠ 0)
    (hs : s.selector σ (stretch ν k) ≠ 0) :
    s.buffer ν (sp k) = 1 := by
  obtain ⟨hl,hu⟩ := P_support hp
  refine rim_one (by norm_num) (by norm_num)
    (by rarith [hl, selector_reach hv hs]) ((Angular.eucl_le _).trans ?_)
  have : √((3:ℕ) : ℝ) ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  exact (mul_le_mul this ((norm_sp_le k).trans hu) (norm_nonneg _) (by norm_num)).trans (by norm_num)

section

variable {x : X} {s : X → Setting} {ξ : X → V 3}
  (hs : ContDiffAt ℝ 0 s x)
  (hx : ContDiffAt ℝ 0 ξ x)
  (hm : SpeedMetric (EAlg.mat (s x).arg.g0) (s x).normal)

include hs hx hm

theorem reach_cts : ContinuousAt (fun y => (s y).reach ν (ξ y)) x := by
  have hb (σ : Bool) : ContinuousAt (fun y => (s y).branch σ (ξ y)) x := by
    have hg := (mat_g0_cd hs).continuousAt
    have hu := (normal_cd hs).continuousAt
    have hh := (hor_cd hs hx).continuousAt
    cases σ
    · exact Filter.Tendsto.minSpeed hg hu hh.neg hm
    · exact (Filter.Tendsto.minSpeed hg hu hh hm).neg
  have hr (σ : Bool) : ContinuousAt (fun y => eucl ((s y).rootFreq ν σ (ξ y))) x :=
    Angular.cont_eucl.continuousAt.comp (((hb σ).div_const _).tx hx.continuousAt)
  exact (hr true).max (hr false)

theorem rim_germ (hd : 0 < d) (hD : 0 < D)
    (hw : ¬ Edge d D (s x) ν (ξ x)) :
    ∀ᶠ y in 𝓝 x, (s y).rim ν (ξ y) d D = 0 := by
  by_cases hl : (s x).reach ν (ξ x) < d
  · filter_upwards [(reach_cts hs hx hm).eventually (gt_mem_nhds hl)] with y hy
    exact not_ne_iff.mp fun g => not_lt.mpr (rim_support hd hD g).lower hy
  have hu : 2*D < eucl (ξ x) := not_le.mp fun e => hw ⟨not_lt.mp hl, e⟩
  have hc := Angular.cont_eucl.continuousAt.comp hx.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hu)] with y hy
  exact not_ne_iff.mp fun g => not_lt.mpr (rim_support hd hD g).upper hy

/-- Either inner cutoff vanishes in a neighborhood or outer is a plateau. -/
theorem buffer_germ (ν : ℝ) :
    (∀ᶠ y in 𝓝 x, (s y).buffer ν (ξ y) = 0) ∨
    (∀ᶠ y in 𝓝 x, (s y).wide ν (ξ y) = 1) := by
  by_cases hw : Edge (1/32) 4 (s x) ν (ξ x)
  · right
    have hl := (show 2*(1/128:ℝ) < 1/32 by norm_num).trans_le hw.lower
    have hu := hw.upper.trans_lt (show (2:ℝ)*4 < 16 by norm_num)
    have hc := Angular.cont_eucl.continuousAt.comp hx.continuousAt
    filter_upwards [(reach_cts hs hx hm).eventually (lt_mem_nhds hl),
      hc.eventually (gt_mem_nhds hu)] with y hy hz
    exact rim_one (by norm_num) (by norm_num) (le_of_lt hy) (le_of_lt hz)
  exact .inl (rim_germ hs hx hm (by norm_num) (by norm_num) hw)
end

/-! ## Homogeneous cutoff calculus -/

abbrev Around (s : Hy Setting) := Halo 2 {p : Setting | p.Valid} s

variable {b : Budget} {x : Hy X} {n : ℕ}

theorem Around.speed {s : Hy Setting} (h : Around s) :
    Ev (SpeedMetric (EAlg.mat s.arg.g0) s.normal) := by
  refine h.ev (p := fun z => SpeedMetric (EAlg.mat z.arg.g0) z.normal) fun p hp => ?_
  have hd : ContDiffAt ℝ 0 (fun z => z) p := contDiffAt_id
  exact Filter.Tendsto.eventually_speedMetric (mat_g0_cd hd).continuousAt (normal_cd hd).continuousAt
    (Valid.speed hp) (.of_forall fun _ => EAlg.isSymm_mat _)

theorem halo_radius {k : Hy (V n)} (hp : Ev (0 < ‖k‖)) :
    Halo 2 {u | u ≠ 0} (‖k‖⁻¹ • k) :=
  (Halo.of_isCompact (isCompact_sphere 0 1) (hp.mono fun e => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg e.le,
      inv_mul_cancel₀ e.ne'])).mono (by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))

theorem branch_bound {s : Hy Setting} (h : Around s) (σ : Bool) (ξ : Hy (V 3)) :
    s.branch σ ξ ≲[sharp] ‖ξ‖ := by
  by_cases hp : Ev (0 < ‖ξ‖)
  · have hj : AllJetAt sharp 1 (fun z : Setting × V 3 => z.1.branch σ z.2) (s, ‖ξ‖⁻¹ • ξ) :=
      (h.prod (halo_radius hp)).allJetAt fun _ hz =>
        branch_cd σ contDiffAt_fst contDiffAt_snd hz.1 hz.2
    have hb := hj.val
    simp only [branch_smul _ _ _ (inv_nonneg.mpr (norm_nonneg _))] at hb
    ugrow [hb, hp]
  exact .of_ev_eq ((ev_not.mpr hp).mono fun e => by
    rw [not_lt, norm_le_zero_iff] at e
    rw [e, branch_zero, norm_zero])

/-- A setting plot in a good patch; `ν` constant across the plot. -/
structure Patch (b : Budget) (s : Hy (X → Setting)) (ν : Hy ℝ) (x : Hy X) : Prop where
  budget : sharp ≤ b
  unit : ν ≐[b] 1
  around : Around (s x)
  jet : AllJetAt b 1 s x

namespace Patch

variable {s : Hy (X → Setting)} {ν : Hy ℝ}

theorem smooth (h : Patch b s ν x) {f : Setting → E}
    (hf : ∀ p : Setting, p.Valid → ContDiffAt ℝ ∞ f p) :
    AllJetAt b 1 (fun y => f (s y)) x :=
  h.jet.comp_left ((h.around.allJetAt hf).mono_budget h.budget)

theorem homogeneous (h : Patch b s ν x)
    (f : Setting → V n → E)
    {k : Hy (X → V n)} (hk : Angular.Radial b 1 k x) (wt : ℝ → ℝ)
    (hscale : ∀ (s : Setting) (k : V n) (a : ℝ), 0 < a →
      f s (a • k) = wt a • f s k)
    (hw : ∀ r : Hy ℝ, r ≐[b] 1 → wt r ≲[b] 1)
    (hf : ∀ z : Setting × V n, z.1.Valid → z.2 ≠ 0 →
      ContDiffAt ℝ ∞ (Function.uncurry f) z) :
    AllJetAt b 1 (fun y => f (s y) (k y)) x := by
  have hp := hk.ne.mono fun e => norm_pos_iff.mpr e
  have hj : AllJetAt b 1 (fun y => f (s y) (‖k x‖⁻¹ • k y)) x := by
    have hu : AllJetAt b 1 (fun y => ‖k x‖⁻¹ • k y) x := by jgrow [hk.jet, hk.size]
    have hcore := (h.around.prod (halo_radius hp)).allJetAt fun z hz => hf z hz.1 hz.2
    exact (h.jet.prodMk hu).comp_left (hcore.mono_budget h.budget)
  have hr := hj.const_smul (hw _ hk.size)
  simp only [one_mul] at hr
  refine hr.congr (hp.mono fun e => .of_forall fun y => ?_)
  beta_reduce
  rw [← hscale _ _ _ e, smul_inv_smul₀ e.ne']

variable {ξ : Hy (X → V 3)}

theorem branch_jet (h : Patch b s ν x) (hx : Angular.Radial b 1 ξ x) (σ : Bool) :
    AllJetAt b 1 (fun y => (s y).branch σ (ξ y)) x :=
  h.homogeneous (fun s => s.branch σ) hx id
    (fun s k _ e => branch_smul s σ k e.le) (fun _ hr => hr.1)
    (fun _ hs hx => branch_cd σ contDiffAt_fst contDiffAt_snd hs hx)

theorem phase_jet (h : Patch b s ν x) (hx : Angular.Radial b 1 ξ x) (σ : Bool) :
    AllJetAt b 1 (fun y => (s y).phase ν σ (ξ y)) x := by
  simp only [phase, div_eq_mul_inv]
  jgrow [h.branch_jet hx σ, h.unit]

theorem key_jet (h : Patch b s ν x) (hx : Angular.Radial b 1 ξ x) (σ : Bool) :
    AllJetAt b 1 (fun y => (s y).key σ (ξ y)) x :=
  h.homogeneous (fun s => s.key σ) hx id
    (fun s k _ e => key_smul s σ k e.le) (fun _ hr => hr.1)
    (fun _ hs hx => key_cd σ contDiffAt_fst contDiffAt_snd hs hx)

theorem tx_jet {τ : Hy (X → ℝ)}
    (ht : AllJetAt b 1 τ x) (hx : AllJetAt b 1 ξ x) :
    AllJetAt b 1 (fun y => tx (τ y) (ξ y)) x :=
  .pi <| Fin.cases (by simpa) fun i => by simpa using hx.apply i

theorem reach_bound (h : Patch b s ν x) (ξ : Hy (V 3)) :
    (s x).reach ν ξ ≲[b] ‖ξ‖ := by
  have hu (σ : Bool) : ‖(s x).rootFreq ν σ ξ‖ ≲[b] ‖ξ‖ := by
    simp only [rootFreq, norm_tx, phase]
    refine Budget.Bound.max ?_ .rfl
    ugrow [h.unit, (branch_bound h.around σ ξ).mono h.budget]
  exact Budget.Bound.max ((b.of_bound (Angular.eucl_same _).1).trans (hu true))
    ((b.of_bound (Angular.eucl_same _).1).trans (hu false))

theorem lp_jet {k : Hy (X → V n)} (hk : AllJetAt b 1 k x) (hd : 0 < d) :
    AllJetAt b 1 (fun y => lpLowSym d (k y)) x :=
  Angular.lpLow_jet (.of_forall hd) ((hk 0).cd.mono fun e => e.continuousAt)
    fun _ => hk.mono (by ugrow [show Ev (0 < d) from .of_forall hd])

theorem rim_jet (h : Patch b s ν x) (hx : Angular.Radial b 1 ξ x)
    (hd : 0 < d) (hD : 0 < D) :
    AllJetAt b 1 (fun y => (s y).rim ν (ξ y) d D) x := by
  have hu (σ : Bool) : AllJetAt b 1 (fun y => lpLowSym d ((s y).rootFreq ν σ (ξ y))) x :=
    lp_jet (tx_jet (h.phase_jet hx σ) hx.jet) hd
  unfold rim
  jgrow [lp_jet hx.jet hD, hu true, hu false]

end Patch

/-- Smooth jets at the plot point, plus frequency support control. -/
def Spot (b : Budget) (k : Hy (X → V n)) (f : Hy (X → E)) (x : Hy X) : Prop :=
  Ev (f =ᶠ[𝓝 x] 0) ∨ Angular.Radial b 1 k x ∧ AllJetAt b 1 f x

namespace Spot

variable {k : Hy (X → V n)} {f : Hy (X → E)}

theorem jet (h : Spot b k f x) : AllJetAt b 1 f x :=
  h.elim (fun g => AllJetAt.zero.congr g) And.right

theorem radius (h : Spot b k f x) (he : Ev (f x ≠ 0)) : Angular.Radial b 1 k x :=
  (h.resolve_left fun hz => ev_not.mp he (hz.mono fun e => e.self_of_nhds)).1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem of_zero (h : Spot b k f x) {g : Hy (X → F)}
    (hz : Ev (∀ y, f y = 0 → g y = 0))
    (hj : Angular.Radial b 1 k x → AllJetAt b 1 f x → AllJetAt b 1 g x) :
    Spot b k g x := by
  rcases h with he | ⟨hr,hf⟩
  · exact .inl ((hz.and he).mono fun ⟨a,e⟩ => e.mono a)
  · exact .inr ⟨hr,hj hr hf⟩

theorem smul {c : Hy (X → ℝ)} (h : Spot b k c x)
    (hf : Angular.Radial b 1 k x → AllJetAt b 1 f x) :
    Spot b k (fun y => c y • f y) x :=
  h.of_zero (.of_forall fun _ hc => by rw [hc, zero_smul])
    fun hr hc => by simpa only [one_mul] using hc.smul (hf hr)

end Spot

private theorem centered_cd {f : Hy (X → E)}
    (hf : AllJetAt b 1 (fun y => f y - f x) x) :
    Ev (ContDiffAt ℝ 0 f x) := by
  refine (hf 0).cd.mono fun h => ?_
  simpa only [sub_add_cancel, Nat.cast_zero] using (h.add (contDiffAt_const (c := f x)))

namespace Patch

variable {s : Hy (X → Setting)} {ν : Hy ℝ}
  {ξ : Hy (X → V 3)}

theorem rim_spot (h : Patch b s ν x)
    (hx : AllJetAt b 1 (fun y => ξ y - ξ x) x) (hd : 0 < d) (hD : 0 < D) :
    Spot b ξ (fun y => (s y).rim ν (ξ y) d D) x := by
  by_cases hw : Ev (Edge d D (s x) ν (ξ x))
  · have hr : Angular.Radial b 1 ξ x := by
      refine .of_var (.of_forall one_ne_zero) ⟨?_, ?_⟩ hx
      · have : Ev (0 ≤ eucl (ξ x)) := .of_forall (eucl_nonneg _)
        ugrow [this, Angular.eucl_same (ξ x), hw.mono Edge.upper]
      ugrow [show Ev (0 < d) from .of_forall hd, h.reach_bound (ξ x), hw.mono Edge.lower]
    exact .inr ⟨hr,h.rim_jet hr hd hD⟩
  left
  have hc := (h.jet 0).cd
  rw [Nat.cast_zero] at hc
  filter_upwards [hc, centered_cd hx, h.around.speed, ev_not.mpr hw] with _ a c g t
  exact rim_germ a c g hd hD t

theorem buffer_spot (h : Patch b s ν x)
    (hx : AllJetAt b 1 (fun y => ξ y - ξ x) x) :
    Spot b ξ (fun y => (s y).buffer ν (ξ y)) x :=
  h.rim_spot hx (by norm_num) (by norm_num)

theorem wide_spot (h : Patch b s ν x)
    (hx : AllJetAt b 1 (fun y => ξ y - ξ x) x) :
    Spot b ξ (fun y => (s y).wide ν (ξ y)) x :=
  h.rim_spot hx (by norm_num) (by norm_num)

variable {k : Hy (X → V 4)}

theorem P_spot (hk : AllJetAt b 1 (fun y => k y - k x) x) :
    Spot b k (fun y => P (k y)) x := by
  by_cases hw : Ev (‖k x‖ ∈ Set.Icc (1/4) 2)
  · have hr : Angular.Radial b 1 k x := by
      refine .of_var (.of_forall one_ne_zero) ?_ hk
      ugrow [hw.mono fun e => e.1, hw.mono fun e => e.2]
    exact .inr ⟨hr, hr.jet.comp_left (.of_compact (isCompact_closedBall 0 2)
      (fun _ _ => contDiff_lpMother.contDiffAt.pow 2)
      (hw.mono fun e => by rw [Metric.mem_closedBall, dist_zero_right]; exact e.2))⟩
  left
  filter_upwards [centered_cd hk, ev_not.mpr hw] with _ hk hw
  exact (hk.continuousAt.norm.eventually (isClosed_Icc.isOpen_compl.mem_nhds hw)).mono
    fun _ h => not_ne_iff.mp fun e => h (P_support e)

theorem nz (h : Patch b s ν x) : Ev (ν ≠ 0) := by ugrow [h.unit]

theorem natural (h : Patch b s ν x) (hk : Angular.Radial b 1 k x) :
    Angular.Radial b 1 (fun y => stretch ν (k y)) x := by
  have hj := hk.jet.clm_comp (stretch_bound h.unit.1)
  simp only [one_mul] at hj
  refine ⟨hk.nz, ⟨hj.val, hk.size.2.trans ?_⟩, hj⟩
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (show Ev (‖k x‖ ≤ ‖stretch (n := 3) ν⁻¹‖ * ‖stretch ν (k x)‖) from
      h.nz.mono fun e => by
        conv_lhs => rw [← inv_stretch_stretch e (k x)]
        exact ContinuousLinearMap.le_opNorm ..)).trans ?_
  exact (stretch_bound (by ugrow [h.unit])).mul_left .rfl

end Patch

/-! ## Phase in drift-plus-radical form -/

variable (s ν ξ)

def gInv : Mat 4 4 := (EAlg.mat s.arg.g0)⁻¹

def space : Mat 4 3 := of fun i j => s.W i j.succ

def tilt := s.spaceᵀ *ᵥ s.gInv *ᵥ s.normal

def timeSq := quadChar s.arg.g0 s.normal

def disc : Mat 3 3 :=
  vecMulVec s.tilt s.tilt - s.timeSq • (s.spaceᵀ * (s.gInv * s.space))

def disp : Angular.Disp :=
  let t := ν⁻¹ * (-s.timeSq)⁻¹
  (t • s.tilt, t^2 • s.disc)

theorem space_vec : s.space *ᵥ ξ = s.hor ξ := by
  funext i
  rw [hor, mulVec, mulVec, dotProduct, dotProduct, Fin.sum_univ_succ (n := 3)]
  simp [space]

theorem tilt_dot :
    s.tilt ⬝ᵥ ξ = bil s.gInv (s.hor ξ) s.normal := by
  rw [dotProduct_comm, tilt, dotProduct_mulVec, vecMul_transpose, space_vec]
  rfl

theorem disc_dot :
    ξ ⬝ᵥ (s.disc *ᵥ ξ) = speedDisc (EAlg.mat s.arg.g0) s.normal (s.hor ξ) := by
  rw [disc, sub_mulVec, vecMulVec_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_comm ξ s.tilt, tilt_dot, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, ← mulVec_mulVec, space_vec, speedDisc, sq]
  rfl

variable {s ν}

theorem rho_disp (hv : 0 < ν) (ht : s.timeSq < 0) :
    Angular.rho (s.disp ν) ξ =
      ν⁻¹ * (-s.timeSq)⁻¹ * √(speedDisc (EAlg.mat s.arg.g0) s.normal (s.hor ξ)) := by
  have hp := neg_pos.mpr ht
  simp only [Angular.rho, disp, smul_mulVec, dotProduct_smul, disc_dot, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem phase_disp (hv : 0 < ν) (ht : s.timeSq < 0) (σ : Bool) :
    s.phase ν σ ξ = Angular.phase (s.disp ν) σ ξ := by
  rw [phase, Angular.phase, rho_disp _ hv ht]
  simp only [disp, smul_dotProduct, tilt_dot, smul_eq_mul, inv_neg, timeSq, gInv]
  cases σ
  · rw [branch_false, Angular.sgn, ite_eq_right (by decide)]; ring
  · rw [branch_true, Angular.sgn, ite_eq_left rfl]; ring

theorem rho_gap (hv : 0 < ν) (ht : s.timeSq < 0) :
    s.branch true ξ - s.branch false ξ = ν * (2 * Angular.rho (s.disp ν) ξ) := by
  rw [mul_comm, ← div_eq_iff hv.ne', sub_div, ← phase, ← phase, phase_disp _ hv ht, phase_disp _ hv ht]
  simp only [Angular.phase, Angular.sgn, Bool.false_eq_true, ↓reduceIte]
  ring

section

variable {x : X} {s : X → Setting} {m : ℕ∞ω}
    (hs : ContDiffAt ℝ m s x) (h : (s x).Valid)

include hs

theorem space_cd :
    ContDiffAt ℝ m (fun y => (s y).space) x :=
  contDiffAt_matrix.mpr fun i j => contDiffAt_matrix.mp hs.snd.fst i j.succ

include h

theorem gInv_cd :
    ContDiffAt ℝ m (fun y => (s y).gInv) x :=
  (mat_g0_cd hs).matrix_inv h.adm.regular

theorem timeSq_cd :
    ContDiffAt ℝ m (fun y => (s y).timeSq) x :=
  (gInv_cd hs h).bil (normal_cd hs) (normal_cd hs)

theorem invTime_cd :
    ContDiffAt ℝ m (fun y => (-(s y).timeSq)⁻¹) x :=
  (timeSq_cd hs h).neg.inv (neg_ne_zero.mpr h.timelike.ne)

theorem tilt_cd :
    ContDiffAt ℝ m (fun y => (s y).tilt) x :=
  (space_cd hs).matrix_transpose.matrix_mulVec ((gInv_cd hs h).matrix_mulVec (normal_cd hs))

theorem disc_cd :
    ContDiffAt ℝ m (fun y => (s y).disc) x := by
  refine ContDiffAt.sub ?_ ((timeSq_cd hs h).smul
    ((space_cd hs).matrix_transpose.matrix_mul ((gInv_cd hs h).matrix_mul (space_cd hs))))
  have hu := contDiffAt_pi.mp (tilt_cd hs h)
  exact contDiffAt_matrix.mpr fun i j => (hu i).mul (hu j)

theorem near_timeSq : ∀ᶠ y in 𝓝 x, (s y).timeSq < 0 :=
  (timeSq_cd hs h).continuousAt.eventually (gt_mem_nhds h.timelike)

end

theorem gap_bound {s : Hy Setting} (h : Around s) (ξ : Hy (V 3)) :
    ‖ξ‖ ≲[sharp] s.branch true ξ - s.branch false ξ := by
  by_cases hp : Ev (0 < ‖ξ‖)
  · let f (z : Setting × V 3) := z.1.branch true z.2 - z.1.branch false z.2
    let e : Hy (V 3) := ‖ξ‖⁻¹ • ξ
    have hf : Halo 2 {w : ℝ | 0 < w} (f (s,e)) :=
      (h.prod (halo_radius hp)).map (fun z hz =>
        (branch_cd true (n := 0) contDiffAt_fst contDiffAt_snd hz.1 hz.2).continuousAt.sub
          (branch_cd false (n := 0) contDiffAt_fst contDiffAt_snd hz.1 hz.2).continuousAt)
        (fun _ hz => sub_pos.mpr (Valid.distinct hz.1 hz.2))
    have pos : Ev (0 < f (s,e)) := hf.mem isOpen_Ioi
    have hb := (hf.map (fun _ h => continuousAt_inv₀ (ne_of_gt h))
      (Set.mapsTo_univ ..)).bound
    have hl : 1 ≲[sharp] f (s,e) := by ugrow [hb, pos]
    simp only [f, e, branch_smul _ _ _ (inv_nonneg.mpr (norm_nonneg _)), ← mul_sub] at hl
    ugrow [hl]
  simp only [norm_pos_iff, ne_eq, ev_not, not_not] at hp
  exact .of_ev_eq (hp.mono fun e => by rw [e, norm_zero, branch_zero, branch_zero, sub_self])

namespace Patch

variable {s : Hy (X → Setting)} {ν : Hy ℝ}

theorem rho_bound (h : Patch b s ν x) (hv : Ev (0 < ν)) (ξ : Hy (V 3)) :
    ‖ξ‖ ≲[b] Angular.rho ((s x).disp ν) ξ := by
  refine ((gap_bound h.around ξ).mono h.budget).trans ?_
  have e : Ev ((s x).branch true ξ - (s x).branch false ξ =
      ν * (2 * Angular.rho ((s x).disp ν) ξ)) :=
    (h.around.speed.and hv).mono fun ⟨a,v⟩ => rho_gap _ v a.neg
  ugrow [h.unit, e]

theorem disp_jet (h : Patch b s ν x) :
    AllJetAt b 1 (fun y => (s y).disp ν) x := by
  have hi : AllJetAt b 1 (fun y => (-(s y).timeSq)⁻¹) x :=
    h.smooth (f := fun p => (-p.timeSq)⁻¹) fun _ hp => invTime_cd contDiffAt_id hp
  have ht := h.smooth (f := tilt) fun _ hp => tilt_cd contDiffAt_id hp
  have hd := h.smooth (f := disc) fun _ hp => disc_cd contDiffAt_id hp
  simp only [disp]
  exact .prodMk (by jgrow [h.unit, hi, ht]) (by jgrow [h.unit, hi, hd])

end Patch

end

/-! ## Splitting the symbol

We want a right inverse modulo simple characteristic terms, with
the latter factored into a spacetime frequency part and a purely
spatial frequency part.

Start in natural frequencies to take advantage of homogeneity
and of the sharp geometry. Then apply the actual-frequency
cutoffs.
-/

open EAlg (quadChar)
open Wave

variable (s : Setting) (ν : ℝ) (σ : Bool) (k : V 4) (ξ : V 3)

def symbol : Mat 10 10 := sym s.arg.g0 s.arg.b0 (s.W *ᵥ k)
def frame : Mat 10 10 := raw s.arg.g0 s.arg.b0 (s.key σ ξ)

/-- Elliptic inverse. -/
def off : Mat 10 10 :=
  (quadChar s.arg.g0 (s.W *ᵥ k))⁻¹ • res s.arg.g0 s.arg.b0 (s.W *ᵥ k)

def complement : Mat 10 10 :=
  Wave.split s.arg.g0 s.arg.b0 (s.key σ (sp k)) s.normal (s.delta σ k)

/-- Regular part of inverse. -/
def slow : Mat 10 10 :=
  s.elliptic k • s.off k + ∑ σ, s.selector σ k • s.complement σ k

def secant : Mat 10 10 :=
  fluxSec s.arg.g0 s.arg.b0 (s.key σ (sp k)) s.normal (s.delta σ k)

def weight : Mat 10 10 :=
  (crossing s.arg.g0 (s.key σ ξ) s.normal)⁻¹ • s.frame σ ξ

def mode : Mat 10 10 := s.selector σ k • s.weight σ (sp k)

def force : Mat 10 10 := s.selector σ k • (s.secant σ k * s.weight σ (sp k))

attribute [irreducible] selector elliptic buffer wide disp frame symbol off complement slow mode force

theorem Valid.image {s : Setting} {k : V 4} (h : s.Valid) (hk : k ≠ 0) : s.W *ᵥ k ≠ 0 :=
  fun e => hk (h.inject (e.trans (mulVec_zero _).symm))

namespace Valid
variable {s k σ ξ} (h : s.Valid)
include h

theorem pair : GoodPair s.arg.g0 s.arg.b0 := (admissible_iff _).mp h.adm

theorem root (σ : Bool) (hx : ξ ≠ 0) : Root s.arg.g0 s.arg.b0 (s.key σ ξ) :=
  ⟨h.pair,h.key_ne σ hx,h.key_null σ ξ⟩

variable [PolarBase]

theorem transpose_symbol (k : V 4) : (s.symbol k)ᵀ = s.symbol k := by
  rw [symbol, h.pair.transpose_sym]

theorem off_inverse (hk : k ≠ 0) :
    s.symbol k * (s.elliptic k • s.off k) = s.elliptic k • 1 := by
  by_cases hz : s.elliptic k = 0
  · rw [hz, zero_smul, Matrix.mul_zero, zero_smul]
  rw [Matrix.mul_smul, symbol, off, Matrix.mul_smul, h.pair.sym_res (h.image hk),
    inv_smul_smul₀ (elliptic_support h hk hz)]

theorem split_sector (hk : k ≠ 0) (σ : Bool) :
    s.symbol k * (s.selector σ k • s.complement σ k)
      + s.force σ k * (s.frame σ (sp k))ᵀ =
      s.selector σ k • 1 := by
  rw [Matrix.mul_smul, force, Matrix.smul_mul, ← smul_add]
  by_cases he : s.selector σ k = 0
  · rw [he, zero_smul, zero_smul]
  have hz := sector h hk (selector_support he)
  rw [symbol, complement, secant, weight, frame, covector s σ, Matrix.mul_smul, Matrix.smul_mul,
    (h.root σ hz.spatial).split_identity (hz.crossing h) (hz.sec h)]

theorem split_symbol (hk : k ≠ 0) :
    s.symbol k * s.slow k + ∑ σ, s.force σ k * (s.frame σ (sp k))ᵀ = 1 := by
  rw [slow, Matrix.mul_add, h.off_inverse hk, Matrix.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [h.split_sector hk]
  rw [← Finset.sum_smul, ← add_smul, elliptic, sub_add_cancel, one_smul]

theorem emits (hk : k ≠ 0) (σ : Bool) :
    s.symbol k * s.mode σ k = s.delta σ k • s.force σ k := by
  rw [mode, Matrix.mul_smul, force, smul_comm (s.delta _ _)]
  by_cases he : s.selector σ k = 0
  · rw [he, zero_smul, zero_smul]
  have hz := sector h hk (selector_support he)
  have ee : sym s.arg.g0 s.arg.b0 (s.key σ (sp k)) * s.weight σ (sp k) = 0 := by
    rw [weight, Matrix.mul_smul, frame, (h.root σ hz.spatial).sym_raw, smul_zero]
  rw [symbol, covector s σ, sym_sec, Matrix.add_mul, ee, zero_add, Matrix.smul_mul]
  rfl

end Valid

/-! ### Homogeneity -/

section

variable {a : ℝ} (ha : 0 < a)
include ha

theorem frame_smul : s.frame σ (a • ξ) = s.frame σ ξ := by
  rw [frame, frame, key_smul _ _ _ ha.le, raw_smul _ _ ha.ne']

theorem off_smul : s.off (a • k) = (a^2)⁻¹ • s.off k := by
  rw [off, off, mulVec_smul, quadChar_smul, res_smul _ _ ha.ne', mul_inv, mul_smul]

theorem complement_smul :
    s.complement σ (a • k) = (a^2)⁻¹ • s.complement σ k := by
  rw [complement, complement, sp_smul, key_smul _ _ _ ha.le, delta_smul _ _ _ ha.le,
    split_smul _ _ ha.ne']

theorem secant_smul :
    s.secant σ (a • k) = a • s.secant σ k := by
  rw [secant, secant, sp_smul, key_smul _ _ _ ha.le, delta_smul _ _ _ ha.le,
    fluxSec_smul]

theorem slow_smul :
    s.slow (a • k) = (a^2)⁻¹ • s.slow k := by
  rw [slow, slow, smul_add, Finset.smul_sum]
  simp only [elliptic_smul _ _ ha, off_smul _ _ ha, selector_smul _ _ _ ha,
    complement_smul _ _ _ ha, smul_comm (a^2)⁻¹]

theorem weight_smul :
    s.weight σ (a • ξ) = a⁻¹ • s.weight σ ξ := by
  rw [weight, weight, frame_smul _ _ _ ha, key_smul _ _ _ ha.le, crossing_comm, crossing_smul,
    crossing_comm, mul_inv, mul_smul]

theorem mode_smul :
    s.mode σ (a • k) = a⁻¹ • s.mode σ k := by
  rw [mode, mode, selector_smul _ _ _ ha, sp_smul, weight_smul _ _ _ ha, smul_comm]

theorem force_smul :
    s.force σ (a • k) = s.force σ k := by
  rw [force, force, selector_smul _ _ _ ha, sp_smul, weight_smul _ _ _ ha,
    secant_smul _ _ _ ha, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ ha.ne']

end

/-! ### Smoothness -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section

variable {x : X} {s : X → Setting} {k : X → V 4} {ξ : X → V 3}
  (hs : ContDiffAt ℝ ∞ s x)
  (hk : ContDiffAt ℝ ∞ k x)
  (h : (s x).Valid)
  (hn : k x ≠ 0)
include hs

theorem b0_cd :
    ContDiffAt ℝ ∞ (fun y => (s y).arg.b0) x :=
  hs.fst.snd.fst.fst.fst

variable [PolarBase]
include h

theorem frame_cd (hx : ContDiffAt ℝ ∞ ξ x) (he : ξ x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (s y).frame σ (ξ y)) x := by
  unfold frame
  exact raw_cd (g0_cd hs) (b0_cd hs) (key_cd σ hs hx h he) (h.root σ he)

include hk

theorem complement_cd (hz : (s x).Zone σ (k x)) :
    ContDiffAt ℝ ∞ (fun y => (s y).complement σ (k y)) x := by
  unfold complement
  exact split_cd (g0_cd hs) (b0_cd hs) (key_cd σ hs hk.sp h hz.spatial) (normal_cd hs)
    (delta_cd hs hk h σ hz.spatial) h.pair (h.key_ne σ hz.spatial)
    (hz.crossing h) ((h.root σ hz.spatial).sec_ne (hz.sec h)) (hz.sec h)

theorem weight_cd (hz : (s x).Zone σ (k x)) :
    ContDiffAt ℝ ∞ (fun y => (s y).weight σ (sp (k y))) x :=
  ((crossing_cd (g0_cd hs) (key_cd σ hs hk.sp h hz.spatial) (normal_cd hs)
    h.pair.regular).inv (hz.crossing h)).smul (frame_cd σ hs h hk.sp hz.spatial)

include hn

theorem slow_cd :
    ContDiffAt ℝ ∞ (fun y => (s y).slow (k y)) x := by
  unfold slow
  refine (elliptic_blend hs hk h hn fun he => ?_).add
    (.sum fun σ _ => selector_blend hs hk h hn σ (complement_cd σ hs hk h))
  unfold off
  have hw := hs.snd.fst.matrix_mulVec hk
  exact ((EAlg.quadChar_cd (g0_cd hs) hw h.pair.regular).inv he).smul
    (res_cd (g0_cd hs) (b0_cd hs) hw h.pair (h.image hn))

theorem mode_cd :
    ContDiffAt ℝ ∞ (fun y => (s y).mode σ (k y)) x := by
  unfold mode
  exact selector_blend hs hk h hn σ (weight_cd σ hs hk h)

theorem force_cd :
    ContDiffAt ℝ ∞ (fun y => (s y).force σ (k y)) x := by
  unfold force
  exact selector_blend hs hk h hn σ fun hz =>
    (fluxSec_cd (g0_cd hs) (b0_cd hs) (key_cd σ hs hk.sp h hz.spatial)
      (normal_cd hs) (delta_cd hs hk h σ hz.spatial) h.pair.regular).matrix_mul
        (weight_cd σ hs hk h hz)

end

/-! ## Actual frequencies -/

def ell : Mat 10 10 := s.symbol (stretch ν k)

def E : Mat 10 10 := P k • s.slow (stretch ν k)

def R : Mat 10 10 := P k • s.force σ (stretch ν k)

def lift : Mat 10 10 := P k • ν⁻¹ • s.mode σ (stretch ν k)

def U : Mat 10 10 := s.buffer ν ξ • s.frame σ ξ

def gen : ℝ := s.wide ν ξ * s.phase ν σ ξ

attribute [irreducible] E R lift U gen

section

variable {s ν σ k}

theorem zero_E (hp : P k = 0) : s.E ν k = 0 := by rw [E, hp, zero_smul]

theorem zero_R (hp : P k = 0) : s.R ν σ k = 0 := by rw [R, hp, zero_smul]

theorem zero_lift (hp : P k = 0) : s.lift ν σ k = 0 := by rw [lift, hp, zero_smul]

theorem zero_U {ξ : V 3} (hz : s.buffer ν ξ = 0) : s.U ν σ ξ = 0 := by rw [U, hz, zero_smul]

theorem R_support (h : s.R ν σ k ≠ 0) (hv : ν ≠ 0) :
    s.buffer ν (sp k) = 1 :=
  buffer_one hv (fun e => h (zero_R e))
    (fun e => h (by rw [R, force, e, zero_smul, smul_zero]))

theorem root_phase (h : s.R ν σ k ≠ 0) (hv : ν ≠ 0) :
    s.gen ν σ (sp k) = s.phase ν σ (sp k) := by
  rw [gen, wide_buffer (by rw [R_support h hv]; exact one_ne_zero), one_mul]

theorem R_frame (hv : ν ≠ 0) (s : Setting) (σ : Bool) (k : V 4) :
    s.R ν σ k * (s.U ν σ (sp k))ᵀ = s.R ν σ k * (s.frame σ (sp k))ᵀ := by
  by_cases hz : s.R ν σ k = 0
  · rw [hz, Matrix.zero_mul, Matrix.zero_mul]
  rw [U, R_support hz hv, one_smul]

private theorem stretch_ne (hv : ν ≠ 0) (hp : P k ≠ 0) :
    stretch ν k ≠ 0 := by
  have hn : k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (P_support hp).1)
  exact fun e => hn (by rw [← inv_stretch_stretch hv k, e, map_zero])

namespace Valid

variable [PolarBase] (h : s.Valid)
include h

theorem split (hv : ν ≠ 0) (k : V 4) :
    s.ell ν k * s.E ν k + ∑ σ, s.R ν σ k * (s.U ν σ (sp k))ᵀ =
      P k • (1 : Mat 10 10) := by
  simp only [R_frame hv]
  unfold E R
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, ← smul_add]
  by_cases hp : P k = 0
  · rw [hp, zero_smul, zero_smul]
  have he := h.split_symbol (stretch_ne hv hp)
  simp only [sp_stretch] at he
  rw [ell, he]

theorem emits_phase (hv : ν ≠ 0) (σ : Bool) (k : V 4) :
    s.ell ν k * s.lift ν σ k = (k 0 - s.phase ν σ (sp k)) • s.R ν σ k := by
  unfold lift ell R
  rw [Matrix.mul_smul, Matrix.mul_smul, smul_comm (k 0 - _)]
  by_cases hp : P k = 0
  · rw [hp, zero_smul, zero_smul]
  rw [h.emits (stretch_ne hv hp), delta_stretch _ _ _ hv, mul_smul, inv_smul_smul₀ hv]

theorem emits_gen (hv : ν ≠ 0) (σ : Bool) (k : V 4) :
    s.ell ν k * s.lift ν σ k = (k 0 - s.gen ν σ (sp k)) • s.R ν σ k := by
  rw [h.emits_phase hv]
  by_cases hz : s.R ν σ k = 0
  · rw [hz, smul_zero, smul_zero]
  rw [root_phase hz hv]

theorem U_lorenz (σ : Bool) {ξ : V 3} (hx : ξ ≠ 0) (ν : ℝ) (j : EAlg.SymIx) :
    EAlg.lorenz s.arg.g0 (s.key σ ξ) *ᵥ (s.U ν σ ξ).col j = 0 := by
  rw [← mulVec_single_one, U, frame, smul_mulVec, mulVec_smul,
    (h.root σ hx).lorenz_raw, smul_zero]

end Valid
end

namespace Patch

variable {b : Budget} {x : Hy X} {s : Hy (X → Setting)} {ν : Hy ℝ}
  {k : Hy (X → V 4)} {ξ : Hy (X → V 3)}
  (h : Patch b s ν x)

include h

theorem gen_spot (hx : AllJetAt b 1 (fun y => ξ y - ξ x) x) :
    Spot b ξ (fun y => (s y).gen ν σ (ξ y)) x := by
  unfold gen
  exact (h.wide_spot hx).smul fun r => h.phase_jet r σ

variable [PolarBase]

theorem U_spot (hx : AllJetAt b 1 (fun y => ξ y - ξ x) x) :
    Spot b ξ (fun y => (s y).U ν σ (ξ y)) x := by
  unfold U
  exact (h.buffer_spot hx).smul fun r =>
    h.homogeneous (fun s => s.frame σ) r (fun _ => 1)
      (fun s k _ ha => by rw [one_smul, frame_smul _ _ _ ha])
      (fun _ _ => .rfl)
      (fun _ hs => frame_cd σ contDiffAt_fst hs contDiffAt_snd)

variable (hk : AllJetAt b 1 (fun y => k y - k x) x)
include hk

theorem E_spot : Spot b k (fun y => (s y).E ν (k y)) x := by
  unfold E
  exact (P_spot hk).smul fun r =>
    h.homogeneous slow (h.natural r) (fun a => (a^2)⁻¹)
      (fun s k _ => slow_smul s k)
      (fun _ hr => by ugrow [hr])
      (fun _ hs hn => slow_cd contDiffAt_fst contDiffAt_snd hs hn)

theorem R_spot : Spot b k (fun y => (s y).R ν σ (k y)) x := by
  unfold R
  exact (P_spot hk).smul fun r =>
    h.homogeneous (fun s => s.force σ) (h.natural r) (fun _ => 1)
      (fun s k _ ha => by rw [one_smul, force_smul _ _ _ ha])
      (fun _ _ => .rfl)
      (fun _ hs hn => force_cd σ contDiffAt_fst contDiffAt_snd hs hn)

theorem lift_spot : Spot b k (fun y => (s y).lift ν σ (k y)) x := by
  unfold lift
  refine (P_spot hk).smul fun r => ?_
  have hj := h.homogeneous (fun s => s.mode σ) (h.natural r) (fun a => a⁻¹)
    (fun s k _ => mode_smul s σ k)
    (fun _ hr => by ugrow [hr])
    (fun _ hs hn => mode_cd σ contDiffAt_fst contDiffAt_snd hs hn)
  jgrow [h.unit, hj]

end Patch

/-! ## Collinearity -/

open Angular (direction sgn)

theorem key_signed_neg (σ : Bool) (ξ : V 3) :
    s.key true (sgn σ • ξ) = sgn σ • s.key σ ξ := by
  cases σ
  · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
    exact s.key_neg false ξ
  · simp [sgn]

theorem key_direction :
    s.key true (direction σ ξ) = (sgn σ / eucl ξ) • s.key σ ξ := by
  rw [direction, div_eq_mul_inv, mul_smul, key_signed_neg,
    key_smul _ _ _ (inv_nonneg.mpr (eucl_nonneg _)), mul_smul]

theorem direction_collinear {σ τ : Bool} {ξ η : V 3}
    (hx : ξ ≠ 0) (hy : η ≠ 0) (hc : direction σ ξ = direction τ η) :
    ∃ t : ℝ, t ≠ 0 ∧ s.key σ ξ = t • s.key τ η := by
  have hn (σ : Bool) : sgn σ ≠ 0 := abs_ne_zero.mp (by rw [Angular.abs_sgn]; exact one_ne_zero)
  have h := congrArg (s.key true) hc
  rw [key_direction, key_direction] at h
  have a := div_ne_zero (hn σ) (Angular.eucl_pos hx).ne'
  exact ⟨_, mul_ne_zero (inv_ne_zero a) (div_ne_zero (hn τ) (Angular.eucl_pos hy).ne'),
    by rw [mul_smul, ← h, inv_smul_smul₀ a]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Setting
