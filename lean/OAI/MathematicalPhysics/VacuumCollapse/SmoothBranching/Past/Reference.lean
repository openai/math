module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.QuietRef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri.API

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Lifting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# The dispersive reference

Proof of `Past.ReferenceAPI` (part of Iq1.1).
We work toward the physical past, treating it as the forward time direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Reference

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open _root_.Filter _root_.Set Topology NP
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

section Transport

/-!
## Extending the reference chart

Given coordinates outside a compact set of the physical leg, construct a global
half-space chart extending them (possibly restricting the end). Cf. CLK L4a.5;
here the chart already matches the static one at spatial infinity, through the
noncompact bottom.
-/

variable {l : Leg} {x : V 4}

def domain (l : Leg) : Set (V 4) := {x | x ∈ l.K ∧ 0 < l.Ω x}

def size (l : Leg) (x : V 4) : ℝ := rad (sp x) ^ 2 + (l.Ω x)⁻¹

def escape (l : Leg) : Filter (V 4) :=
  comap (size l) atTop ⊓ 𝓟 (domain l)

/-- Temporal for the leg orientation. -/
def Temporal (l : Leg) (x : V 4) (f : V 4 → ℝ) : Prop :=
  ∀ v, (Cone.ofSlice (l.g x)).causal v → v ≠ 0 → 0 < fderiv ℝ f x v

/-- Chart outside compact sets. Time window starts at 0. -/
structure End (l : Leg) (q : V 4 → V 4) (w : V 4 → ℝ) : Prop where
  local_chart : ∀ᶠ x in escape l,
    ContDiffAt ℝ 242 q x ∧ (jacmat q x).det ≠ 0 ∧
    Temporal l x (fun z => q z 0) ∧ ContDiffAt ℝ 242 w x ∧
    ∀ᶠ z in 𝓝 x, q z 0 = l.depth z * w z
  proper : Tendsto (fun x => ‖q x‖) (escape l) atTop
  gain : Tendsto w (escape l) atTop

/-- Global half-space chart. -/
structure Bridge (l : Leg) (q e f : V 4 → V 4) (r : V 4 → ℝ)
    (φ : Homeomorph (V 3) (V 3)) : Prop where
  cd {x : _} : x ∈ domain l → ContDiffAt ℝ 201 e x
  inv {y : V 4} : 0 ≤ y 0 → ContDiffAt ℝ 201 f y
  maps {x : _} : x ∈ domain l → 0 ≤ e x 0
  back {y : V 4} : 0 ≤ y 0 → f y ∈ domain l
  left {x : _} : x ∈ domain l → ∀ᶠ z in 𝓝 x, f (e z) = z
  right {y : V 4} : 0 ≤ y 0 → ∀ᶠ z in 𝓝 y, e (f z) = z
  temporal {x : _} : x ∈ domain l → Temporal l x (fun z => e z 0)
  depth (x : _) : e x 0 = l.depth x * r x
  gain {x : _} : x ∈ domain l → ContDiffAt ℝ 201 r x ∧ 0 < r x
  bottom (x : _) : e (l.base x) = tx 0 (φ x)
  cd_bottom : ContDiff ℝ 201 φ
  cd_symm : ContDiff ℝ 201 φ.symm
  end_eq : ∀ᶠ x in escape l, e =ᶠ[𝓝 x] q

variable (hl : l.Good 242)

/-! ### Escape -/

lemma eventually_escape {P : V 4 → Prop} :
    (∀ᶠ x in escape l, P x) ↔ ∃ b, ∀ x ∈ domain l, b ≤ size l x → P x := by
  rw [escape, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨b, h⟩
    exact ⟨b, fun x hx hs => h _ hs x rfl hx⟩
  · rintro ⟨b, h⟩
    exact ⟨b, by rintro _ hs x rfl hx; exact h x hx hs⟩

lemma escape_domain : ∀ᶠ x in escape l, x ∈ domain l :=
  eventually_escape.mpr ⟨0, fun _ h _ => h⟩

lemma size_top : Tendsto (size l) (escape l) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma size_rad (hx : x ∈ domain l) : rad (sp x) ^ 2 ≤ size l x :=
  le_add_of_nonneg_right (inv_nonneg.mpr hx.2.le)

section
include hl

lemma domain_base (x) : l.base x ∈ domain l :=
  ⟨hl.base_mem x, hl.Ω_base_pos x⟩

lemma cd_size (hx : x ∈ domain l) : ContDiffAt ℝ 242 (size l) x := by
  unfold size
  simp_rw [rad_sq]
  exact (contDiff_sp.dotProduct contDiff_sp).contDiffAt.add
    ((hl.eqs hx.1).cdΩ.inv hx.2.ne')

lemma compact_size (a : ℝ) : IsCompact {x ∈ domain l | size l x ≤ a} := by
  let f : V 4 → ℝ := fun x => (a - rad (sp x)^2) * l.Ω x
  have cf : ContinuousOn f l.K := fun x hx =>
    ((continuous_const.sub ((continuous_rad.comp continuous_sp).pow _)).continuousAt.mul
      (hl.eqs hx).cdΩ.continuousAt).continuousWithinAt
  have eqn : {x ∈ domain l | size l x ≤ a} = l.K ∩ f ⁻¹' Ici 1 := by
    ext x
    change ((x ∈ l.K ∧ 0 < l.Ω x) ∧ rad (sp x)^2 + (l.Ω x)⁻¹ ≤ a) ↔
      (x ∈ l.K ∧ 1 ≤ (a - rad (sp x)^2) * l.Ω x)
    rw [add_comm, ← le_sub_iff_add_le, ← one_div]
    constructor
    · exact fun h => ⟨h.1.1, (div_le_iff₀ h.1.2).mp h.2⟩
    · rintro ⟨hx, h⟩
      have hp := (hl.Ω_nonneg x hx).lt_of_ne' (by intro e; rw [e, mul_zero] at h; norm_num at h)
      exact ⟨⟨hx, hp⟩, (div_le_iff₀ hp).mpr h⟩
  apply (hl.compact (a+1)).of_isClosed_subset
  · rw [eqn]
    exact cf.preimage_isClosed_of_isClosed hl.closed isClosed_Ici
  · rintro x ⟨hx, ha⟩
    exact ⟨hx.1, show rad (sp x) ≤ _ by nlinarith [size_rad hx, sq_nonneg (rad (sp x) - 1/2)]⟩

lemma threshold {P : V 4 → Prop} {f : V 4 → ℝ}
    (cf : ∀ x ∈ domain l, ContinuousAt f x) (h : ∀ᶠ x in escape l, P x) :
    ∃ c, ∀ x ∈ domain l, c ≤ f x → P x := by
  obtain ⟨a, ha⟩ := eventually_escape.mp h
  obtain ⟨b, hb⟩ := (compact_size hl a).bddAbove_image
    (fun x hx => (cf x hx.1).continuousWithinAt)
  refine ⟨b+1, fun x hx hfx => ha x hx ?_⟩
  by_contra! hn
  have : f x ≤ b := hb ⟨x, ⟨hx, hn.le⟩, rfl⟩
  linarith

end

/-! ### Time splicing

The following one-variable function is used as a smooth max in homogeneous
coordinates. We splice *coefficients of depth*. This lets us agree with a given
time function through the end including on the bottom.
-/

private def step (x : ℝ) := Real.smoothTransition (x - 1)
private def mx (x : ℝ) := x + ∫ t in x..(2 : ℝ), 1 - step t

lemma cd_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
lemma st0 (x : ℝ) : 0 ≤ step x := Real.smoothTransition.nonneg _
lemma st1 (x : ℝ) : step x ≤ 1 := Real.smoothTransition.le_one _
lemma st_zero {x : ℝ} (hx : x ≤ 1) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma st_one {x : ℝ} (hx : 2 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma dmx (x : ℝ) : HasDerivAt mx (step x) x := by
  have c : Continuous (fun t => 1 - step t) := continuous_const.sub cd_step.continuous
  convert (hasDerivAt_id' x).add (intervalIntegral.integral_hasDerivAt_left
    (c.intervalIntegrable x 2) (c.stronglyMeasurableAtFilter _ _) c.continuousAt) using 1
  all_goals try rfl
  ring

lemma cd_mx : ContDiff ℝ ∞ mx := by
  apply (contDiff_succ_iff_deriv (n := ∞)).mpr
  refine ⟨fun x => (dmx x).differentiableAt, by simp, ?_⟩
  rw [show deriv mx = step from funext (fun x => (dmx x).deriv)]
  exact cd_step

lemma mx_eq {x : ℝ} (hx : 2 ≤ x) : mx x = x := by
  have e : ∀ t ∈ uIcc x 2, 1 - step t = (fun _ : ℝ => (0 : ℝ)) t := by
    rw [uIcc_of_ge hx]
    exact fun _ ht => sub_eq_zero.mpr (st_one ht.1).symm
  simp [mx, intervalIntegral.integral_congr e]

lemma mx_ge (x : ℝ) : x ≤ mx x := by
  rcases le_total 2 x with h | h
  · exact (mx_eq h).ge
  · exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h
      fun _ _ => sub_nonneg.mpr (st1 _))

lemma mx_one (x : ℝ) : 1 ≤ mx x := by
  rcases le_total 1 x with h | h
  · exact h.trans (mx_ge x)
  apply (mx_ge 1).trans
  have c : Continuous (fun t => 1 - step t) := continuous_const.sub cd_step.continuous
  have e : ∀ t ∈ uIcc x 1, 1 - step t = (fun _ : ℝ => (1 : ℝ)) t := by
    rw [uIcc_of_le h]
    exact fun t ht => by rw [st_zero ht.2, sub_zero]
  unfold mx
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable x 1)
    (c.intervalIntegrable 1 2), intervalIntegral.integral_congr e,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

lemma mx_pos (x : ℝ) : 0 < mx x := zero_lt_one.trans_le (mx_one x)

lemma mx_euler (x : ℝ) : 0 ≤ mx x - x * step x :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (mx_ge x) (st0 x)).trans
    (mul_le_of_le_one_right (mx_pos x).le (st1 x)))

lemma deriv_pd (f : V 4 → ℝ) (x v) :
    fderiv ℝ f x v = (fun i => pd i f x) ⬝ᵥ v := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

def wall (l : Leg) (a : V 4 → ℝ) (x : V 4) := l.depth x * a x

include hl in
/-- Preliminary bounded temporal function `(τ+C)` times a saturating
function of depth, giving the right behavior at the bottom. -/
lemma preliminary :
    ∃ (a : V 4 → ℝ) (B : ℝ), ContDiff ℝ 242 a ∧ ∀ x ∈ domain l,
      0 < a x ∧ a x ≤ B ∧ Temporal l x (wall l a) := by
  obtain ⟨C, hC⟩ := hl.bounded
  let f (x : V 4) := x 0 + (C + 1)
  have cf : ContDiff ℝ 242 f := (contDiff_apply ℝ ℝ 0).add contDiff_const
  obtain ⟨δ, pδ, hδ⟩ := hl.band
  let c := 2 / δ
  let s (t : ℝ) := t / mx (c*t)
  let b (t : ℝ) := mx (c*t) - c*t * step (c*t)
  have ds (t : ℝ) : HasDerivAt s (b t / mx (c*t)^2) t := by
    convert (hasDerivAt_id' t).div
      ((dmx _).comp t ((hasDerivAt_id' t).const_mul c)) (mx_pos _).ne' using 1
    all_goals try rfl
    simp only [b, Function.comp_apply]
    ring
  let a (x : V 4) := f x / mx (c * l.depth x)
  refine ⟨a, C + (C + 1), cf.div
    ((cd_mx.of_le (by decide)).comp (contDiff_const.mul hl.cd_depth)) (fun _ => (mx_pos _).ne'), ?_⟩
  intro x hx
  have hb := abs_le.mp (hC x hx.1)
  have fp : 0 < f x := by unfold f; linarith
  refine ⟨div_pos fp (mx_pos _), (div_le_self fp.le (mx_one _)).trans
    (add_le_add_left hb.2 _), ?_⟩
  rw [show wall l a = fun z => f z * s (l.depth z) by ext; unfold wall a s; ring]
  intro v hv hn
  have hder := (ds _).comp_hasFDerivAt x (hl.cd_depth.differentiable
    (by decide) x).hasFDerivAt
  have hf : 0 < fderiv ℝ f x v := by
    have H : fderiv ℝ f x v = v 0 := by
      unfold f
      rw [fderiv_add_const, fderiv_apply differentiableAt_id, fderiv_fun_id]
      rfl
    rw [H]
    simpa using (hl.eqs hx.1).sliced.temporal v hv hn
  change 0 < fderiv ℝ (f * (s ∘ l.depth)) x v
  rw [((cf.differentiable (by decide) x).hasFDerivAt.mul hder).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Function.comp_apply]
  have band (h : l.depth x ≤ δ) : 0 < fderiv ℝ l.depth x v := by
    rw [deriv_pd]
    exact (hδ x hx.1 h).2 v hv hn
  rcases (hl.depth_nonneg x hx.1).eq_or_lt with hz | hp
  · have := band (hz ▸ pδ.le)
    rw [← hz]
    simpa [b, s] using mul_pos fp (mul_pos
      (div_pos (mx_pos 0) (sq_pos_of_pos (mx_pos _))) this)
  apply add_pos_of_nonneg_of_pos _ (mul_pos (div_pos hp (mx_pos _)) hf)
  apply mul_nonneg fp.le
  rcases le_total (l.depth x) δ with h | h
  · exact mul_nonneg (div_nonneg (mx_euler _) (sq_nonneg _)) (band h).le
  · have h' : 2 ≤ c * l.depth x := by
      rw [show c = 2 / δ from rfl, div_mul_eq_mul_div, le_div_iff₀ pδ]
      linarith
    simp [b, mx_eq h', st_one h']

lemma temporal_blend {a w : V 4 → ℝ}
    (ca : ContDiffAt ℝ 242 a x) (pa : 0 < a x)
    (cw : ContDiffAt ℝ 242 w x)
    (ha : Temporal l x (wall l a))
    (hw : 1 ≤ w x / a x → Temporal l x (wall l w))
    (cd : ContDiff ℝ 242 l.depth) :
    Temporal l x (wall l (fun z => a z * mx (w z / a z))) := by
  let u z := w z / a z
  have du : DifferentiableAt ℝ u x := (cw.div ca pa.ne').differentiableAt (by decide)
  have dm := (dmx _).comp_hasFDerivAt x du.hasFDerivAt
  have da : DifferentiableAt ℝ (wall l a) x :=
    (cd.contDiffAt.mul ca).differentiableAt (by decide)
  rw [show wall l (fun z => a z * mx (w z / a z))
     = wall l a * (mx ∘ u) from funext fun _ => (mul_assoc ..).symm]
  have eqn : wall l w =ᶠ[𝓝 x] wall l a * u := by
    filter_upwards [ca.continuousAt.eventually_ne pa.ne'] with z h
    simp [wall, u, mul_assoc, mul_div_cancel₀ _ h]
  intro v hv hn
  have e : fderiv ℝ (wall l a * (mx ∘ u)) x v =
      (mx (u x) - u x * step (u x)) * fderiv ℝ (wall l a) x v +
      step (u x) * fderiv ℝ (wall l w) x v := by
    rw [eqn.fderiv_eq, (da.hasFDerivAt.mul dm).fderiv, fderiv_mul da du]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  rw [e]
  rcases (st0 (u x)).eq_or_lt with h | h
  · simpa [← h] using mul_pos (mx_pos (u x)) (ha v hv hn)
  · have hh := le_of_not_gt (fun h' => h.ne' (st_zero h'.le))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mx_euler _) (ha v hv hn).le)
      (mul_pos h (hw hh v hv hn))

section
include hl

/-- Extend regularly off the end by cutting off. -/
lemma extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (hn : n ≤ 242) (f : V 4 → E)
    (h : ∀ᶠ x in escape l, ContDiffAt ℝ n f x) :
    ∃ g, (∀ x ∈ domain l, ContDiffAt ℝ n g x) ∧
      ∀ᶠ x in escape l, g =ᶠ[𝓝 x] f := by
  obtain ⟨c, hc⟩ := eventually_escape.mp h
  refine ⟨fun x => step (size l x - c) • f x, fun x hx => ?_, ?_⟩
  · have hs := cd_size hl hx
    rcases le_or_gt c (size l x) with h | h
    · have c := cd_step.of_le (hn.trans (by decide))
      exact (c.contDiffAt.comp x ((hs.of_le hn).sub contDiffAt_const)).smul (hc x hx h)
    · apply contDiffAt_const (c := (0:E)) |>.congr_of_eventuallyEq
      filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h)] with y (hy : size l y < c)
      simp [st_zero (show size l y - c ≤ 1 by linarith)]
  · filter_upwards [escape_domain, size_top.eventually (eventually_gt_atTop (c+2))] with x hx h
    filter_upwards [(cd_size hl hx).continuousAt.eventually (lt_mem_nhds h)] with y
      (hy : c+2 < size l y)
    rw [st_one (by linarith), one_smul]

/-- Global temporal function. Take max of the preliminary one (amplified) and
the given time on the end. -/
lemma temporal {q : V 4 → V 4} {w : V 4 → ℝ} (h : End l q w) :
    ∃ r : V 4 → ℝ, (∀ x ∈ domain l, ContDiffAt ℝ 242 r x ∧ 0 < r x ∧
      Temporal l x (wall l r)) ∧
      ∀ᶠ x in escape l, wall l r =ᶠ[𝓝 x] fun z => q z 0 := by
  obtain ⟨a, B, ca, ha⟩ := preliminary hl
  obtain ⟨g, cg, hg⟩ := extend hl le_rfl w (h.local_chart.mono fun _ i => i.2.2.2.1)
  have eqn : ∀ᶠ x in escape l, wall l g =ᶠ[𝓝 x] fun z => q z 0 := by
    filter_upwards [hg, h.local_chart] with x hx i
    filter_upwards [hx, i.2.2.2.2] with z hz he
    rw [he, wall, hz]
  have te : ∀ᶠ x in escape l, Temporal l x (wall l g) := by
    filter_upwards [eqn, h.local_chart] with x hx i
    unfold Temporal
    rw [hx.fderiv_eq]
    exact i.2.2.1
  have ct (x) (hx : x ∈ domain l) :=
    ((cg x hx).div ca.contDiffAt (ha x hx).1.ne').continuousAt
  obtain ⟨c, hc⟩ := threshold hl ct te
  let C := max c 1
  have pc : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  let b x := C * a x
  have cb : ContDiff ℝ 242 b := contDiff_const.mul ca
  have pb (x) (hx : x ∈ domain l) : 0 < b x := mul_pos pc (ha x hx).1
  refine ⟨fun x => b x * mx (g x / b x), fun x hx => ?_, ?_⟩
  · have pos := pb x hx
    refine ⟨cb.contDiffAt.mul ((cd_mx.of_le (by decide)).contDiffAt.comp x
      ((cg x hx).div cb.contDiffAt pos.ne')), mul_pos pos (mx_pos _),
      temporal_blend cb.contDiffAt pos (cg x hx) ?_ ?_ hl.cd_depth⟩
    · intro v hv hn
      have da : ContDiff ℝ 242 (wall l a) := hl.cd_depth.mul ca
      rw [show wall l b = fun z => C * wall l a z by funext; unfold wall b; ring,
        fderiv_const_mul (da.differentiable (by decide) x), smul_apply, smul_eq_mul]
      exact mul_pos pc ((ha x hx).2.2 v hv hn)
    · intro hratio
      apply hc x hx
      apply (le_max_left c 1).trans
      apply (le_div_iff₀ (ha x hx).1).mpr
      simpa using (le_div_iff₀ pos).mp hratio
  · filter_upwards [escape_domain, hg, eqn,
      h.gain.eventually (eventually_gt_atTop (2*(C*B)))] with x hx he hq hw
    have hi : 2 * b x < g x :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha x hx).2.1 pc.le)
        (by norm_num)).trans_lt (hw.trans_eq he.eq_of_nhds.symm)
    apply EventuallyEq.trans _ hq
    filter_upwards [cb.continuous.continuousAt.eventually (lt_mem_nhds (pb x hx)),
      (continuous_const.mul cb.continuous).continuousAt.eventually_lt
        (cg x hx).continuousAt hi] with z (hp : 0 < b z) hz
    rw [wall, wall, mx_eq ((le_div_iff₀ hp).mpr hz.le), mul_div_cancel₀ _ hp.ne']

end

/-! ### Transport field -/

def vertical : V 4 := tx 1 0

structure Frame where
  A : V 4 → V 4
  r : V 4 → ℝ
  v : V 4 → V 4

namespace Frame
variable (F : Frame)

def t (x : V 4) := F.A x 0

/-- Conditions where we can work in end coordinates. -/
def straight (x : V 4) : Prop :=
  (jacmat F.A x).det ≠ 0 ∧ ∀ᶠ z in 𝓝 x,
    DifferentiableAt ℝ F.A z ∧ fderiv ℝ F.A z (F.v z) = vertical

structure Good (l : Leg) (F : Frame) : Prop where
  leg : l.Good 242
  cd {x : V 4} : x ∈ domain l → ContDiffAt ℝ 201 F.A x
  eqn : F.t = wall l F.r
  gain {x : V 4} : x ∈ domain l → ContDiffAt ℝ 201 F.r x ∧ 0 < F.r x
  temp {x : V 4} : x ∈ domain l → Temporal l x F.t
  field {x : V 4} : x ∈ domain l → ContDiffAt ℝ 201 F.v x
  clock {x : V 4} : x ∈ domain l → ∀ᶠ z in 𝓝 x, fderiv ℝ F.t z (F.v z) = 1
  proper : Tendsto (fun x => ‖F.A x‖) (escape l) atTop
  straight : ∀ᶠ x in escape l, F.straight x

include hl in
lemma obtain_frame {q : V 4 → V 4} {w : V 4 → ℝ} (h : End l q w) :
    ∃ F : Frame, Good l F ∧ ∀ᶠ x in escape l, F.A =ᶠ[𝓝 x] q := by
  obtain ⟨r, hr, he⟩ := temporal hl h
  obtain ⟨Q, cQ, hQ⟩ := extend hl le_rfl q (h.local_chart.mono fun _ i => i.1)
  let s := wall l r
  have cs {x} (hx : x ∈ domain l) : ContDiffAt ℝ 242 s x :=
    hl.cd_depth.contDiffAt.mul (hr x hx).1
  let A x := tx (s x) (sp (Q x))
  have ca {x} (hx : x ∈ domain l) : ContDiffAt ℝ 242 A x :=
    (cs hx).tx (contDiff_sp.contDiffAt.comp x (cQ x hx))
  have ha : ∀ᶠ x in escape l, A =ᶠ[𝓝 x] q := by
    filter_upwards [he, hQ] with x hs hx
    filter_upwards [hs, hx] with z h1 h2
    unfold A s; rw [h1, h2, tx_sp]
  have hd : ∀ᶠ x in escape l, (jacmat A x).det ≠ 0 := by
    filter_upwards [ha, h.local_chart] with x hx i
    rw [hx.jacmat_eq]
    exact i.2.1
  have cj {x} (hx : x ∈ domain l) : ContDiffAt ℝ 201 (jacmat A) x :=
    (ca hx).jacmat (by decide)
  obtain ⟨u, cu, hu⟩ :=
    extend hl (show 201 ≤ _ by decide) (fun x => (jacmat A x)⁻¹ *ᵥ vertical) (by
      filter_upwards [escape_domain, hd] with x hx d
      exact ((cj hx).matrix_inv d).matrix_mulVec contDiffAt_const)
  let g x := fun i => pd i s x
  have cg {x} (hx : x ∈ domain l) : ContDiffAt ℝ 201 g x :=
    contDiffAt_pi.mpr fun i => (cs hx).pd i (by decide)
  have ng {x} (hx : x ∈ domain l) : g x ⬝ᵥ g x ≠ 0 := by
    rw [Ne, dotProduct_self_eq_zero]
    apply (hl.eqs hx.1).sliced.good.temporal_ne_zero
    exact fun v hv hn => (deriv_pd s x v) ▸ (hr x hx).2.2 v hv hn
  -- Correct for clock if necessary.
  let v x := u x + ((1 - g x ⬝ᵥ u x) / (g x ⬝ᵥ g x)) • g x
  refine ⟨⟨A, r, v⟩, ⟨hl, fun hx => (ca hx).of_le (by decide), rfl,
    fun hx => ⟨(hr _ hx).1.of_le (by decide), (hr _ hx).2.1⟩,
    fun hx => (hr _ hx).2.2, ?_, ?_, ?_, ?_⟩, ha⟩
  · intro x hx
    exact (cu x hx).add (((contDiffAt_const.sub ((cg hx).dotProduct (cu x hx))).div
      ((cg hx).dotProduct (cg hx)) (ng hx)).smul (cg hx))
  · intro x hx
    filter_upwards [((cg hx).dotProduct (cg hx)).continuousAt.eventually_ne (ng hx)] with y ny
    change fderiv ℝ s y (v y) = 1
    rw [deriv_pd]
    change g y ⬝ᵥ _ = _
    unfold v
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ny]
    abel
  · exact h.proper.congr' (ha.mono fun _ hx => congrArg norm hx.eq_of_nhds.symm)
  · filter_upwards [escape_domain, hu, hd] with x hx he d
    refine ⟨d, ?_⟩
    filter_upwards [he, (cj hx).matrix_det.continuousAt.eventually_ne d,
      ((ca hx).of_le (show 1 ≤ _ by decide)).eventually (by decide)]
      with z hz dz cz
    have hz' := cz.differentiableAt one_ne_zero
    refine ⟨hz', ?_⟩
    have da : fderiv ℝ A z (u z) = vertical := by
      rw [← jacmat_mulVec, hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ dz.isUnit,
        Matrix.one_mulVec]
    have e : g z ⬝ᵥ u z = 1 := by
      rw [← show fderiv ℝ (fun y => A y 0) z (u z) = _ from deriv_pd s z (u z),
        fderiv_apply hz']
      change (fderiv ℝ A z (u z)) 0 = 1
      rw [da]; rfl
    change fderiv ℝ A z (v z) = _
    simpa only [v, e, sub_self, zero_div, zero_smul, add_zero] using da

/-! ### Flow through every nonnegative clock time -/

structure Region (l : Leg) (F : Frame) (x : V 4) : Prop where
  field : ContDiffAt ℝ 1 F.v x
  diff : DifferentiableAt ℝ F.t x
  clock : fderiv ℝ F.t x (F.v x) = 1
  live : 0 ≤ F.t x → x ∈ domain l

def P (l : Leg) := ode (Prod.snd ⁻¹' interior {x | Region l F x}) (F.v ∘ Prod.snd)

def rise (l : Leg) (x : V 4) (a : ℝ) : V 4 := (F.P l).flow (F.t x) x a

def Lives (l : Leg) (x : V 4) (a : ℝ) : Prop := (F.P l).Lives (F.t x) x a

lemma rise_self (l : Leg) (x : V 4) : F.rise l x (F.t x) = x := (F.P l).flow_self ..

variable {F} {a : ℝ}

lemma region {p} (hp : p ∈ (F.P l).domain) : Region l F p.2 :=
  interior_subset (s := {x | Region l F x}) hp

lemma good : (F.P l).Good :=
  ode_good (isOpen_interior.preimage continuous_snd) fun p hp =>
    OdeAt.of_contDiffAt ((region (F := F) (l := l) hp).field.comp p contDiffAt_snd)

lemma deriv (ha : F.Lives l x a) :
    HasDerivAt (F.rise l x) (F.v (F.rise l x a)) a :=
  (good (l := l) (F := F)).hasDerivAt ha

lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (h : ∀ z ∈ uIcc a b, HasDerivAt f 0 z) :
    f b = f a := by
  simpa [sub_eq_zero] using (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (h z hz).hasDerivWithinAt) (C := 0) (by simp)
    left_mem_uIcc right_mem_uIcc

lemma time (ha : F.Lives l x a) : F.t (F.rise l x a) = a := by
  have e := constant (f := fun b => F.t (F.rise l x b) - b) (a := F.t x) (b := a) (by
    intro b hb
    have h : F.Lives l x b := good.uIcc_life ha hb
    have hr : Region l F (F.rise l x b) := region (good.finish h)
    have := (hr.diff.hasFDerivAt.comp_hasDerivAt _ (deriv h)).sub (hasDerivAt_id b)
    rw [hr.clock, sub_self] at this
    exact this)
  simpa [rise_self, sub_eq_zero] using e

lemma mem (ha : F.Lives l x a) (hn : 0 ≤ a) : F.rise l x a ∈ domain l := by
  have hr : Region l F (F.rise l x a) := region (good.finish ha)
  exact hr.live (by rwa [time ha])

lemma twice {b} (ha : F.Lives l x a) (hb : F.Lives l x b) :
    F.rise l (F.rise l x a) b = F.rise l x b := by
  rw [rise, time ha]
  exact good.flow_flow ha hb

namespace Good
variable (h : Good l F)
include h

lemma start (hx : x ∈ domain l) (a : ℝ) : (a, x) ∈ (F.P l).domain := by
  have hne : x ≠ l.v := fun e => hx.2.ne' (e.symm ▸ h.leg.vertex.2)
  change x ∈ interior {x | Region l F x}
  rw [mem_interior_iff_mem_nhds]
  have ct : ContDiffAt ℝ 201 F.t x :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.comp x (h.cd hx)
  have hn : 1 ≤ (201 : ℕ∞ω) := by decide
  filter_upwards [((h.field hx).of_le hn).eventually (by decide),
    (ct.of_le hn).eventually (by decide), h.clock hx,
    h.leg.local_iff _ hx.1 hne,
    (h.leg.eqs hx.1).cdΩ.continuousAt.eventually (lt_mem_nhds hx.2),
    (h.gain hx).1.continuousAt.eventually (lt_mem_nhds (h.gain hx).2)]
    with z hv ht hc hk (hp : 0 < l.Ω z) (hr : 0 < F.r z)
  refine ⟨hv, ht.differentiableAt one_ne_zero, hc, fun he => ⟨hk.mpr ⟨?_, hp.le⟩, hp⟩⟩
  rwa [h.eqn, wall, mul_nonneg_iff_of_pos_right hr] at he

lemma nonneg (hx : x ∈ domain l) : 0 ≤ F.t x := by
  rw [h.eqn]
  exact mul_nonneg (h.leg.depth_nonneg _ hx.1) (h.gain hx).2.le

/-- A finite speed bound ensures global existence; also any fixed-duration
excursion sufficiently far out stays straight. -/
lemma bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {x}, x ∈ domain l →
    ∀ {a}, F.Lives l x a → 0 ≤ a → ‖F.A (F.rise l x a) - F.A x‖ ≤ c * ‖a - F.t x‖ := by
  let f x := fderiv ℝ F.A x (F.v x)
  have cf (x) (hx : x ∈ domain l) : ContinuousAt (fun z => ‖f z‖) x :=
    (((h.cd hx).continuousAt_fderiv (by decide)).clm_apply
      (h.field hx).continuousAt).norm
  obtain ⟨b, hb⟩ := threshold h.leg cf h.straight
  let c := max b ‖vertical‖
  have H (x) (hx : x ∈ domain l) : ‖f x‖ ≤ c := by
    rcases le_total ‖f x‖ b with he | he
    · exact he.trans (le_max_left ..)
    · rw [show f x = vertical from (hb x hx he).2.self_of_nhds.2]
      exact le_max_right ..
  refine ⟨c, (norm_nonneg _).trans (le_max_right ..), ?_⟩
  intro x hx a ha hn
  have m (b) (hb : b ∈ uIcc (F.t x) a) : F.rise l x b ∈ domain l :=
    mem (good.uIcc_life ha hb) ((le_min (h.nonneg hx) hn).trans hb.1)
  simpa only [Function.comp_apply, rise_self] using
    (convex_uIcc (F.t x) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun b hb => (((h.cd (m b hb)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
        (deriv (good.uIcc_life ha hb))).hasDerivWithinAt)
      (fun b hb => H _ (m b hb)) left_mem_uIcc right_mem_uIcc

lemma lives (hx : x ∈ domain l) (ha : 0 ≤ a) : F.Lives l x a := by
  obtain ⟨c, hc, hb⟩ := h.bound
  obtain ⟨s, hs⟩ := eventually_escape.mp
    (h.proper.eventually (eventually_gt_atTop (c * ‖a-F.t x‖ + ‖F.A x‖)))
  refine good.subset_life_of_isCompact isPreconnected_uIcc left_mem_uIcc
    (h.start hx (F.t x)) (compact_size h.leg s)
    (fun _ hp => h.start hp.2.1 _) ?_ right_mem_uIcc
  intro b h' hl
  have hn := (le_min (h.nonneg hx) ha).trans h'.1
  have hm : F.rise l x b ∈ domain l := mem hl hn
  refine ⟨hm, le_of_not_gt fun hgt => (hs _ hm hgt.le).not_ge ?_⟩
  exact (norm_le_norm_sub_add _ (F.A x)).trans (add_le_add_left
    ((hb hx hl hn).trans (mul_le_mul_of_nonneg_left
      (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc h')) hc)) _)

lemma maps (hx : x ∈ domain l) (ha : 0 ≤ a) : F.rise l x a ∈ domain l :=
  mem (h.lives hx ha) ha

lemma cd_time (hx : x ∈ domain l) : ContDiffAt ℝ 201 F.t x :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.comp x (h.cd hx)

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {i : E → V 4} {e : E → ℝ} (hi : ContDiffAt ℝ 201 i z) (he : ContDiffAt ℝ 201 e z)
    (hx : i z ∈ domain l) (ha : 0 ≤ e z) :
    ContDiffAt ℝ 201 (fun u => F.rise l (i u) (e u)) z ∧
    ∀ᶠ u in 𝓝 z, F.Lives l (i u) (e u) := by
  have d := ((h.cd_time hx).comp z hi).prodMk (hi.prodMk he)
  have p := h.lives hx ha
  refine ⟨?_, d.continuousAt.eventually (good.isOpen_flowSet.mem_nhds p)⟩
  apply (good.contDiffAt_flowMap p (by decide) (by decide) ?_).comp z d
  intro b hb
  exact (h.field (h.maps hx ((le_min (h.nonneg hx) ha).trans hb.1))).comp
    (f := Prod.snd) (b, _) contDiffAt_snd

end Good

/-! ### Spatial chart -/

variable (F)

/-- Label at height `s`. -/
def label (l : Leg) (s : ℝ) (x : V 4) := sp (F.A (F.rise l x s))

def chart (l : Leg) (s : ℝ) (x : V 4) := tx (F.t x) (F.label l s x)

def base (l : Leg) (s : ℝ) (x : V 3) := F.label l s (l.base x)

def inv (l : Leg) (β : V 3 → V 3) (y : V 4) :=
  F.rise l (l.base (β (sp y))) (y 0)

structure High (l : Leg) (F : Frame) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  straight (x : V 4) : x ∈ domain l → s ≤ F.t x → F.straight x

namespace Good
variable {F} (h : Good l F)
include h

lemma high : ∃ s, High l F s := by
  obtain ⟨a, ha⟩ := threshold h.leg (fun _ hx => (h.cd_time hx).continuousAt) h.straight
  exact ⟨max a 0, le_max_right .., fun x hx hs => ha x hx ((le_max_left ..).trans hs)⟩

lemma t_base (b : V 3) : F.t (l.base b) = 0 := by simp [h.eqn, wall]

variable {s : ℝ} (hs : High l F s)
include hs

lemma straight_segment : ∀ᶠ x in escape l,
    ∀ b ∈ uIcc (F.t x) s, F.straight (F.rise l x b) := by
  obtain ⟨c, hc, hb⟩ := h.bound
  obtain ⟨r, hr⟩ := threshold h.leg (fun _ hx => (h.cd hx).continuousAt.norm) h.straight
  filter_upwards [escape_domain, h.proper.eventually (eventually_ge_atTop (r+c*s))]
    with x hx hn b h'
  have p := h.nonneg hx
  have m := (le_min p hs.nonneg).trans h'.1
  have live := h.lives hx m
  rcases le_total s (F.t x) with high|low
  · apply hs.straight _ (h.maps hx m)
    rw [time live]
    exact (le_min high le_rfl).trans h'.1
  · apply hr _ (h.maps hx m)
    rw [uIcc_of_le low] at h'
    have hh := hb hx live m
    rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h'.1)] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left ((sub_le_self b p).trans h'.2) hc)
    linarith [norm_le_norm_sub_add (F.A x) (F.A (F.rise l x b))]

lemma end_eq : ∀ᶠ x in escape l, F.chart l s =ᶠ[𝓝 x] F.A := by
  filter_upwards [escape_domain, h.straight_segment hs] with x hx hseg
  let D (y : V 4) := DifferentiableAt ℝ F.A y ∧ fderiv ℝ F.A y (F.v y) = vertical
  have ev := good.eventually_segment (h.lives hx hs.nonneg) (A := {p | D p.2})
    (fun b hb => (continuous_snd.continuousAt (x := (b, F.rise l x b))).eventually
       (hseg b hb).2)
  have ct : ContinuousAt (fun z => (F.t z, z, s)) x :=
    (h.cd_time hx).continuousAt.prodMk (continuousAt_id.prodMk continuousAt_const)
  have live := (h.smooth contDiffAt_id contDiffAt_const hx hs.nonneg).2
  filter_upwards [ct.eventually ev, live] with z hz hl
  have f := constant (f := fun b => sp (F.A (F.rise l z b))) (a := F.t z) (b := s) (by
    intro b hb
    have i : D (F.rise l z b) := hz b hb
    have g := (i.1.hasFDerivAt.comp_hasDerivAt _ (deriv (good.uIcc_life hl hb))).sp
    rw [i.2, vertical, sp_tx] at g
    exact g)
  rw [chart, label, f, rise_self, t, tx_sp]

lemma cd_label (hx : x ∈ domain l) : ContDiffAt ℝ 201 (F.label l s) x :=
  contDiff_sp.contDiffAt.comp x ((h.cd (h.maps hx hs.nonneg)).comp
    (f := fun z => F.rise l z s) x
    (h.smooth contDiffAt_id contDiffAt_const hx hs.nonneg).1)

lemma cd_base : ContDiff ℝ 201 (F.base l s) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.cd_label hs (domain_base h.leg x)).comp x (h.leg.cd_base.contDiffAt.of_le (by decide))

lemma inj (x : V 3) : Function.Injective (fderiv ℝ (F.base l s) x) := by
  let Y x := F.rise l (l.base x) s
  let Z y := sp (F.rise l y 0)
  have hx := domain_base h.leg x
  have m : Y x ∈ domain l := h.maps hx hs.nonneg
  have live (x) := h.lives (domain_base h.leg x) hs.nonneg
  have height (x) : F.t (Y x) = s := time (live x)
  have dY : DifferentiableAt ℝ Y x :=
    (h.smooth (h.leg.cd_base.contDiffAt.of_le (by decide)) contDiffAt_const
      hx hs.nonneg).1.differentiableAt
        (by decide)
  have dZ : DifferentiableAt ℝ Z (Y x) := (contDiff_sp.contDiffAt.comp _
    (f := fun y => F.rise l y 0)
    (h.smooth contDiffAt_id contDiffAt_const m le_rfl).1).differentiableAt (by decide)
  have id1 : F.A ∘ Y = (tx s) ∘ (F.base l s) := by
    funext x
    exact (tx_sp (F.A (Y x))).symm.trans (congrArg (fun t => tx t _) (height x))
  have id2 : Z ∘ Y = id := by
    funext x
    change sp (F.rise l (F.rise l (l.base x) s) 0) = x
    rw [twice (live x) (h.lives (domain_base h.leg x) le_rfl),
      ← h.t_base x, rise_self, Leg.sp_base]
  rw [injective_iff_map_eq_zero]
  intro v hv
  have ct : ContDiff ℝ ∞ (tx s : V 3 → V 4) := contDiff_const.tx contDiff_id
  have e : fderiv ℝ Y x v = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero (hs.straight _ m (height x).ge).1
    rw [jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp x ((h.cd m).differentiableAt (by decide)) dY,
      id1, fderiv_comp x (ct.differentiable (by decide) _)
        ((h.cd_base hs).differentiable (by decide) _),
      ContinuousLinearMap.comp_apply, hv, map_zero]
  have e' : fderiv ℝ (Z ∘ Y) x v = 0 := by
    rw [fderiv_comp _ dZ dY, ContinuousLinearMap.comp_apply, e, map_zero]
  simpa [id2] using e'

lemma base_proper : IsProperMap (F.base l s) := by
  have hb : Tendsto l.base (cocompact (V 3)) (escape l) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr (.of_forall (domain_base h.leg))⟩
    refine tendsto_atTop_mono (f := fun x => ‖x‖ ^ 2) ?_
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop)
    intro x
    refine le_trans ?_ (size_rad (domain_base h.leg x))
    rw [Leg.sp_base]
    exact pow_le_pow_left₀ (norm_nonneg x) (norm_le_rad x) _
  have H : Tendsto (norm ∘ F.base l s) (cocompact (V 3)) atTop := by
    apply (h.proper.comp hb).congr'
    filter_upwards [hb.eventually (h.end_eq hs)] with x hx
    simp [← hx.eq_of_nhds, chart, h.t_base, norm_tx, base]
  rw [← tendsto_comap_iff, comap_norm_atTop, Metric.cobounded_eq_cocompact] at H
  exact isProperMap_iff_tendsto_cocompact.mpr ⟨(h.cd_base hs).continuous, H⟩

omit h hs in
lemma hadamard (f : V 3 → V 3) (hf : ContDiff ℝ 201 f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x)) (hp : IsProperMap f) :
    ∃ e : V 3 ≃ₜ V 3, ⇑e = f ∧ ContDiff ℝ 201 e.symm := by
  let D (x : V 3) : V 3 ≃L[ℝ] V 3 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr (hi x))
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (hi x)))
  have d (x) : HasFDerivAt f (D x : V 3 →L[ℝ] V 3) x :=
    (hf.differentiable (by decide) x).hasFDerivAt
  have cov : IsCoveringMap f := by
    intro y
    have loc : ∀ x ∈ f ⁻¹' {y}, ∃ g : OpenPartialHomeomorph (V 3) (V 3),
        x ∈ g.source ∧ ⇑g = f := fun x _ =>
      ⟨_, hf.contDiffAt.mem_toOpenPartialHomeomorph_source (d x) (by decide), rfl⟩
    exact hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
      ((hp.isCompact_preimage isCompact_singleton).finite
        (.of_openPartialHomeomorph f Subset.rfl loc)) loc
  obtain ⟨g, ⟨hg, he⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id _) (f 0) 0 rfl
  change f ∘ g = id at he
  have e' : g ∘ f = id := cov.eq_of_comp_eq (g.continuous.comp hf.continuous)
    continuous_id (by rw [← Function.comp_assoc, he]; rfl) 0 hg
  let e : V 3 ≃ₜ V 3 :=
    ⟨⟨f, g, congrFun e', congrFun he⟩, hf.continuous, g.continuous⟩
  exact ⟨e, rfl, e.contDiff_symm d hf⟩

lemma left (e : V 3 ≃ₜ V 3) (he : ⇑e = F.base l s) (hx : x ∈ domain l) :
    ∀ᶠ z in 𝓝 x, F.inv l e.symm (F.chart l s z) = z := by
  filter_upwards [(h.smooth contDiffAt_id contDiffAt_const hx hs.nonneg).2,
    (h.smooth contDiffAt_id contDiffAt_const hx le_rfl).2]
    with z (hz : F.Lives l z s) (hl : F.Lives l z 0)
  let b := sp (F.rise l z 0)
  have hb : l.base b = F.rise l z 0 := by
    symm
    apply l.depth_eq_zero.mp
    have := time hl
    rwa [h.eqn, wall, mul_eq_zero_iff_right (h.gain (mem hl le_rfl)).2.ne'] at this
  have e1 : e b = F.label l s z := by rw [he, base, hb, label, label, twice hl hz]
  rw [inv, chart, sp_tx, ← e1, e.symm_apply_apply, hb, tx_zero,
    twice hl (good.uIcc_life hl left_mem_uIcc), rise_self]

omit hs in
lemma inv_smooth (β : V 3 → V 3) (hb : ContDiff ℝ 201 β) {y : V 4} (hy : 0 ≤ y 0) :
    ContDiffAt ℝ 201 (F.inv l β) y ∧
    ∀ᶠ z in 𝓝 y, F.Lives l (l.base (β (sp z))) (z 0) :=
  h.smooth ((h.leg.cd_base.of_le (by decide)).comp (hb.comp contDiff_sp)).contDiffAt
    (contDiff_apply ℝ ℝ 0).contDiffAt (domain_base h.leg _) hy

lemma right (e : V 3 ≃ₜ V 3) (he : ⇑e = F.base l s) (hb : ContDiff ℝ 201 e.symm)
    {y : V 4} (hy : 0 ≤ y 0) :
    ∀ᶠ z in 𝓝 y, F.chart l s (F.inv l e.symm z) = z := by
  filter_upwards [(h.inv_smooth e.symm hb hy).2] with z hz
  rw [chart, inv, time hz, label, twice hz (h.lives (domain_base h.leg _) hs.nonneg)]
  change tx _ (F.base l s _) = _
  rw [← he, e.apply_symm_apply, tx_sp]

end Good
end Frame

include hl in
theorem End.bridge {q : V 4 → V 4} {w : V 4 → ℝ} (hq : End l q w) :
    ∃ e f r φ, Bridge l q e f r φ := by
  obtain ⟨F, h, hq⟩ := Frame.obtain_frame hl hq
  obtain ⟨s, hs⟩ := h.high
  obtain ⟨φ, hφ, hb⟩ := Frame.Good.hadamard _ (h.cd_base hs) (h.inj hs) (h.base_proper hs)
  refine ⟨F.chart l s, F.inv l φ.symm, F.r, φ, {
    cd := fun hx => (h.cd_time hx).tx (h.cd_label hs hx)
    inv := fun hy => (h.inv_smooth _ hb hy).1
    maps := fun hx => h.nonneg hx
    back := fun hy => h.maps (domain_base hl _) hy
    left := h.left hs _ hφ
    right := h.right hs _ hφ hb
    temporal := h.temp
    depth := congrFun h.eqn
    gain := h.gain
    bottom := ?_
    cd_bottom := hφ.symm ▸ h.cd_base hs
    cd_symm := hb
    end_eq := ?_
  }⟩
  · intro x
    rw [Frame.chart, h.t_base, hφ]; rfl
  · filter_upwards [h.end_eq hs, hq] with x hx hx'
    exact hx.trans hx'

end Transport

open Wedge Ultra

/-! ## Chart changes on the static tail

We use `x` for leg coordinates, `p` for Wedge coordinates, `y` for half-space
coordinates.
-/

def enter (l : Leg) : V 4 → V 4 := l.bend ∘ raw l.m

def leave (l : Leg) : V 4 → V 4 := rawInv l.m ∘ l.bend

structure Match (l : Leg) (x p : V 4) : Prop where
  leg : l.Good 242
  large : l.r < D x
  zone : Zone l.m p
  eq : enter l p = x

variable {l : Leg} {x p : V 4}

/-! Some convenient calculus facts. -/

lemma D_continuous : Continuous D := continuous_rad.comp continuous_sp

lemma D_open {a : ℝ} (hx : a < D x) : ∀ᶠ z in 𝓝 x, a < D z :=
  D_continuous.continuousAt.eventually (lt_mem_nhds hx)

local instance : Fact (1 ≤ ∞) := ⟨by decide⟩
local instance : Fact (1 ≤ (242 : ℕ∞ω)) := ⟨by decide⟩
local instance : Fact (1 ≤ (201 : ℕ∞ω)) := ⟨by decide⟩

section
variable {n : ℕ∞ω} [Fact (1 ≤ n)] {f g : V 4 → V 4}

lemma diff (h : ContDiffAt ℝ n f x) : DifferentiableAt ℝ f x :=
  (h.of_le (Fact.out : 1 ≤ n)).differentiableAt one_ne_zero

lemma ediff (h : ContDiffAt ℝ n f x) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  ((h.of_le (Fact.out : 1 ≤ n)).eventually (by decide)).mono
    fun _ i => i.differentiableAt one_ne_zero

lemma left_jac (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) :
    jacmat g (f x) * jacmat f x = 1 := by
  rw [← jacmat_comp (diff hg) (diff hf), h.jacmat_eq, jacmat_id]

lemma left_det (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) :
    (jacmat f x).det ≠ 0 := by
  intro e
  have := congrArg Matrix.det (left_jac hf hg h)
  rw [Matrix.det_mul, e, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

open Coord in
lemma pull_chain (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    {k : V 4 → V 4} (h : k =ᶠ[𝓝 x] g ∘ f)
    {a b : V 4 → Mat 4 4} (he : pullback g a =ᶠ[𝓝 (f x)] b) :
    pullback k a =ᶠ[𝓝 x] pullback f b := by
  apply (pullback_congr h _).trans
  filter_upwards [ediff hf, hf.continuousAt.eventually ((ediff hg).and he)] with y h1 h2
  rw [pullback_comp h2.1 h1, pullback, h2.2]; rfl

lemma row (h : ContDiffAt ℝ n f x) (v) :
    fderiv ℝ (fun y => f y 0) x v = (jacmat f x *ᵥ v) 0 := by
  rw [fderiv_apply (diff h), jacmat_mulVec]
  rfl
end

namespace Match
variable (h : Match l x p)
include h

lemma bend : l.bend x = raw l.m p := by rw [← h.eq, enter, Function.comp_apply, Leg.bend_bend]

lemma space : sp x = mark l.m (sp p) := by rw [← l.sp_bend, h.bend, sp_raw]

lemma outer : Static.Outer l.m (sp x) := h.leg.outer h.large

lemma outer' : Static.Outer l.m (sp (raw l.m p)) := by rw [← h.bend, Leg.sp_bend]; exact h.outer

variable [Chart]

lemma lower : D p < D x := by
  simpa [D, h.space] using h.zone.1.markFacts.lower

lemma factor : Static.F l.m (sp x) = ratio (2*l.m / D p) := by
  rw [h.space]
  exact h.zone.1.markFacts.F

lemma bend_zero : l.bend x 0 = Static.F l.m (sp x) * p 0 := by
  rw [h.bend, h.factor]
  rfl

lemma zone_bend : Static.Zone l.m (l.bend x) := by rw [h.bend]; exact h.zone.rawFacts.zone

lemma back : leave l x = p := by
  rw [leave, Function.comp_apply, h.bend, h.zone.rawFacts.inv_raw]

lemma scale : l.Ω x = l.R * Far.y p := by
  rw [h.leg.Ω_tail x h.large h.zone_bend, h.bend, h.zone.rawFacts.y]

variable [Static.API]

lemma cd_enter : ContDiffAt ℝ ∞ (enter l) p :=
  (Static.API.bend_cd l.R h.outer').comp p h.zone.rawFacts.smooth.cd

lemma cd_leave : ContDiffAt ℝ ∞ (leave l) x :=
  (Chart.rawInv_cd (p := l.bend x) (by rw [Leg.sp_bend]; exact h.outer)).comp x
    (Static.API.bend_cd l.R h.outer)

lemma ev_enter : ∀ᶠ p' in 𝓝 p, Match l (enter l p') p' := by
  have he : l.r < D (enter l p) := by rw [h.eq]; exact h.large
  filter_upwards [h.zone.eventually, h.cd_enter.continuousAt.eventually (D_open he)] with p hz hr
  exact ⟨h.leg, hr, hz, rfl⟩

lemma ev_leave : ∀ᶠ z in 𝓝 x, Match l z (leave l z) := by
  have hz : Zone l.m (leave l x) := h.back.symm ▸ h.zone
  filter_upwards [D_open h.large, h.cd_leave.continuousAt.eventually hz.eventually] with z hr hz
  exact ⟨h.leg, hr, hz, by
    have ho : Static.Outer l.m (sp (l.bend z)) := by rw [Leg.sp_bend]; exact h.leg.outer hr
    rw [enter, leave, Function.comp_apply, Function.comp_apply,
      Chart.raw_rawInv ho hz.1, Leg.bend_bend]⟩

lemma det_enter : (jacmat (enter l) p).det ≠ 0 :=
  left_det h.cd_enter (g := leave l) (by rw [h.eq]; exact h.cd_leave)
    (h.ev_enter.mono fun _ h => h.back)

lemma det_leave : (jacmat (leave l) x).det ≠ 0 :=
  left_det h.cd_leave (g := enter l) (by rw [h.back]; exact h.cd_enter)
    (h.ev_leave.mono fun _ h => h.eq)

lemma metric : Coord.pullback (enter l) l.g p = l.R ^ 2 • Wedge.h l.m p := by
  have cd : ContDiffAt ℝ ∞ l.bend x := Static.API.bend_cd l.R h.outer
  have comp : l.bend ∘ enter l = raw l.m := by funext z; exact l.bend_bend _
  have jac : jacmat l.bend x * jacmat (enter l) p = jacmat (raw l.m) p := by
    rw [← h.eq, ← comp]
    exact (jacmat_comp (by rw [h.eq]; exact diff cd) (diff h.cd_enter)).symm
  rw [Coord.pullback, h.eq, h.leg.g_tail x h.large h.zone_bend, smul_pull, Coord.pullback,
    ← pull_mul, h.bend, jac]
  rfl

lemma physical : Coord.pullback (enter l) l.physical p = Far.phys (Wedge.h l.m) p := by
  rw [Coord.pullback, Leg.physical, smul_pull,
    show pull (l.g (enter l p)) _ = _ from h.metric,
    smul_smul, h.eq, h.scale, mul_inv_rev, mul_pow, mul_assoc,
    inv_pow l.R, inv_mul_cancel₀ (pow_ne_zero 2 h.leg.R_pos.ne'), mul_one]
  rfl

omit [Chart] in
lemma F_pos : 0 < Static.F l.m (sp x) :=
  lt_trans (by norm_num) h.outer.outerFacts.F_lower

lemma mem : x ∈ l.K ↔ p 0 ∈ Icc 0 1 := by
  rw [h.leg.K_tail x h.large, h.bend_zero, mem_Icc,
    mul_nonneg_iff_of_pos_left h.F_pos, mem_Icc]
  apply and_congr_right
  intro _
  rw [← mul_le_mul_iff_right₀ h.F_pos (b := p 0), mul_one]

lemma physical_mem : x ∈ domain l ↔ p 0 ∈ Ioc 0 1 := by
  change (x ∈ l.K ∧ 0 < _) ↔ _
  rw [h.mem, h.scale, Far.y, mul_pos_iff_of_pos_left h.leg.R_pos,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact ⟨fun i => ⟨i.2, i.1.2⟩, fun i => ⟨⟨i.1.le, i.2⟩, i.1⟩⟩

lemma face : x ∈ l.face ↔ p 0 = 0 := by
  change (x ∈ l.K ∧ l.Ω x = 0) ↔ _
  rw [h.mem, h.scale, Far.y, mul_eq_zero_iff_left h.leg.R_pos.ne',
    mul_eq_zero_iff_left (Real.exp_ne_zero _)]
  exact ⟨And.right, fun e => ⟨by rw [e]; exact left_mem_Icc.mpr zero_le_one, e⟩⟩

lemma germ (hp : p 0 = 0) : Scri.WedgeGerm l (enter l) p :=
  ⟨h.ev_enter.mono fun _ i => i.cd_enter,
    by rw [h.eq]; exact h.face.mpr hp,
    h.ev_enter.mono fun _ i => i.metric,
    h.ev_enter.mono fun _ i => i.scale, h.det_enter⟩

end Match

section
variable [Chart] (hl : l.Good 242)
include hl

lemma realize (hp : Zone l.m p) (hr : l.r < D p) : Match l (enter l p) p := by
  refine ⟨hl, hr.trans ?_, hp, rfl⟩
  rw [D, D, enter, Function.comp_apply, Leg.sp_bend, sp_raw]
  exact hp.1.markFacts.lower

variable [Static.API]

lemma reach (b : ℝ) : ∃ c, ∀ x ∈ l.K, c < D x →
    Match l x (leave l x) ∧ b < D (leave l x) := by
  let a := max b (Wedge.base l.m)
  refine ⟨max l.r (a * 3), ?_⟩
  intro x hx hr
  obtain ⟨hr, h3⟩ := max_lt_iff.mp hr
  have ha := (base_nonneg hl.mass).trans (show _ ≤ a from le_max_right ..)
  have hf := (hl.outer hr).outerFacts
  have hp : 0 < Static.F l.m (sp x) := lt_trans (by norm_num) hf.F_lower
  have e : leave l x = (Static.F l.m (sp x))⁻¹ • l.bend x := by simp [leave, rawInv]
  have hm := (hl.K_tail x hr).mp hx
  have hd : a < D (leave l x) := by
    rw [D, e, sp_smul, Leg.sp_bend, rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
      lt_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (hf.F_upper.le.trans (by norm_num : _ ≤ (3:ℝ))) ha).trans_lt h3
  have he : Wedge.End l.m (sp (leave l x)) := ⟨hl.mass, (le_max_right ..).trans_lt hd⟩
  refine ⟨⟨hl, hr, ⟨he, ?_⟩, ?_⟩, (le_max_left ..).trans_lt hd⟩
  · rw [e, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact ⟨lt_of_lt_of_le (by norm_num) (div_nonneg hm.1 hp.le),
      lt_of_le_of_lt ((div_le_one hp).mpr hm.2) (by norm_num)⟩
  · have ho : Static.Outer l.m (sp (l.bend x)) := by rw [Leg.sp_bend]; exact hl.outer hr
    simp [enter, leave, Chart.raw_rawInv ho he]

lemma tail : Scri.Tail l (enter l) (leave l) := by
  constructor
  · refine ⟨max l.r (Wedge.base l.m), fun p hr hp => ?_⟩
    obtain ⟨hr, hd⟩ := max_lt_iff.mp hr
    exact (realize hl ⟨⟨hl.mass, hd⟩, by rw [hp]; norm_num⟩ hr).germ hp
  · intro b
    obtain ⟨c, hc⟩ := reach hl b
    refine ⟨c, fun x hx hd => ?_⟩
    obtain ⟨h, hb⟩ := hc x hx.1 hd
    exact ⟨hb, h.face.mp hx, h.ev_leave.mono fun _ i => ⟨i.cd_leave, i.eq⟩⟩

end

/-! ## Time orientation on the static tail -/

lemma d_vertical {f : V 4 → V 4} {s : ℝ} {b : V 3} {n : ℕ∞ω} [Fact (1 ≤ n)]
    (cf : ContDiffAt ℝ n f (tx s b)) :
    HasDerivAt (fun t => f (tx t b) 0) (jacmat f (tx s b) 0 0) s := by
  have h := hasDerivAt_tx_left
    ((differentiableAt_apply 0 _).comp _ (diff cf))
  rw [pd, Function.comp_def, row cf] at h
  simpa [Matrix.mulVec] using h

namespace Match
variable [Chart] [Static.API] (h : Match l x p)
include h

lemma negative : jacmat (enter l) p 0 0 < 0 := by
  have d := d_vertical (n := ∞) (s := p 0) (b := sp p) (f := enter l)
    (by rw [tx_sp]; exact h.cd_enter)
  rw [tx_sp] at d
  have e (t) : enter l (tx t (sp p)) 0 =
      Static.B l.m l.R (mark l.m (sp p)) - Static.F l.m (sp x) * t := by
    rw [enter, Function.comp_apply, Leg.bend_zero, sp_raw, sp_tx, raw, D, sp_tx, h.factor]
    rfl
  simp_rw [e] at d
  rw [d.unique (((hasDerivAt_id' _).const_mul _).const_sub _)]
  simpa using h.F_pos

lemma cone (hx : x ∈ l.K) :
    (Cone.ofSlice (l.g x)).pull (jacmat (enter l) p) =
      (Far.cone (Wedge.h l.m p) p).scale (l.R^2) := by
  have hs := (h.leg.eqs hx).sliced
  have hd := h.zone.metricFacts.dn
  have hr := sq_pos_of_pos h.leg.R_pos
  have hm := h.metric
  rw [Coord.pullback, h.eq] at hm
  have hp := ((Far.cone _ _).scale_causal hr).mpr hd.causal_neg_Y
  refine (Cone.pull_good_iff.mpr ⟨hs.good, h.det_enter⟩).eq_of_causal
    ((Cone.scale_good_iff hr).mpr hd.good) hm ?_ hp (by simp)
  apply (Cone.ofSlice _).causal_pull_of
  apply hs.causal_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [← bil_pull, hm]
    exact hp.1
  · simpa [Matrix.mulVec] using h.negative.le

lemma causal (hx : x ∈ l.K) {v : V 4} (hv : (Cone.ofSlice (l.g x)).causal v) :
    (Far.cone (Wedge.h l.m p) p).causal (jacmat (leave l) x *ᵥ v) := by
  rw [← Cone.scale_causal _ (sq_pos_of_pos h.leg.R_pos), ← h.cone hx]
  apply (Cone.ofSlice _).causal_pull_of
  have e := left_jac h.cd_leave (g := enter l) (by rw [h.back]; exact h.cd_enter)
    (h.ev_leave.mono fun _ i => i.eq)
  rw [h.back] at e
  rwa [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

lemma temporal (hx : x ∈ domain l) :
    Temporal l x (fun z => cart l.m 0 (leave l z) 0) := by
  have c := h.zone.cartFacts (h.physical_mem.mp hx).1 0
  have cd : ContDiffAt ℝ ∞ (cart l.m 0) (leave l x) := by rw [h.back]; exact c.cd
  intro v hv hn
  let u := jacmat (leave l) x *ᵥ v
  have hu := h.causal hx.1 hv
  have hd := h.zone.metricFacts.dn
  have un : u ≠ 0 := fun he => hn (Matrix.eq_zero_of_mulVec_eq_zero h.det_leave he)
  have he := hd.temporal u hu un
  change 0 < fderiv ℝ (fun z => (cart l.m 0 ∘ leave l) z 0) x v
  rw [row (cd.comp x h.cd_leave), jacmat_comp (diff cd) (diff h.cd_leave),
    ← Matrix.mulVec_mulVec, h.back]
  change 0 < jacmat (cart l.m 0) p 0 ⬝ᵥ u
  obtain ⟨a, pa, b, pb, eq⟩ := c.dt
  rw [eq, sub_eq_add_neg, ← smul_neg, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  rw [sub_eq_add_neg, add_dotProduct] at he
  rcases (hd.mono_dt u hu).eq_or_lt with hz|hp
  · rw [← hz, zero_add] at he
    exact add_pos_of_nonneg_of_pos (mul_nonneg pa.le hz.le) (mul_pos pb he)
  · exact add_pos_of_pos_of_nonneg (mul_pos pa hp) (mul_nonneg pb.le (hd.mono_neg_dy u hu))

end Match

/-! ## Assembling the chart on the end -/

/-- An escape test in hyperpoint notation. If a continuous observable on
the domain goes to infinity without going to spatial infinity, we are
approaching a point of the face. -/
lemma approach (hl : l.Good 242) (z : Hy (V 4)) (hz : Ev (z ∈ domain l))
    {a : ℝ} (ha : Ev (D z ≤ a))
    {f : V 4 → ℝ} (cf : ∀ x ∈ domain l, ContinuousAt f x) (hf : Near atTop (f z)) :
    ∃ x ∈ l.face, Near (𝓝 x) z := by
  obtain ⟨x, ⟨hx, _⟩, h⟩ := (hl.compact a).exists_near (x := z)
    (by filter_upwards [hz, ha] with i h k using ⟨h.1, k⟩)
  refine ⟨x, ⟨hx, ?_⟩, h⟩
  rcases (hl.Ω_nonneg x hx).eq_or_lt with e | hp
  · exact e.symm
  · have : Ev False := by
      have h1 : Ev (f z < f x + 1) :=
        (h.map_nhds (cf x ⟨hx, hp⟩)).ev (gt_mem_nhds (lt_add_one _))
      filter_upwards [h1, hf.ev (eventually_ge_atTop (f x + 1))]
        with i h k using h.not_ge k
    exact this.exists.choose_spec.elim

lemma outside (hl : l.Good 242) {P : V 4 → Prop}
    (tail : ∃ b, ∀ x ∈ domain l, b < D x → P x)
    (face : ∀ x ∈ l.face, ∀ᶠ z in 𝓝[domain l] x, P z) :
    ∀ᶠ x in escape l, P x := by
  obtain ⟨b, hb⟩ := tail
  have : (escape l).IsCountablyGenerated := by unfold escape; infer_instance
  apply eventually_iff_near.mpr
  intro z hz
  have hd := hz.ev escape_domain
  by_cases ha : Ev (D z ≤ b)
  · obtain ⟨x, hx, h⟩ := approach hl z hd ha
      (fun _ hx => (cd_size hl hx).continuousAt) (hz.map size_top)
    exact (h.within hd).ev (face x hx)
  filter_upwards [hd, ev_not.mpr ha] with i h k using hb _ h (lt_of_not_ge k)

def multiplier (l : Leg) (q : V 4 → V 4) (z : V 4) :=
  if l.depth z = 0 then gain l.m (leave l z) else q z 0 / l.depth z

namespace Match
variable [Chart] [Static.API] (h : Match l x p)
include h

omit [Chart] [Static.API] in
lemma depth : l.depth x = Static.F l.m (sp (raw l.m p)) - raw l.m p 0 := by
  rw [h.leg.depth_tail h.large, ← h.bend, Leg.sp_bend]

lemma gain {q : V 4 → V 4} (hx : x ∈ domain l)
    (hq : q =ᶠ[𝓝 x] cart l.m 0 ∘ leave l) :
    ∀ᶠ z in 𝓝 x, multiplier l q z = Wedge.gain l.m (leave l z) ∧
      q z 0 = l.depth z * multiplier l q z := by
  have ht : 0 < leave l x 0 := by rw [h.back]; exact (h.physical_mem.mp hx).1
  filter_upwards [h.ev_leave, hq,
    ((continuous_apply 0).continuousAt.comp h.cd_leave.continuousAt).eventually
      (lt_mem_nhds ht)] with z hz he hp
  have e : q z 0 = l.depth z * Wedge.gain l.m (leave l z) := by
    rw [he, Function.comp_apply, cart_zero, zero_add,
      (hz.zone.cartFacts hp 0).gain_eq, hz.depth, mul_comm]
  have e' : multiplier l q z = Wedge.gain l.m (leave l z) := by
    rw [multiplier, e]
    split
    · rfl
    · exact mul_div_cancel_left₀ _ (by assumption)
  exact ⟨e', by rw [e, e']⟩
end Match

namespace Local
variable (hl : l.Good 242) {q : V 4 → V 4} (h : Scri.Local l (leave l) q)
include hl h

lemma multiplier_top_face (hx : x ∈ l.face) :
    Tendsto (multiplier l q) (𝓝[domain l] x) atTop := by
  have cd := hl.cd_depth.continuous.continuousAt (x := x)
  have hp := hl.face_depth_pos hx
  apply ((h.time hx).atTop_mul_pos (inv_pos.mpr hp)
    (cd.tendsto.inv₀ hp.ne' |>.mono_left nhdsWithin_le_nhds)).congr'
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [cd.eventually_ne hp.ne'] with z hz
  rw [multiplier, ite_eq_right hz, div_eq_mul_inv]

variable [Chart] [Static.API]

lemma tail (b : ℝ) : ∃ c, ∀ x ∈ domain l, c < D x →
    ∃ p, Match l x p ∧ b < D p ∧ q =ᶠ[𝓝 x] cart l.m 0 ∘ leave l := by
  obtain ⟨c, hc⟩ := reach hl b
  obtain ⟨a, ha⟩ := h.exterior
  refine ⟨max a c, fun x hx hr => ?_⟩
  obtain ⟨hr, hd⟩ := max_lt_iff.mp hr
  obtain ⟨m, hb⟩ := hc x hx.1 hd
  exact ⟨_, m, hb, (D_open hr).mono fun z hz => ha z hz⟩

lemma multiplier_top : Tendsto (multiplier l q) (escape l) atTop := by
  refine tendsto_atTop.mpr fun b => outside hl ?_ (fun _ hx =>
    (multiplier_top_face hl h hx).eventually (eventually_ge_atTop b))
  obtain ⟨c, hc⟩ := tail hl h (b*4)
  refine ⟨c, fun x hx hr => ?_⟩
  obtain ⟨p, m, hb, he⟩ := hc x hx hr
  rw [(m.gain hx he).self_of_nhds.1, m.back]
  linarith [(m.zone.cartFacts (m.physical_mem.mp hx).1 0).gain_lower]

lemma proper : Tendsto (fun x => ‖q x‖) (escape l) atTop := by
  refine tendsto_atTop.mpr fun b => outside hl ?_ ?_
  · obtain ⟨c, hc⟩ := tail hl h (√(3:ℝ) * b)
    refine ⟨c, fun x hx hr => ?_⟩
    obtain ⟨p, m, hb, he⟩ := hc x hx hr
    have hf := m.zone.cartFacts (m.physical_mem.mp hx).1 0
    have he' : rad (sp (q x)) = Wedge.r l.m p := by
      rw [he.eq_of_nhds, Function.comp_apply, m.back, hf.radius]
    apply le_trans _ (norm_sp_le _)
    apply (mul_le_mul_iff_right₀ (show 0 < √(3:ℝ) by positivity)).mp
    refine ((hb.trans hf.r_lower).trans_eq he'.symm).le.trans ?_
    simpa using rad_le (sp (q x))
  · intro x hx
    exact ((h.time hx).eventually (eventually_ge_atTop b)).mono fun z hz =>
      hz.trans ((le_abs_self _).trans (norm_le_pi_norm (q z) 0))

lemma build : Reference.End l q (multiplier l q) := by
  refine ⟨outside hl ?_ ?_, proper hl h, multiplier_top hl h⟩
  · obtain ⟨c, hc⟩ := tail hl h 0
    refine ⟨c, fun x hx hr => ?_⟩
    obtain ⟨p, m, -, he⟩ := hc x hx hr
    have hf := m.zone.cartFacts (m.physical_mem.mp hx).1 0
    rw [← m.back] at hf
    have eh := m.gain hx he
    refine ⟨(hf.cd.comp x m.cd_leave |>.of_le (by decide)).congr_of_eventuallyEq he, ?_, ?_,
      (hf.gain_cd.comp x m.cd_leave |>.of_le (by decide)).congr_of_eventuallyEq
        (eh.mono fun _ => And.left),
      eh.mono fun _ => And.right⟩
    · rw [he.jacmat_eq, jacmat_comp (diff hf.cd) (diff m.cd_leave), Matrix.det_mul]
      exact mul_ne_zero hf.det m.det_leave
    · have e : (fun z => q z 0) =ᶠ[𝓝 x] fun z => cart l.m 0 (leave l z) 0 :=
        he.mono fun _ h => congrFun h 0
      unfold Temporal
      rw [e.fderiv_eq]
      exact m.temporal hx
  · intro x hx
    filter_upwards [h.coordinates hx, eventually_nhdsWithin_of_eventually_nhds
      (hl.cd_depth.continuous.continuousAt.eventually_ne (hl.face_depth_pos hx).ne')]
      with z hz hd
    have ne := hl.cd_depth.continuous.continuousAt.eventually_ne hd
    have cd := (contDiff_apply ℝ ℝ 0).contDiffAt.comp z hz.1
    refine ⟨hz.1, hz.2.1, ?_,
      (cd.div hl.cd_depth.contDiffAt hd).congr_of_eventuallyEq ?_, ?_⟩
    · intro v hv hn
      rw [row hz.1]
      exact hz.2.2 v hv hn
    · filter_upwards [ne] with _ hu
      rw [multiplier, ite_eq_right hu]; rfl
    · filter_upwards [ne] with _ hu
      rw [multiplier, ite_eq_right hu, mul_div_cancel₀ _ hu]

end Local

/-! ## The physical metric and data -/

section
variable {k : ℕ∞ω} (hl : l.Good k)
include hl

lemma physical_regular (hx : x ∈ domain l) :
    ∀ᶠ z in 𝓝 x, Coord.IsMetricAt k l.physical z ∧ Coord.ricci l.physical z = 0 := by
  filter_upwards [hl.equations _ hx.1,
    (hl.eqs hx.1).cdΩ.continuousAt.eventually (lt_mem_nhds hx.2)] with z h
    (hp : 0 < l.Ω z)
  have m := h.metric
  have s := (sliced_smul_iff (sq_pos_of_pos (inv_pos.mpr hp))).mpr h.sliced
  exact ⟨⟨((h.cdΩ.inv hp.ne').pow _).smul m.contDiffAt,
    m.eventually_isSymm.mono (fun _ k => k.smul _), s.det_ne⟩, h.ricci hp.ne'⟩

lemma physical_sliced {f e : V 4 → V 4} {n : ℕ∞ω} [Fact (1 ≤ n)] {y}
    (hx : f y ∈ domain l)
    (cf : ContDiffAt ℝ n f y) (ce : ContDiffAt ℝ n e (f y))
    (he : e ∘ f =ᶠ[𝓝 y] id)
    (h : Temporal l (f y) (fun z => e z 0)) :
    Sliced (Coord.pullback f l.physical y) := by
  let c := Cone.ofSlice (l.g (f y))
  have g : c.Good := (hl.eqs hx.1).sliced.good
  have d := left_det cf ce he
  rw [Coord.pullback, Leg.physical, smul_pull, sliced_smul_iff
    (sq_pos_of_pos (inv_pos.mpr hx.2))]
  apply (Cone.pull_good_iff.mpr ⟨g, d⟩).sliced
  intro v hv hn
  have h1 := h _ ((c.pull_causal d).mp hv)
    (fun e => hn (Matrix.eq_zero_of_mulVec_eq_zero d e))
  rw [row ce, Matrix.mulVec_mulVec, left_jac cf ce he, Matrix.one_mulVec] at h1
  simpa using h1

lemma det_shift [Fact (1 ≤ k)] (x) : (jacmat l.shift x).det ≠ 0 :=
  left_det hl.cd_shift.contDiffAt (hl.cd_depth.tx contDiff_sp).contDiffAt
    (.of_forall fun z => by simp)

/-- Regularity of the original data follows from the leg. -/
public lemma data_regular [SecondAPI] {n : ℕ∞ω} (hn : n + 1 + 1 ≤ k) : ContDiff ℝ n l.d := by
  have hn' : n + 1 ≤ k := le_self_add.trans hn
  have hlo : 1 ≤ k := le_add_self.trans hn'
  have hn0 := (zero_lt_one.trans_le hlo).ne'
  have : Fact (1 ≤ k) := ⟨hlo⟩
  have cp (x) : ContDiffAt ℝ n (l.d.flipK.pullback l.σ) x := by
    have hx : l.shift (tx 0 x) ∈ domain l := by
      rw [Leg.shift_tx_zero]
      exact ⟨hl.base_mem x, hl.Ω_base_pos x⟩
    rw [← hl.sliceData]
    apply Coord.contDiffAt_sliceData
    · exact ((physical_regular hl hx).self_of_nhds.1.of_le hn').pullback
        (hl.cd_shift.contDiffAt.of_le hn) (det_shift hl _)
    · apply physical_sliced hl hx hl.cd_shift.contDiffAt
        (hl.cd_depth.tx contDiff_sp).contDiffAt (.of_forall fun z => by simp)
      rw [Leg.shift_tx_zero]
      intro v hv hn
      rw [deriv_pd]
      exact hl.temporal_base x v hv hn
  have e : (l.d.flipK.pullback l.σ).pullback (Function.invFun l.σ) = l.d.flipK := by
    funext z
    rw [← Data.pullback_comp _ (hl.cd_σ.differentiable hn0 _) (hl.cd_inv.differentiable hn0 _),
      (Function.rightInverse_invFun hl.σ_bij.2).id, Data.pullback_id]
  have c : ContDiff ℝ n l.d.flipK := by
    rw [← e]
    exact contDiff_iff_contDiffAt.mpr fun x =>
      Data.contDiffAt_pullback (cp _) (hl.cd_inv.contDiffAt.of_le hn')
  rw [← Data.flipK_flipK l.d]
  exact c.fst.prodMk c.snd.neg

end

/-! ## Passing to half-space coordinates -/

structure Route where
  l : Leg
  leg : l.Good 242
  q : V 4 → V 4
  chart : Scri.Local l (leave l) q
  e : V 4 → V 4
  f : V 4 → V 4
  r : V 4 → ℝ
  φ : V 3 ≃ₜ V 3
  bridge : Bridge l q e f r φ

namespace Route

variable (R : Route) (T : ℝ) {y : V 4}

def down (T : ℝ) (y : V 4) := tx (y 0 - T) (sp y)
def forward := Scri.shift R.e T
def back := R.f ∘ down T
def metric := Coord.pullback (R.back T) R.l.physical
def mark := R.l.σ ∘ R.φ.symm

lemma cd_down : ContDiff ℝ 201 (down T) :=
  ((contDiff_apply ℝ ℝ 0).sub contDiff_const).tx contDiff_sp

lemma down_pos (hy : T ≤ y 0) : 0 ≤ down T y 0 := sub_nonneg.mpr hy

lemma cd (hx : x ∈ domain R.l) : ContDiffAt ℝ 201 (R.forward T) x :=
  (contDiffAt_const.add
    ((contDiff_apply ℝ ℝ 0).contDiffAt.comp x (R.bridge.cd hx))).tx
      (contDiff_sp.contDiffAt.comp x (R.bridge.cd hx))

lemma cb (hy : T ≤ y 0) : ContDiffAt ℝ 201 (R.back T) y :=
  (R.bridge.inv (down_pos T hy)).comp y (cd_down T).contDiffAt

lemma forward_mem (hx : x ∈ domain R.l) : T ≤ R.forward T x 0 :=
  le_add_of_nonneg_right (R.bridge.maps hx)

lemma back_mem (hy : T ≤ y 0) : R.back T y ∈ domain R.l :=
  R.bridge.back (down_pos T hy)

lemma left (hx : x ∈ domain R.l) : R.back T ∘ R.forward T =ᶠ[𝓝 x] id := by
  filter_upwards [R.bridge.left hx] with z hz
  simpa [back, forward, Scri.shift, down]

lemma right (hy : T ≤ y 0) : R.forward T ∘ R.back T =ᶠ[𝓝 y] id := by
  filter_upwards [(cd_down T).continuous.continuousAt.eventually
    (R.bridge.right (down_pos T hy))] with z hz
  simp only [forward, Scri.shift, back, Function.comp_apply, hz]
  simp [down]

lemma det_forward (hx : x ∈ domain R.l) : (jacmat (R.forward T) x).det ≠ 0 :=
  left_det (R.cd T hx) (R.cb T (R.forward_mem T hx)) (R.left T hx)

lemma det_back (hy : T ≤ y 0) : (jacmat (R.back T) y).det ≠ 0 :=
  left_det (R.cb T hy) (R.cd T (R.back_mem T hy)) (R.right T hy)

lemma pull (hx : x ∈ domain R.l) :
    Coord.pullback (R.forward T) (R.metric T) =ᶠ[𝓝 x] R.l.physical := by
  have h := pull_chain (R.cd T hx) (R.cb T (R.forward_mem T hx))
    (R.left T hx).symm (a := R.l.physical) .rfl
  rw [Coord.pullback_id] at h
  exact h.symm

lemma forward_base (z) : R.forward T (R.l.base z) = tx T (R.φ z) := by
  simp [forward, Scri.shift, R.bridge.bottom]

lemma back_base (z) : R.back T (tx T z) = R.l.base (R.φ.symm z) := by
  simpa [Function.comp_apply, R.forward_base] using
    (R.left T (domain_base R.leg (R.φ.symm z))).eq_of_nhds

lemma sliced (hy : T ≤ y 0) : Sliced (R.metric T y) := by
  have hx := R.back_mem T hy
  refine physical_sliced R.leg hx (R.cb T hy) (R.cd T hx) (R.right T hy) ?_
  change Temporal _ _ (fun z => T + R.e z 0)
  unfold Temporal
  rw [fderiv_const_add]
  exact R.bridge.temporal hx

lemma regular (hy : T ≤ y 0) : Coord.IsMetricAt 200 (R.metric T) y :=
  ((physical_regular R.leg (R.back_mem T hy)).self_of_nhds.1.of_le (by decide)).pullback
    (R.cb T hy) (R.det_back T hy)

lemma vacuum [CurvatureAPI] (hy : T ≤ y 0) : WP.VacuumAt 200 (R.metric T) y := by
  have m := R.regular T hy
  refine ⟨m.contDiffAt, ?_, ?_⟩
  · filter_upwards [m.contDiffAt.continuousAt (isOpen_sliced.mem_nhds (fun _ => R.sliced T hy)),
      m.eventually_isSymm] with z hz hm
    exact hz hm
  · have cb := R.cb T hy
    have cj := cb.jacmat (r := 200) (by decide)
    filter_upwards [cb.continuousAt.eventually (physical_regular R.leg (R.back_mem T hy)),
      (cb.of_le (show 3 ≤ _ by decide)).eventually (by decide),
      cj.matrix_det.continuousAt.eventually_ne (R.det_back T hy)] with z hx hz hd
    rw [metric, (hx.1.of_le (by decide)).ricci_pullback hz hd, Coord.pullback, hx.2, zero_pull]

/-! ## The marked data -/

lemma bij : Function.Bijective R.mark := R.leg.σ_bij.comp R.φ.symm.bijective

lemma cd_mark : ContDiff ℝ 201 R.mark :=
  (R.leg.cd_σ.of_le (by decide)).comp R.bridge.cd_symm

lemma cd_inv : ContDiff ℝ 201 (Function.invFun R.mark) := by
  have e : Function.invFun R.mark = R.φ ∘ Function.invFun R.l.σ := by
    funext x
    apply R.bij.injective
    rw [Function.rightInverse_invFun R.bij.surjective x,
      mark, Function.comp_apply, Function.comp_apply, R.φ.symm_apply_apply,
      Function.rightInverse_invFun R.leg.σ_bij.surjective x]
  rw [e]
  exact R.bridge.cd_bottom.comp (R.leg.cd_inv.of_le (by decide))

lemma pulled_data [SecondAPI] :
    R.l.d.flipK.pullback R.l.σ = (Coord.sliceData (R.metric T) T).pullback R.φ := by
  let f := R.forward T ∘ R.l.shift
  have e (z) : f (tx 0 z) = tx T (R.φ z) := by simp [f, R.forward_base]
  rw [← R.leg.sliceData]
  funext z
  have hx : R.l.shift (tx 0 z) ∈ domain R.l := by
    rw [Leg.shift_tx_zero]; exact domain_base R.leg z
  have hy : T ≤ tx T (R.φ z) 0 := le_rfl
  have c := R.cd T hx
  have cs := R.leg.cd_shift.contDiffAt (x := tx 0 z) |>.of_le (show 201 ≤ _ by decide)
  have cf : ContDiffAt ℝ 201 f (tx 0 z) := c.comp _ cs
  rw [Coord.sliceData_congr (pull_chain cs c .rfl (R.pull T hx)).symm]
  apply Coord.sliceData_pullback' ((R.regular T hy).of_le (by decide))
    (R.sliced T hy) (cf.of_le (by decide)) (.of_forall e)
  · rw [jacmat_comp (diff c) (diff cs), Matrix.det_mul]
    exact mul_ne_zero (R.det_forward T hx) (det_shift R.leg _)
  · have eqn (s) : f (tx s z) 0 = T + s * (R.r ∘ R.l.shift) (tx s z) := by
      simp [f, forward, Scri.shift, R.bridge.depth]
    have d := d_vertical cf
    simp_rw [eqn] at d
    have g := R.bridge.gain hx
    have dg := hasDerivAt_tx_left ((g.1.comp _ cs).differentiableAt (by decide))
    rw [d.unique (((hasDerivAt_id' _).mul dg).const_add T)]
    simpa only [Function.comp_apply, one_mul, zero_mul, add_zero] using g.2

lemma data [SecondAPI] : Coord.sliceData (R.metric T) T = R.l.d.flipK.pullback R.mark := by
  funext z
  have df := R.bridge.cd_symm.differentiable (by decide) z
  rw [mark, Data.pullback_comp _ (R.leg.cd_σ.differentiable (by decide) _) df,
    R.pulled_data T, ← Data.pullback_comp _
      (R.bridge.cd_bottom.differentiable (by decide) _) df,
    show R.φ ∘ R.φ.symm = id from funext R.φ.apply_symm_apply, Data.pullback_id]

/-! ## Stationary exterior match -/

/-- On the static tail, the chart is exactly the Cartesian chart. -/
lemma exact_tail :
    ∃ b, ∀ x ∈ domain R.l, b < D x → ∀ T,
      R.forward T =ᶠ[𝓝 x] cart R.l.m T ∘ leave R.l := by
  obtain ⟨a, ha⟩ := eventually_escape.mp R.bridge.end_eq
  obtain ⟨c, hc⟩ := R.chart.exterior
  refine ⟨max (a+1) c, fun x hx hr T => ?_⟩
  obtain ⟨hd, hr⟩ := max_lt_iff.mp hr
  have gs : a ≤ size R.l x :=
    le_trans (show a ≤ D x ^ 2 by nlinarith [sq_nonneg (D x - 1/2)]) (size_rad hx)
  filter_upwards [ha _ hx gs, D_open hr] with z he hz
  simp [forward, Scri.shift, he, hc _ hz, cart]

variable [Chart] [Static.API]

/-- If `y` comes from the tail where the forward chart agrees locally with
the exterior, likewise the inverse and the metric agree there. -/
lemma exterior_at (h : Match R.l x p) (hx : x ∈ domain R.l)
    (hq : R.forward T =ᶠ[𝓝 x] cart R.l.m T ∘ leave R.l) (hy : cart R.l.m T p = y) :
    R.back T y = x ∧ R.metric T =ᶠ[𝓝 y] exterior R.l.m T := by
  have c := h.zone.cartFacts (h.physical_mem.mp hx).1 T
  have ex : R.forward T x = y := by rw [hq.eq_of_nhds, Function.comp_apply, h.back, hy]
  have he : R.back T y = x := by rw [← ex]; exact (R.left T hx).eq_of_nhds
  have ey : inv R.l.m T y = p := by rw [← hy, c.inv_cart]
  have ci : ContDiffAt ℝ ∞ (inv R.l.m T) y := by rw [← hy]; exact c.inv_cd
  have ti : Tendsto (inv R.l.m T) (𝓝 y) (𝓝 p) := by rw [← ey]; exact ci.continuousAt
  have te : Tendsto (enter R.l ∘ inv R.l.m T) (𝓝 y) (𝓝 x) := by
    rw [← h.eq]; exact h.cd_enter.continuousAt.tendsto.comp ti
  have eci := c.cart_inv
  rw [hy] at eci
  have eqn : R.back T =ᶠ[𝓝 y] enter R.l ∘ inv R.l.m T := by
    filter_upwards [eci, ti.eventually h.ev_enter, te.eventually (R.left T hx),
      te.eventually hq] with z hz hm hleft eq
    rw [Function.comp_apply, eq, Function.comp_apply, Function.comp_apply, hm.back, hz] at hleft
    exact hleft
  refine ⟨he, pull_chain ci (by rw [ey]; exact h.cd_enter) eqn ?_⟩
  rw [ey]
  exact h.ev_enter.mono fun _ i => i.physical

lemma match_exterior :
    ∀ᶠ T in atTop, ∀ y : V 4, T ≤ y 0 → WP.α y < 2 →
      R.metric T =ᶠ[𝓝 y] exterior R.l.m T ∧
      (y 0 = T → R.mark (sp y) = label R.l.m (sp y)) := by
  obtain ⟨b, hb⟩ := R.exact_tail
  filter_upwards [eventually_ge_atTop (4 - cut R.l.m),
    eventually_ge_atTop (4 + 3 * max R.l.r b)] with T ht ht' y hy ha
  change y 0 - rad (sp y) - 2 < 2 at ha
  have ho : Outer R.l.m T y := ⟨R.leg.mass, hy, by unfold ret; linarith⟩
  let p := inv R.l.m T y
  have i := ho.invFacts
  have hd : max R.l.r b < D p := by
    have heu := (i.zone.cartFacts i.pos T).ret
    have hu := i.zone.1.retFacts.bound.2
    rw [i.cart_inv] at heu
    rw [← heu, ret] at hu
    unfold p; linarith
  obtain ⟨hr, hd'⟩ := max_lt_iff.mp hd
  have h := realize R.leg i.zone hr
  have hx := h.physical_mem.mpr ⟨i.pos, i.high⟩
  obtain ⟨he, hg⟩ := R.exterior_at T h hx (hb _ hx (hd'.trans h.lower) T) i.cart_inv
  refine ⟨hg, fun hy0 => ?_⟩
  have ey : tx T (sp y) = y := by rw [← hy0, tx_sp]
  have es : R.φ.symm (sp y) = sp (enter R.l p) := by
    rw [← he]
    conv_rhs => rw [← ey, R.back_base, Leg.sp_base]
  rw [mark, Function.comp_apply, es, R.leg.σ_tail _ h.large, h.space]
  exact (i.bottom hy0).2

/-! ## Decay

On the late interior cone the leg coordinate `x` must stay out of the spatial
tail (`α` would become very negative there), so tends to a face point.
The chart-extension agreement therefore applies, and this is exactly where
the dispersive bounds apply.
-/

lemma bounded : ∃ b, ∀ x ∈ domain R.l, -1 ≤ WP.α (R.forward T x) → D x ≤ b := by
  obtain ⟨a, ha⟩ := R.exact_tail
  obtain ⟨b, hb⟩ := reach R.leg T
  refine ⟨max a b, fun x hx he => le_of_not_gt ?_⟩
  intro hd
  obtain ⟨hr, hd⟩ := max_lt_iff.mp hd
  obtain ⟨m, hD⟩ := hb x hx.1 hd
  have hu := m.zone.1.retFacts.bound.1
  rw [← (m.zone.cartFacts (m.physical_mem.mp hx).1 T).ret, ret] at hu
  rw [(ha x hx hr T).eq_of_nhds, Function.comp_apply, WP.α, LR.t] at he
  linarith

lemma decay (y : Hy (V 4)) (ht : Near atTop (LR.t y))
    (ha : Ev (-1 ≤ WP.α y)) :
    LR.J 65 (LR.t y)⁻¹ (LR.dev (R.metric T)) y := by
  have hT : Ev (T ≤ y 0) := ht.ev (eventually_ge_atTop T)
  let z : Hy (V 4) := R.back T y
  have hz : Ev (z ∈ domain R.l) := hT.mono (R.back_mem T)
  have he : Ev (R.forward T z = y) := hT.mono fun hy => (R.right T hy).eq_of_nhds
  obtain ⟨b, hb⟩ := R.bounded T
  have hd : Ev (D z ≤ b) := by
    filter_upwards [hz, he, ha] with i h e a
    exact hb _ h (by rw [e]; exact a)
  have hf : Near atTop (R.forward T z 0) := ht.congr (he.mono fun h => congrFun h.symm 0)
  have cf x (hx : x ∈ domain R.l) : ContinuousAt (fun x => R.forward T x 0) x :=
    (continuous_apply 0).continuousAt.comp (R.cd T hx).continuousAt
  obtain ⟨x, hx, hnear⟩ := approach R.leg z hz hd cf hf

  let q := Scri.shift R.q T
  obtain ⟨c, hc⟩ := threshold R.leg cf R.bridge.end_eq
  have hq : Ev (R.forward T =ᶠ[𝓝 z] q) := by
    filter_upwards [hz, hf.ev (eventually_ge_atTop c)] with i h he
    filter_upwards [hc _ h he] with u hu
    simp [forward, q, Scri.shift, hu]
  have he' : Ev (q z = y) := by
    filter_upwards [hq, he] with i h e using h.eq_of_nhds.symm.trans e

  have J : LR.J 65 (LR.t (q z))⁻¹ (LR.dev (R.metric T)) (q z) := by
    refine R.chart.decay T _ z hx hnear hz ?_ ?_ ?_
    · filter_upwards [hq, hz] with i h hx
      exact (Coord.pullback_congr h.symm _).trans (R.pull T hx)
    · filter_upwards [he', hT] with i e h
      change ContDiffAt _ _ _ (q z)
      rw [e]
      exact (R.regular T h).contDiffAt.of_le (by decide)
    · filter_upwards [he', ha] with i e h
      change rad (sp (q z)) < LR.t (q z)
      rw [e]
      unfold WP.α at h
      linarith
  unfold LR.J at J ⊢
  refine (J.congr ?_).mono ?_
  · filter_upwards [he'] with i e
    rw [e]
  · refine Budget.base.of_at (Budget.base.const 1) ?_
    filter_upwards [he'] with i e
    rw [e, one_mul]

lemma reference [CurvatureAPI] [SecondAPI] : QuietRef R.l.m R.l.d := by
  filter_upwards [R.match_exterior] with T h
  refine ⟨R.mark, R.metric T, R.bij, R.cd_mark, R.cd_inv,
    fun _ hy => R.vacuum T hy, R.data T,
    fun {y} => R.decay T y,
    fun y hy ha => (h y hy (by linarith)).1, ?_⟩
  intro z hz
  have c : Continuous (fun z => WP.α (tx T z)) := by
    simp only [WP.α, LR.t, tx_zero, sp_tx]
    exact (continuous_const.sub continuous_rad).sub continuous_const
  have a : WP.α (tx T z) < 2 := by linarith
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds a)] with x hx
  simpa using (h (tx T x) le_rfl hx).2 rfl

end Route

/-- The half-space reference construction only needs a finite-order leg. -/
public theorem quietRef [Static.API] [Chart] [Scri.API] [CurvatureAPI] [SecondAPI]
    {l : Leg} (h : l.Good 250) : QuietRef l.m l.d := by
  have hl : l.Good 242 := h.of_le (by decide)
  obtain ⟨q, hq⟩ := Scri.API.exists_local h (tail hl)
  obtain ⟨e, f, r, φ, he⟩ := (Local.build hl hq).bridge hl
  exact Route.reference ⟨l, hl, q, hq, e, f, r, φ, he⟩

public theorem provider [LegAPI] [Static.API] [Chart] [Scri.API] [CurvatureAPI]
    [SecondAPI] : ReferenceAPI where
  exists_quiet_ref h := by
    obtain ⟨l, hl, rfl⟩ := LegAPI.leg h
    exact ⟨l.m, l.r, hl.mass, hl.static_end, quietRef (hl.of_le (by decide))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.Reference.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Reference
