module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.Scene
public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic

/-! # Frozen kernel: equation, cutoff error, tracking and calibration

The radial law is compactly supported in its own coordinates. We differentiate in
backward time through determinant and inverse, without differentiating the frame.
The cancellation is the usual heat equation for a Gaussian, with just the tiny
radial cutoff residual (`Frame.defect_bound`).

`Sky`: work over a time interval, tracking kernel parameters:
`Sky.S` (the covariance of the *untruncated* law is twice that)
and drift. Small positive final regularization
prevents degeneracy and makes total log-det variation affordable;
see `Clear.bill_bound`.

Then specialize to our stroke, with calibration to ideal kernels
at heat and scrub, and a ladder to produce axial resolution by
induction. The ladder just uses subintervals of a relevant heat.
Over each rung, the clock guarantee gives definite creation of
covariance in the chosen direction.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

section

variable (p : TierBudgets)

/-- Volume-independent data for the radial variable. -/
def quad (x : Mat 3 3 × R3) := dot x.2 (x.1.inverse x.2)

def profile (x : Mat 3 3 × R3) := radial p (quad x) / Real.sqrt x.1.det

def cloud (S : Mat 3 3) (d w : R3) := profile p (S, w + d)

/-- The time derivative, when covariance has derivative -Y Yᵀ and
shift has derivative -b. -/
def cloudDt (S : Mat 3 3) (d : R3) (Y : Mat 3 3) (b w : R3) :=
  fderiv ℝ (profile p) (S, w + d) (-(Y * transp Y), -b)

/-- Log-det speed. -/
def speed (S Y : Mat 3 3) := mtrace (S.inverse * (Y * transp Y))

lemma quad_smooth {x : Mat 3 3 × R3} (h : 0 < x.1.det) : ContDiffAt ℝ ∞ quad x := by
  unfold quad
  simp_rw [dot_eq_inner]
  exact contDiffAt_snd.inner ℝ
    (((contDiffAt_inverse h.ne').comp x contDiffAt_fst).clm_apply contDiffAt_snd)

lemma profile_smooth {x : Mat 3 3 × R3} (h : 0 < x.1.det) :
    ContDiffAt ℝ ∞ (profile p) x :=
  ((radial_smooth p).contDiffAt.comp x (quad_smooth h)).div
    ((contDiff_det.contDiffAt.comp x contDiffAt_fst).sqrt h.ne') (Real.sqrt_pos.mpr h).ne'

lemma cloud_deriv {S : ℝ → Mat 3 3} {d : ℝ → R3} {Y b I t}
    (h : 0 < (S t).det)
    (hS : HasDerivWithinAt S (-(Y * transp Y)) I t)
    (hd : HasDerivWithinAt d (-b) I t) (w) :
    HasDerivWithinAt (fun s => cloud p (S s) (d s) w)
      (cloudDt p (S t) (d t) Y b w) I t :=
  ((profile_smooth p (x := (S t, w + d t)) h).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (hS.prodMk (hd.const_add w))

lemma det_deriv {S : ℝ → Mat 3 3} {Y I t} (h : 0 < (S t).det)
    (hS : HasDerivWithinAt S (-(Y * transp Y)) I t) :
    HasDerivWithinAt (fun s => (S s).det) (-speed (S t) Y * (S t).det) I t := by
  let A := (Y * transp Y) * (S t).inverse
  have ha : -A * (S t) = -(Y * transp Y) := by
    rw [neg_mul A (S t), show A = _ from rfl, mul_assoc, mat_inverse_mul h.ne', mul_one]
  have hb : mtrace (-A) = -speed (S t) Y := by
    rw [speed, mtrace_mul]
    exact (mtraceCLM ℝ).map_neg A
  rw [← hb]
  exact hasDerivWithinAt_det_mul (ha.symm ▸ hS)

lemma log_det_deriv {S : ℝ → Mat 3 3} {Y I t} (h : 0 < (S t).det)
    (hS : HasDerivWithinAt S (-(Y * transp Y)) I t) :
    HasDerivWithinAt (fun s => -Real.log (S s).det) (speed (S t) Y) I t := by
  have hh := ((det_deriv h hS).log h.ne').neg
  rw [mul_div_cancel_right₀ _ h.ne', neg_neg] at hh
  exact hh

namespace Frame

variable (P : Frame)

lemma cov_pos : 0 < P.cov.det := by rw [det_cov]; payfund []

lemma quad_eq (w) : quad (P.cov, w + P.d) = ‖P.label w‖ ^ 2 := by
  simp only [quad, P.metric, dot_self, label]

lemma cloud_eq : cloud p P.cov P.d = P.law p := by
  funext w
  unfold cloud profile
  rw [quad_eq, det_cov, Real.sqrt_sq P.vol_pos.le]
  rfl

private lemma quad_deriv {S : ℝ → Mat 3 3} {Y t}
    (he : S t = P.cov) (hS : HasDerivAt S (-(Y * transp Y)) t) (u) :
    HasDerivAt (fun s => quad (S s, u)) (‖transp Y (P.cov.inverse u)‖ ^ 2) t := by
  let z s := (S s).inverse u
  have hd : (S t).det ≠ 0 := he.symm ▸ P.det_cov_ne
  have hz : DifferentiableAt ℝ z t :=
    (((contDiffAt_inverse (k := 1) hd).differentiableAt one_ne_zero).comp t
      hS.differentiableAt).clm_apply (differentiableAt_const _)
  have hc : HasDerivAt (fun s => S s (z s)) 0 t := by
    refine (hasDerivAt_const t u).congr_of_eventuallyEq ?_
    have ht : ContinuousAt (fun s => (S s).det) t :=
      (differentiable_det (S t)).continuousAt.comp hS.continuousAt
    filter_upwards [ht.eventually_ne hd] with s hs
    exact congrArg (· u) (mat_mul_inverse hs)
  have hz' : P.cov (deriv z t) = Y (transp Y (P.cov.inverse u)) := by
    have h := (hS.clm_apply hz.hasDerivAt).unique hc
    rw [neg_apply, neg_add_eq_zero, mul_apply_eq_comp, show z t = (S t).inverse u from rfl, he] at h
    exact h.symm
  have ha : dot u (deriv z t) = ‖transp Y (P.cov.inverse u)‖ ^ 2 := by
    rw [← dot_self, dot_transp, ← hz', dot_comm (P.cov.inverse u),
      P.metric_symm, ← mul_apply_eq_comp, mat_inverse_mul P.det_cov_ne]
    rfl
  rw [← ha]
  unfold quad
  simp_rw [dot_eq_inner]
  have h := (hasDerivAt_const t u).inner ℝ hz.hasDerivAt
  rw [inner_zero_left, add_zero] at h
  exact h

private lemma path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    ∃ f : ℝ → E, f 0 = x ∧ HasDerivAt f v 0 :=
  ⟨fun t => x + t • v, by simp, by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)⟩

private lemma time_eq (Y : Mat 3 3) (u : R3) :
    fderiv ℝ (profile p) (P.cov, u) (-(Y * transp Y), 0) =
      (speed P.cov Y * (radial p (quad (P.cov, u)) / 2) +
        ‖transp Y (P.cov.inverse u)‖ ^ 2 * deriv (radial p) (quad (P.cov, u))) / P.vol := by
  obtain ⟨S, he, hs⟩ := path P.cov (-(Y * transp Y))
  have hd : 0 < (S 0).det := he.symm ▸ P.cov_pos
  have hx := ((profile_smooth p (x := (S 0, u)) hd).differentiableAt (by simp)).hasFDerivAt
  have hd' := (hasDerivWithinAt_univ.mp (det_deriv hd hs.hasDerivWithinAt)).sqrt hd.ne'
  have hh1 := hx.comp_hasDerivAt (f := fun s => (S s, u)) 0 (hs.prodMk (hasDerivAt_const _ u))
  have hh2 := ((radial_deriv p _).comp 0 (P.quad_deriv he hs u)).fun_div hd'
    (Real.sqrt_pos.mpr hd).ne'
  have hh := hh1.unique hh2
  dsimp only [Function.comp_apply] at hh
  rw [he, P.det_cov, Real.sqrt_sq P.vol_pos.le] at hh
  rw [hh]
  field_simp [P.vol_pos.ne']; ring

private lemma radial_first (z v) :
    fderiv ℝ (P.unitLaw p) z v =
      (deriv (radial p) (‖z‖ ^ 2) * (2 * dot z v)) / P.vol := by
  obtain ⟨f, rfl, h⟩ := path z v
  have h1 := (((P.unitLaw_smooth p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have h2 := ((radial_deriv p _).comp _ h.norm_sq).div_const P.vol
  rw [dot_eq_inner]
  exact h1.unique h2

private lemma radial_second (z v) :
    fderiv ℝ (fderiv ℝ (P.unitLaw p)) z v v =
      (‖v‖ ^ 2 * (2 * deriv (radial p) (‖z‖ ^ 2)) +
        dot z v ^ 2 * (4 * deriv (deriv (radial p)) (‖z‖ ^ 2))) / P.vol := by
  obtain ⟨f, rfl, h⟩ := path z v
  have hd : Differentiable ℝ (fderiv ℝ (P.unitLaw p)) :=
    ((P.unitLaw_smooth p).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h1 := ((hd _).hasFDerivAt.comp_hasDerivAt 0 h).clm_apply (hasDerivAt_const _ v)
  simp only [Function.comp_apply, radial_first, dot_eq_inner, inner_zero_right, mul_zero] at h1
  have h2 := (((radial_deriv2 p _).comp _ h.norm_sq).fun_mul
    ((h.inner ℝ (hasDerivAt_const _ v)).const_mul 2)).div_const P.vol
  have hh := h1.unique h2
  simp only [zero_div, add_zero, inner_zero_right, zero_add, Function.comp_apply,
    real_inner_self_eq_norm_sq] at hh
  rw [hh, dot_eq_inner]
  ring

private lemma drift_eq (b w : R3) :
    fderiv ℝ (P.law p) w b = fderiv ℝ (profile p) (P.cov, w + P.d) (0, b) := by
  obtain ⟨f, rfl, h⟩ := path w b
  have h1 := (((P.law_smooth p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have hd := (profile_smooth p (x := (P.cov, f 0 + P.d)) P.cov_pos).differentiableAt (by simp)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (P.cov, f t + P.d)) 0
    ((hasDerivAt_const 0 P.cov).prodMk (h.add_const _))
  apply h1.unique
  rw [← cloud_eq]
  exact h2

variable (Y : Mat 3 3)

lemma speed_eq : speed P.cov Y = ∑ i, ‖P.B (Y (unitVec i))‖ ^ 2 := P.trace Y
lemma speed_nonneg : 0 ≤ speed P.cov Y := by rw [speed_eq]; positivity

private def angle (w : R3) :=
  ∑ i, dot (P.label w) (P.B (Y (unitVec i))) ^ 2

private lemma angle_eq (w) :
    ‖transp Y (P.cov.inverse (w + P.d))‖ ^ 2 = P.angle Y w := by
  rw [EuclideanSpace.real_norm_sq_eq, angle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_unitVec_right, dot_transp, dot_comm, metric, dot_comm]
  rfl

/-- Frozen heat part of the adjoint, in offset variable w. -/
def defect (b w : R3) :=
  cloudDt p P.cov P.d Y b w +
  fderiv ℝ (P.law p) w b +
  ∑ i, fderiv ℝ (fderiv ℝ (P.law p)) w (Y (unitVec i)) (Y (unitVec i))

private lemma defect_eq (b w) :
    let q := ‖P.label w‖ ^ 2
    P.defect p Y b w = (speed P.cov Y * (radial p q / 2 + 2 * deriv (radial p) q)
      + P.angle Y w * (deriv (radial p) q + 4 * deriv (deriv (radial p)) q)) / P.vol := by
  dsimp only
  rw [defect, cloudDt, P.drift_eq, ← map_add, Prod.mk_add_mk,
    neg_add_cancel, add_zero, time_eq, angle_eq, quad_eq]
  simp_rw [P.hess, P.radial_second]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← speed_eq, ← angle]
  ring

private lemma angle_le (w) : |P.angle Y w| ≤ ‖P.label w‖ ^ 2 * speed P.cov Y := by
  rw [angle, abs_of_nonneg (by positivity), speed_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_dot_le (P.label w) (P.B (Y (unitVec i)))) _

lemma defect_bound (b) {z} (hz : z ∈ disk p) :
    |P.defect p Y b (P.point z)| ≤ (p.bond 155800)⁻¹ * speed P.cov Y / P.vol := by
  have ha := P.angle_le Y (P.point z)
  rw [label_point] at ha
  rw [defect_eq, label_point]
  obtain ⟨h, h'⟩ := radial_error p (‖z‖ ^ 2)
  payfund [h, h', ha, mem_closedBall_zero_iff.mp hz, P.speed_nonneg Y]

lemma dt_support (b) :
    Function.support (cloudDt p P.cov P.d Y b) ⊆ P.point '' disk p := by
  intro w hw
  refine ⟨P.label w, ?_, P.point_label w⟩
  rw [disk, mem_closedBall_zero_iff]
  by_contra! h
  apply hw
  have he : profile p =ᶠ[𝓝 (P.cov, w + P.d)] 0 := by
    have hq : radius p ^ 2 < quad (P.cov, w + P.d) := by
      rw [quad_eq]; payfund [h]
    have hc := (quad_smooth (x := (P.cov, w + P.d)) P.cov_pos).continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds hq)] with x hx
    rw [profile, radial, frost_zero p hx.le, zero_div, zero_div]
    rfl
  rw [cloudDt, he.fderiv_eq, fderiv_zero]
  rfl

lemma axis_speed (i) :
    ‖P.B (Y (unitVec i))‖ ≤ Real.sqrt (speed P.cov Y) := by
  apply Real.le_sqrt_of_sq_le
  rw [speed_eq]
  exact Finset.single_le_sum (f := fun j => ‖P.B (Y (unitVec j))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

lemma norm_speed : ‖P.B * Y‖ ≤ 3 * Real.sqrt (speed P.cov Y) :=
  columns (P.axis_speed Y)

end Frame

/-! ## Covariance evolution -/

/-- Timeline of frozen data at one center. -/
structure Sky where
  Y : ℝ → Mat 3 3
  b : ℝ → R3

namespace Sky

variable (g : Sky)

def var (s) := g.Y s * transp (g.Y s)
def cov (s t : ℝ) := ∫ u in s..t, g.var u
def d (s t : ℝ) := ∫ u in s..t, g.b u
def S (s t : ℝ) := g.cov s t + dust p ^ 2 • (1 : Mat 3 3)

def fog (s t : ℝ) := cloud p (g.S p s t) (g.d s t)
def dt (s t : ℝ) := cloudDt p (g.S p s t) (g.d s t) (g.Y s) (g.b s)

def rate (s t : ℝ) := speed (g.S p s t) (g.Y s)
def bill (s t : ℝ) := -Real.log (g.S p s t).det

structure Clear (a z r : ℝ) : Prop where
  time : z - a ≤ 1
  range : r ∈ Icc p.E⁻¹ 1
  cont : ContinuousOn g.Y (Icc a z)
  right : ContinuousOnR g.b (Icc a z)
  height (s) : s ∈ Icc a z → ‖g.Y s‖ ≤ r / p.tierBudget 156500
  wind (s) : s ∈ Icc a z → ‖g.b s‖ ≤ p.T ^ (-0.97 : ℝ) * r

namespace Clear

variable {p g} {a z r : ℝ} (h : g.Clear p a z r)
include h

lemma mono {c t} (hc : a ≤ c) (ht : t ≤ z) : g.Clear p c t r where
  time := (sub_le_sub ht hc).trans h.time
  range := h.range
  cont := h.cont.mono (Icc_subset_Icc hc ht)
  right := h.right.mono (Icc_subset_Icc hc ht)
  height s hs := h.height s (Icc_subset_Icc hc ht hs)
  wind s hs := h.wind s (Icc_subset_Icc hc ht hs)

lemma cont_var : ContinuousOn g.var (Icc a z) :=
  h.cont.mul ((transpCLM ℝ).continuous.comp_continuousOn h.cont)

lemma integrable (le : a ≤ z) : IntervalIntegrable g.var volume a z :=
  h.cont_var.intervalIntegrable_of_Icc le

lemma cov_split {s} (hs : s ∈ Icc a z) :
    g.cov a z = g.cov a s + g.cov s z :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((h.mono le_rfl hs.2).integrable hs.1) ((h.mono hs.1 le_rfl).integrable hs.2)).symm

lemma S_symm (le : a ≤ z) : transp (g.S p a z) = g.S p a z := by
  rw [S, transp_add, transp_smul, transp_one]
  have he := (transpCLM ℝ).intervalIntegral_comp_comm (h.integrable le)
  have ht : ∀ s, (transpCLM ℝ) (g.var s) = g.var s := by
    intro s; simp only [transpCLM_apply, var, transp_mul, transp_transp]
  simp_rw [ht] at he
  exact congrArg (· + _) he.symm

lemma cov_nonneg (le : a ≤ z) (x) : 0 ≤ dot x (g.cov a z x) := by
  let L := (dotCLM ℝ x).comp (ContinuousLinearMap.apply ℝ R3 x)
  change 0 ≤ L (g.cov a z)
  rw [cov, ← L.intervalIntegral_comp_comm (h.integrable le)]
  refine intervalIntegral.integral_nonneg le fun s _ => ?_
  change 0 ≤ dot x (g.Y s (transp (g.Y s) x))
  rw [← dot_transp, dot_self]
  positivity

omit h in
lemma S_quad (x) :
    dot x (g.S p a z x) = dot x (g.cov a z x) + dust p ^ 2 * ‖x‖ ^ 2 := by
  rw [S, add_apply, dot_add_right, smul_apply, one_apply_eq_self,
    dot_smul_right, dot_self]

lemma S_lower (le : a ≤ z) (x) : dust p ^ 2 * ‖x‖ ^ 2 ≤ dot x (g.S p a z x) := by
  rw [S_quad]
  exact le_add_of_nonneg_left (h.cov_nonneg le x)

lemma short_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (le : a ≤ z) {c} (hb : ∀ s ∈ Icc a z, ‖f s‖ ≤ c) :
    ‖∫ s in a..z, f s‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb a ⟨le_rfl, le⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) ?_).trans ?_
  · rw [uIoc_of_le le]; exact fun s hs => hb s (Ioc_subset_Icc_self hs)
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact mul_le_of_le_one_right hc h.time

lemma d_bound (le : a ≤ z) : ‖g.d a z‖ ≤ p.T ^ (-0.97 : ℝ) * r :=
  h.short_integral le h.wind

lemma S_norm (le : a ≤ z) :
    ‖g.S p a z‖ ≤ (r / p.tierBudget 156400) ^ 2 := by
  have hc : ‖g.cov a z‖ ≤ (r / p.tierBudget 156500) ^ 2 := by
    refine h.short_integral le (fun s hs => ?_)
    rw [var]
    exact (norm_mul_le ..).trans (by rw [norm_transp]; payfund [h.height s hs])
  rw [S]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_one]
  payfund [hc, h.range.1]

end Clear

/-- The instantaneous frame, including all bounds used in single-shot estimates. -/
structure Window (s t r : ℝ) (P : Frame) : Prop where
  white : P.White
  cov : P.cov = g.S p s t
  shift : P.d = g.d s t
  tiny : ‖P.d‖ ≤ p.T ^ (-0.95 : ℝ)
  fits : P.Fits p r
  forward : ‖P.A‖ ≤ 1
  backward : ‖P.B‖ ≤ (dust p)⁻¹

namespace Clear

variable {p g} {a z r : ℝ} (h : g.Clear p a z r)
include h

lemma window (le : a ≤ z) : ∃ P, g.Window p a z r P := by
  have hp (x) (hx : x ≠ 0) : 0 < dot x (g.S p a z x) := by
    payfund [h.S_lower le x, norm_pos_iff.mpr hx]
  obtain ⟨P, hc, hd, hw⟩ := Frame.exists_white (h.S_symm le) hp (g.d a z)
  have ha : ‖P.A‖ ≤ r / p.tierBudget 156400 := by
    refine P.upper_bound (by payfund [h.range.1]) fun x => ?_
    rw [hc]
    exact (le_abs_self _).trans ((norm_dot_le x (g.S p a z x)).trans (by payfund [h.S_norm le]))

  refine ⟨P, hw, hc, hd, ?_, ?_, ?_, ?_⟩
  · rw [hd]; payfund [h.d_bound le, h.range.2]
  · intro v hv
    rw [Frame.point, hd, mem_ball_zero_iff]
    payfund [ha, mem_closedBall_zero_iff.mp hv, h.d_bound le, h.range.1]
  · payfund [ha, h.range.2]
  · apply P.lower_bound (by payfund [])
    exact hc.symm ▸ h.S_lower le

lemma pos (le : a ≤ z) : 0 < (g.S p a z).det := by
  obtain ⟨P, hP⟩ := h.window le
  exact hP.cov ▸ P.cov_pos

lemma bill_bound (le : a ≤ z) : g.bill p a z ∈ Icc 0 (p.tierBudget 155501) := by
  obtain ⟨P, hP⟩ := h.window le
  rw [bill, ← hP.cov, P.det_cov]
  constructor
  · rw [neg_nonneg, Real.log_nonpos_iff (by payfund [])]
    payfund [hP.forward, P.vol_upper]
  · rw [← Real.log_inv, Real.log_le_iff_le_exp (by payfund []), ← p.bond_eq]
    payfund [hP.backward, P.vol_lower]

omit h in
private lemma deriv_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOnR f (Icc a z)) (hi : IntervalIntegrable f volume a z) :
    HasDerivR (fun s => ∫ t in s..z, f t) (-f) (Icc a z) := by
  refine ((HasDerivR.const (∫ t in a..z, f t) _).sub (hf.hasDerivR_integral hi)).congr
    (fun s hs => ?_) (fun _ _ => (zero_sub _).symm)
  exact (sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)))
    (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) right_mem_uIcc))).symm).symm

lemma d_deriv (le : a ≤ z) : HasDerivR (fun s => g.d s z) (-g.b) (Icc a z) :=
  deriv_integral h.right (h.right.intervalIntegrable le h.wind)

lemma S_deriv (le : a ≤ z) : HasDerivR (fun s => g.S p s z) (-g.var) (Icc a z) :=
  ((deriv_integral (continuousOnR_of_continuousOn h.cont_var) (h.integrable le)).add
    (HasDerivR.const (dust p ^ 2 • (1 : Mat 3 3)) _)).congr (fun _ _ => rfl)
      (fun _ _ => (add_zero _).symm)

lemma bill_deriv (le : a ≤ z) :
    HasDerivR (fun s => g.bill p s z) (fun s => g.rate p s z) (Icc a z) where
  cont := (((contDiff_det (k := 1)).continuous.comp_continuousOn (h.S_deriv le).cont).log
    (fun _ hs => ((h.mono hs.1 le_rfl).pos hs.2).ne')).neg
  deriv _ hs := log_det_deriv ((h.mono hs.1 le_rfl).pos hs.2) ((h.S_deriv le).deriv _ hs)

private def state (g : Sky) (p : TierBudgets) (z : ℝ) (x : ℝ × R3) :=
  (g.S p x.1 z, x.2 + g.d x.1 z)

private lemma state_cont (le : a ≤ z) : ContinuousOn (state g p z) (Icc a z ×ˢ univ) :=
  ((h.S_deriv le).cont.comp continuousOn_fst (fun _ hx => hx.1)).prodMk
    (continuousOn_snd.add ((h.d_deriv le).cont.comp continuousOn_fst (fun _ hx => hx.1)))

private lemma state_smooth (x : ℝ × R3) (hx : x.1 ∈ Icc a z) :
    ContDiffAt ℝ ∞ (profile p) (state g p z x) :=
  profile_smooth p ((h.mono hx.1 le_rfl).pos hx.2)

lemma fog_cont (le : a ≤ z) : ContinuousOn (fun x : ℝ × R3 => g.fog p x.1 z x.2)
    (Icc a z ×ˢ univ) :=
  fun x hx => (h.state_smooth x hx.1).continuousAt.comp_continuousWithinAt (h.state_cont le x hx)

lemma fog_deriv (le : a ≤ z) (w) :
    HasDerivR (fun s => g.fog p s z w) (fun s => g.dt p s z w) (Icc a z) where
  cont := (h.fog_cont le).comp (f := fun s => (s, w)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ hs => ⟨hs, mem_univ _⟩)
  deriv s hs := cloud_deriv p (S := fun s => g.S p s z)
    (d := fun s => g.d s z) (Y := g.Y s) (b := g.b s) ((h.mono hs.1 le_rfl).pos hs.2)
    ((h.S_deriv le).deriv s hs) ((h.d_deriv le).deriv s hs) w

lemma dt_cont (le : a ≤ z) :
    ContinuousOn (fun x : TimeR × R3 => g.dt p x.1.time z x.2)
      ((TimeR.time ⁻¹' Icc a z) ×ˢ univ) := by
  have hd : ContinuousOn (fun x => fderiv ℝ (profile p) (state g p z x)) (Icc a z ×ˢ univ) :=
    fun x hx => ((h.state_smooth x hx.1).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (h.state_cont le x hx)
  exact (hd.comp (f := fun x : TimeR × R3 => (x.1.time, x.2))
      (((TimeR.continuous_time.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun _ hx => hx)).clm_apply
    (((continuousOnR_of_continuousOn h.cont_var).comp_time.neg.prodMk h.right.comp_time.neg).comp
      continuousOn_fst (fun _ hx => hx.1))

end Clear

namespace Window

variable {p g} {s t r} {P} (h : g.Window p s t r P)
include h

lemma fog : g.fog p s t = P.law p := by rw [Sky.fog, ← h.cov, ← h.shift, P.cloud_eq]

lemma rate : g.rate p s t = speed P.cov (g.Y s) := by rw [Sky.rate, h.cov]

lemma dt : g.dt p s t = cloudDt p P.cov P.d (g.Y s) (g.b s) := by
  rw [Sky.dt, h.cov, h.shift]

lemma terminal (he : s = t) {z} (hz : z ∈ disk p) :
    ‖P.point z‖ ≤ (p.bond 155400)⁻¹ := by
  have ha : ‖P.A‖ ≤ dust p := by
    apply P.upper_bound (by payfund [])
    intro x
    rw [h.cov, Clear.S_quad, Sky.cov, he, intervalIntegral.integral_same]
    simp
  rw [Frame.point, h.shift, d, he, intervalIntegral.integral_same, sub_zero]
  payfund [ha, mem_closedBall_zero_iff.mp hz]

end Window

end Sky
end

/-! ## Frozen convolution on a stroke

Use the scene data, including prior bounds from the physical
run. Set up covariance windows and calibrate the full
scrub or final heat. Also record clock information: during certain
intervals there's definite creation of directional covariance —
used later in creating spectral gauges.
-/

open LocalizedVorticity LocalizedVorticity.Lens Screen
variable {p : TierBudgets}

namespace Scene
variable (l : Scene p)

def sky (X : R3) : Sky where
  Y t := l.Y t X
  b t := l.wind t X

def fog : Tape.Fog := fun X => (l.sky X).fog p

variable {t τ : ℝ} {X : R3}

lemma cont_Y : ContinuousOn (Function.uncurry l.Y) (univ ×ˢ l.S.dom) :=
  (l.regular.joint_Y _ _).continuousOn

lemma cont_Y_at (hX : X ∈ l.S.dom) : ContinuousOn (l.sky X).Y l.I :=
  l.cont_Y.comp (f := fun t => (t, X)) (continuousOn_id.prodMk continuousOn_const)
    (fun t _ => ⟨mem_univ t, hX⟩)

lemma cont_amb_at (hX : X ∈ l.S.dom) : ContinuousOnR (fun t => l.amb t X) l.I := by
  have hf : ContinuousOn (fun t => l.Φ t X) l.I :=
    (l.regular.joint_place _).continuousOn.comp (f := fun t => (t, X))
      (continuousOn_id.prodMk continuousOn_const) (fun t _ => ⟨mem_univ t, hX⟩)
  have hv := (l.driven.reg.cxPer l.L_pos).continuousOn
  apply TimeR.continuousOn_time_iff.mp
  exact (hv.comp (f := fun t => (t, l.Φ (TimeR.time t) X))
    (continuousOn_id.prodMk (continuousOnR_of_continuousOn hf).comp_time)
    (fun _ ht => ⟨ht, mem_univ _⟩)).const_smul p.V

lemma norm_amb (ht : t ∈ l.I) (hX : X ∈ l.S.dom) :
    ‖l.amb t X‖ ≤ p.T ^ (-0.98 : ℝ) := by
  unfold amb Φ
  payfund [(l.driven.jet ht 0 hX).norm_le]

lemma height (ht : t ∈ l.I) (hX : X ∈ l.S.dom) :
    ‖l.Y t X‖ ≤ l.cut / p.tierBudget 156500 := by
  obtain ⟨q, σ, j⟩ := l.snap_any ht
  exact (j.view.norm_Y l.h_pos hX).trans (by payfund [j.mist])

lemma clear (hX : X ∈ l.S.dom) : (l.sky X).Clear p l.a l.b l.cut where
  time := l.valid.time.2
  range := ⟨by payfund [], by payfund []⟩
  cont := l.cont_Y_at hX
  right _ ht := (continuousOnR_of_continuousOn (l.cont_Y_at hX) _ ht).clm_apply
    (l.cont_amb_at hX _ ht)
  height _ ht := l.height ht hX
  wind t ht := by
    change ‖l.Y t X (l.amb t X)‖ ≤ _
    payfund [l.height ht hX, l.norm_amb ht hX]

lemma window (hX : X ∈ l.S.dom) (ha : l.a ≤ τ) (ht : t ≤ l.b) (hst : τ ≤ t) :
    ∃ P, (l.sky X).Window p τ t l.cut P :=
  ((l.clear hX).mono ha ht).window hst

lemma sky_cov (X) (u v) : (l.sky X).cov u v = l.S.cov p l.F u v X := rfl

lemma cov_split (hX : X ∈ l.S.dom) {u v} (ha : l.a ≤ u) (hb : v ≤ l.b)
    (ht : t ∈ Icc u v) :
    (l.sky X).cov u v = (l.sky X).cov u t + (l.sky X).cov t v :=
  ((l.clear hX).mono ha hb).cov_split ht

/-! ### Full-interval calibration -/

private def principal (j : Fin 3) (K : ℝ) :=
  (K⁻¹ ^ 2) • outer (unitVec j : R3) (unitVec j)

private lemma heat_cov {u v K : ℝ} {O j}
    (hc : l.S.Heat p l.s.h O K l.F u v) (hK : 1 ≤ K) (hj : aim O 0 = unitVec j)
    (hX : X ∈ l.S.dom) :
    ‖(l.sky X).cov u v - principal j K‖ ≤ p.V ^ (-0.02 : ℝ) := by
  have hh := hc.cal X hX
  rw [hj, ← sky_cov] at hh
  have hk : K ≠ 0 := by payfund [hK]
  unfold principal
  conv_lhs =>
    rw [← one_smul ℝ ((l.sky X).cov u v),
      ← show K⁻¹ ^ 2 * K ^ 2 = 1 by rw [← mul_pow, inv_mul_cancel₀ hk, one_pow],
      ← smul_smul, ← smul_sub, norm_smul]
  payfund [hh, hK]

private lemma perturb (x u v) :
    ‖(l.sky x).S p u v - (l.sky x).cov u v‖ ≤ p.V ^ (-0.02 : ℝ) := by
  rw [Sky.S, add_sub_cancel_left, norm_smul, norm_one]
  payfund []

abbrev first := oneThird l.a l.b
abbrev second := twoThirds l.a l.b

lemma times : l.a ≤ l.first ∧ l.first ≤ l.second ∧ l.second ≤ l.b := by
  unfold first second oneThird twoThirds
  constructor
  · linarith [l.le]
  constructor <;> linarith [l.le]

lemma scrub (ho : l.o = .scrub) :
    l.S.Heat p l.s.h axisZ p.scrubB l.F l.a l.first ∧
    l.S.Heat p l.s.h axisX p.scrubK l.F l.first l.second ∧
    l.S.Heat p l.s.h axisY p.scrubB l.F l.second l.b := by
  have h := l.valid.pose
  rw [ho] at h
  exact h

lemma y_heat (ho : l.o.isY) : l.S.Heat p l.s.h axisY p.scrubB l.F l.a l.b := by
  have h := l.valid.pose
  cases he : l.o <;> rw [he] at h ho <;> first | exact h | contradiction

lemma cut_y (ho : l.o.isY) : l.cut = p.mist := by
  unfold cut; cases he : l.o <;> rw [he] at ho <;> first | rfl | contradiction

private lemma four (v a b c x y z : Mat 3 3)
    (hv : ‖v - (a + (b + c))‖ ≤ p.V ^ (-0.02 : ℝ))
    (ha : ‖a - x‖ ≤ p.V ^ (-0.02 : ℝ)) (hb : ‖b - y‖ ≤ p.V ^ (-0.02 : ℝ))
    (hc : ‖c - z‖ ≤ p.V ^ (-0.02 : ℝ)) :
    ‖v - (x + y + z)‖ ≤ p.V ^ (-0.01 : ℝ) := by
  rw [show v - (x + y + z) = (v - (a + (b + c))) + ((a - x) + ((b - y) + (c - z))) by abel]
  payfund [hv, ha, hb, hc]

open Brush

private lemma scrub_cov (ho : l.o = .scrub) (hX : X ∈ l.S.dom) :
    ‖(l.sky X).S p l.a l.b - p.scrubD ^ 2‖ ≤
    p.V ^ (-0.01 : ℝ) := by
  obtain ⟨hz, hx, hy⟩ := l.scrub ho
  obtain ⟨h1, h2, h3⟩ := l.times
  have h := l.perturb X l.a l.b
  rw [l.cov_split hX le_rfl le_rfl ⟨h1, h2.trans h3⟩,
    l.cov_split hX h1 le_rfl ⟨h2, h3⟩] at h
  rw [show p.scrubD ^ 2 = principal 2 p.scrubB +
      principal 0 p.scrubK + principal 1 p.scrubB from by
    ext z i
    fin_cases i <;> simp [sq, TierBudgets.scrubD,
      TierBudgets.scrubRate, principal, outer_apply, mul_assoc]]
  exact four _ _ _ _ _ _ _ h (l.heat_cov hz (by payfund []) (aim_z 0) hX)
    (l.heat_cov hx (by payfund []) rfl hX)
    (l.heat_cov hy (by payfund []) aim_y_zero hX)

lemma scrub_cal (ho : l.o = .scrub) (hX : X ∈ l.S.dom) :
    Wash (l.fog X l.a l.b - p.washK) p.mist (p.T ^ (-0.9 : ℝ)) ∧
    Fine p (l.fog X l.a l.b) := by
  obtain ⟨P, hP⟩ := (l.clear hX).window l.le
  have hp := hP.white.pristine p hP.tiny (by rw [hP.cov]; exact l.scrub_cov ho hX)
  rw [fog, hP.fog]
  exact ⟨hp.scrub, hp.fine⟩

lemma y_cal (ho : l.o.isY) (hX : X ∈ l.S.dom)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {x L} (hL : 0 ≤ L)
    (hf : ∀ y ∈ ball x p.mist, ∀ z ∈ ball x p.mist, ‖f y - f z‖ ≤ L * ‖y - z‖) :
    ‖act (l.fog X l.a l.b) f x - p.heatY f x‖ ≤ p.T ^ (-0.9 : ℝ) * L := by
  obtain ⟨P, hP⟩ := (l.clear hX).window l.le
  rw [fog, hP.fog]
  refine hP.white.heat p (l.cut_y ho ▸ hP.fits) hP.tiny ?_ hL hf
  rw [hP.cov]
  rw [show p.mistY ^ 2 = principal 1 p.scrubB from by
    ext z i
    fin_cases i <;> simp [sq, TierBudgets.mistY, principal, outer_apply, mul_assoc]]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((l.sky X).cov l.a l.b) _).trans
    ((add_le_add (l.perturb ..) (l.heat_cov (l.y_heat ho) (by payfund [])
      aim_y_zero hX)).trans (by payfund []))

/-! ### Creation clock -/

/-- Predicate `after n t`: reached rung n by time t.
Used in the induction on clipped spectral price. -/
structure Ladder (m : Mark) (K : ℝ) where
  after : ℕ → ℝ → Prop
  mem {n t} : after n t → t ∈ l.I
  permit {n t} : after n t → permits l.o (m ≠ .x) l.a l.b t
  step {n t} : after (n + 1) t →
    ∃ τ ∈ Icc l.a t, (∀ s ∈ Icc τ t, after n s) ∧
      ∀ (X), X ∈ l.S.dom → ∀ P,
        (l.sky X).Window p τ t l.cut P →
          ‖P.B.comp m.embed‖ ≤ p.tierBudget 156100 * K
  top (n : ℕ) : n ≤ p.tierBudget 155100 → after n l.b

private lemma ladder {m i K} (hK : 0 < K) {O u v}
    (hc : l.S.Heat p l.s.h O K l.F u v)
    (hi : aim O 0 = unitVec i)
    (hm : ∃ j, ∀ x, m.embed x = x j • unitVec i)
    (ha : l.a ≤ u) (hu : u ≤ v) (hb : v ≤ l.b)
    (hp : ∀ t, u ≤ t → permits l.o (m ≠ .x) l.a l.b t) :
    Nonempty (l.Ladder m K) := by
  obtain ⟨f, hfu, hfv, hcont, _, hclock⟩ := hc.clock
  obtain ⟨j, hj⟩ := hm
  let step := (p.tierBudget 155100)⁻¹
  have hd : 0 < step := by unfold step; payfund []
  let after (n : ℕ) (t) := t ∈ l.I ∧ ∃ w ∈ Icc u v, w ≤ t ∧ n * step ≤ f w
  refine ⟨⟨after, fun h => h.1, ?_, ?_, ?_⟩⟩
  · rintro _ t ⟨_, w, hw, ht, _⟩
    exact hp t (hw.1.trans ht)
  · rintro n t ⟨ht, w, hw, hwt, hprog⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hprog
    obtain ⟨τ, hτ, hτ'⟩ := intermediate_value_Icc hw.1
      (hcont.mono (Icc_subset_Icc le_rfl hw.2)) (show n * step ∈ Icc (f u) (f w) from
        ⟨by rw [hfu]; positivity, (le_add_of_nonneg_right hd.le).trans hprog⟩)
    have hτa := ha.trans hτ.1
    refine ⟨τ, ⟨hτa, hτ.2.trans hwt⟩,
      fun s hs => ⟨⟨hτa.trans hs.1, hs.2.trans ht.2⟩, τ,
        ⟨hτ.1, hτ.2.trans hw.2⟩, hs.1, hτ'.ge⟩, ?_⟩
    intro X hX P hP
    have hb' : ‖P.B (unitVec i)‖ ≤ p.tierBudget 156100 * K := by
      rw [← inv_inv (p.tierBudget 156100 * K)]
      refine P.axis_bound (by payfund [hK]) _ (fun x => ?_)
      rw [hP.cov, Sky.Clear.S_quad, l.cov_split hX hτa ht.2 ⟨hτ.2, hwt⟩, add_apply, dot_add_right]
      have hpos := ((l.clear hX).mono (ha.trans hw.1) ht.2).cov_nonneg hwt x
      have hc := hclock X hX τ w hτ.1 hτ.2 hw.2 x
      rw [hi] at hc
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_trans ?_ hc) hpos) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hf : (p.tierBudget 155100)⁻¹ ≤ f w - f τ :=
        (le_sub_iff_add_le').mpr (by rw [hτ']; exact hprog)
      payfund [hf, hK]
    refine ContinuousLinearMap.opNorm_le_bound _ (by payfund [hK]) (fun x => ?_)
    rw [ContinuousLinearMap.comp_apply, hj, map_smul, norm_smul]
    payfund [PiLp.norm_apply_le x j, hb', hK]
  · intro n hn
    exact ⟨⟨l.le, le_rfl⟩, v, ⟨hu, le_rfl⟩, hb, by rw [hfv]; unfold step; payfund [hn]⟩

lemma ladder_x (ho : l.o = .scrub) : Nonempty (l.Ladder .x p.scrubK) :=
  l.ladder (p.pos _) (l.scrub ho).2.1 (aim_x 0) ⟨0, fun _ => rfl⟩
    l.times.1 l.times.2.1 l.times.2.2 (fun _ _ h => (h rfl).elim)

lemma ladder_y (ho : l.o = .scrub ∨ l.o.isY = true) :
    Nonempty (l.Ladder .y p.scrubB) := by
  have hK : 0 < p.scrubB := by payfund []
  rcases ho with ho | ho
  · refine l.ladder hK (l.scrub ho).2.2 aim_y_zero ⟨1, fun _ => rfl⟩
      (l.times.1.trans l.times.2.1) l.times.2.2 le_rfl ?_
    rw [ho]
    exact fun t ht _ => ⟨rfl, fun _ => ht⟩
  · refine l.ladder hK (l.y_heat ho) aim_y_zero ⟨1, fun _ => rfl⟩ le_rfl l.le le_rfl ?_
    intro t ht _
    cases he : l.o <;> rw [he] at ho <;> first | contradiction | exact ⟨rfl, by simp⟩

end Scene

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
