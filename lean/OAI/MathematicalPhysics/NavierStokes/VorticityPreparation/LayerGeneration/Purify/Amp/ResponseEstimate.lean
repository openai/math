module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Amp.Fields
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Amp

variable {p : TierBudgets}

open scoped Note

section Comparison

open Filter
open scoped Topology

/-! ## Contact along a line -/

lemma slope_up {f : ℝ → ℝ} {u δ : ℝ} (hd : HasDerivAt f u 0)
    (h : ∀ᶠ t in 𝓝 0, f t - f 0 ≤ |t| * δ) : |u| ≤ δ := by
  rw [abs_le]
  constructor
  · apply ge_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    rw [zero_add, smul_eq_mul, ← div_eq_inv_mul, le_div_iff_of_neg ht0]
    simpa [abs_of_neg ht0, mul_comm] using ht
  · apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simpa [smul_eq_mul, inv_mul_le_iff₀ ht0, abs_of_pos ht0] using ht

/-- At a point of upper support for the norm, read out real growth in an
approximate scalar equation. -/
lemma contact {f : ℝ → ℂ} {u : ℂ} {δ : ℝ} (hd : HasDerivAt f u 0)
    (h : ∀ᶠ t in 𝓝 0, ‖f t‖ - ‖f 0‖ ≤ |t| * δ)
    (m : ℂ) :
    |m.re| * ‖f 0‖ ≤ δ + ‖u - m * f 0‖ := by
  obtain ⟨c, hc, he⟩ := Complex.exists_norm_eq_mul_self (f 0)
  have ht : |(c * u).re| ≤ δ := by
    apply slope_up (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.const_mul c))
    filter_upwards [h] with t ht
    change (c * f t).re - (c * f 0).re ≤ _
    rw [← he, Complex.ofReal_re]
    apply le_trans _ ht
    gcongr
    exact (Complex.re_le_norm _).trans (by rw [norm_mul, hc, one_mul])
  calc
    _ = |(c * (m * f 0)).re| := by rw [mul_left_comm, ← he]; simp
    _ = |(c * u).re - (c * (u - m * f 0)).re| := by rw [mul_sub, Complex.sub_re, sub_sub_cancel]
    _ ≤ |(c * u).re| + |(c * (u - m * f 0)).re| := abs_sub ..
    _ ≤ _ := add_le_add ht ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, hc, one_mul]))

variable {s : Setting p} {o : Bool}

@[local trop_rule]
lemma speed_norm [OK s] (g : Snap s o) (b) : ‖g.speed b‖ ≤ geo p ^ 7 * g.α := by
  unfold Snap.speed
  payfund []

namespace Snap

variable (g : Snap s o) {y z : R3}

lemma growth [OK s] (b) (k : ℝ) :
    |(g.speed b * (Complex.I * k)).re| =
      Real.sqrt 2 * g.α * (g.area / g.A) * |k| := by
  have ha : 0 < g.α := by payfund []
  simp [speed, abs_mul, slope_im, abs_of_pos ha]

/-! ## Penalizing distance

The penalty keeps us in a moderate neighborhood (for the freezing argument),
and has cost far smaller than the width α along the first axis.
-/

def penalty : Seminorm ℝ R3 :=
  let a : NNReal := ⟨p.V ^ (-0.29 : ℝ), by payfund []⟩
  let b : NNReal := ⟨p.V ^ (0.2 : ℝ), by payfund []⟩
  a • normSeminorm ℝ R3 + b • (normSeminorm ℝ R3).comp g.lower.toLinearMap

@[local trop_rule]
lemma penalty_fee (z) :
    g.penalty z = p.V ^ (-0.29 : ℝ) * ‖z‖ + p.V ^ (0.2 : ℝ) * ‖g.lower z‖ := rfl

lemma continuous_penalty : Continuous g.penalty := by
  rw [funext g.penalty_fee]
  exact (continuous_const.mul continuous_norm).add
    (continuous_const.mul g.lower.continuous.norm)

def localBall := closedBall g.x (p.V ^ (0.32 : ℝ))

/-- Inner region; a further unit step is harmless for both
overall distance and lowered distance. -/
def Core (y : R3) :=
  g.penalty (y - g.x) ≤ p.V ^ (0.015 : ℝ)

variable {g}

lemma local_step (hy : y ∈ g.localBall) (hz : z ∈ closedBall y 1) : z ∈ g.patch := by
  apply mem_ball.mpr
  payfund [mem_closedBall.mp hy, mem_closedBall.mp hz, dist_triangle z y g.x]

lemma Core.step (hy : g.Core y) (hz : z ∈ closedBall y 1) : z ∈ g.localBall := by
  apply mem_closedBall.mpr
  unfold Core at hy
  payfund [hy, dist_eq_norm y g.x, mem_closedBall.mp hz, dist_triangle z y g.x]

lemma Core.ball (hy : g.Core y) : y ∈ g.localBall :=
  hy.step (mem_closedBall_self zero_le_one)

variable [OK s]

lemma cheap (g : Snap s o) {u} (hu : ‖u‖ ≤ 4) :
    g.penalty u ≤ p.V ^ (-0.04 : ℝ) := by
  payfund [hu, g.lower_bd, g.lower.le_opNorm u]

lemma Core.lower (hy : g.Core y) (hz : z ∈ closedBall y 1) :
    ‖g.lower (z - g.x)‖ ≤ p.V ^ (-0.1 : ℝ) := by
  rw [← sub_add_sub_cancel z y g.x, map_add]
  unfold Core at hy
  payfund [hy, mem_closedBall.mp hz, dist_eq_norm z y, g.lower_bd, g.lower.le_opNorm (z - y)]

lemma core_of (hz : dist z g.x ≤ 4) (hy : g.penalty (y - z) ≤ p.V ^ (0.01 : ℝ)) :
    g.Core y := by
  rw [dist_eq_norm] at hz
  rw [Core, ← sub_add_sub_cancel y z g.x]
  apply (map_add_le_add ..).trans
  payfund [hy, g.cheap hz]

lemma cheap_axis (g : Snap s o) :
    g.penalty (axis o 0) ≤ p.V ^ (-0.285 : ℝ) := by
  payfund [g.lower_axis]

variable {F : R3 → ℂ}

/-- The error has one-sided slope control around this high point;
we only need this locally (radius one). -/
def Contact (g : Snap s o) (F : R3 → ℂ) (y) :=
  ∀ u, ‖u‖ ≤ 1 → ‖F (y + u)‖ - ‖F y‖ ≤ g.penalty u

lemma high_point (hz : dist z g.x ≤ 4)
    (hc : Continuous F) (hf : ∀ y ∈ g.localBall, ‖F y‖ ≤ p.V ^ (0.01 : ℝ)) :
    ∃ y, g.Core y ∧ ‖F z‖ ≤ ‖F y‖ ∧ g.Contact F y := by
  have hz' : z ∈ g.localBall := hz.trans (by payfund [])
  have hd : Continuous (fun y => ‖F y‖ - g.penalty (y - z)) :=
    hc.norm.sub (g.continuous_penalty.comp (continuous_id.sub continuous_const))
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨z, hz'⟩ hd.continuousOn
  have hs : ‖F z‖ ≤ ‖F y‖ - g.penalty (y - z) := by
    simpa using hm hz'
  have he : g.Core y :=
    core_of hz ((sub_nonneg.mp ((norm_nonneg _).trans hs)).trans (hf y hy))
  refine ⟨y, he, hs.trans (sub_le_self _ (apply_nonneg g.penalty _)), ?_⟩
  intro u hu
  have hu' : y + u ∈ g.localBall := he.step (by simpa)
  have h' : ‖F (y + u)‖ - g.penalty (y + u - z) ≤ ‖F y‖ - g.penalty (y - z) := hm hu'
  rw [add_sub_right_comm] at h'
  linear_combination h' + map_add_le_add g.penalty (y - z) u

omit [OK s] in
lemma Contact.read {d} (hm : g.Contact F y)
    (hd : HasLineDerivAt ℝ F d y (axis o 0))
    (m : ℂ) :
    |m.re| * ‖F y‖ ≤ g.penalty (axis o 0) + ‖d - m * F y‖ := by
  simpa only [zero_smul, add_zero] using contact hd (δ := g.penalty (axis o 0)) (by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [zero_smul, add_zero, ← Real.norm_eq_abs, ← map_smul_eq_mul]
    exact hm _ (by simpa only [norm_smul, norm_axis, mul_one] using ht)) m

end Snap

/-! ## Response of one projected mode -/

/-- Leading source on which to test the response. -/
def leading (k : ℝ) (o : Bool) (U H : R3 → ℂ) (y : R3) :=
  Complex.I * (Real.sqrt 2 * k : ℝ) * U y + fderiv ℝ H y (axis o 0)

/-- One of the scalar equations. `mode` is before projection. The source
after projection looks like a multiple of a plane wave `U` plus an axial derivative
of `H`. There is no need to bound derivatives of this primitive here. -/
structure Probe (g : Snap s o) (w : Note p) (b : Bool) where
  deep : g.Deep
  mode : R3 → ℂ
  smooth_mode : ContDiff ℝ 1 mode
  mode_bound (y) : y ∈ g.patch → ‖mode y‖ ≤ p.D ^ (-2 : ℝ)
  U : R3 → ℂ
  cont_U : Continuous U
  null (y) : HasLineDerivAt ℝ U 0 y (axis o 0)
  wave (y) (t : ℝ) : U (y + t • unitVec 0) = LP.wave w.k t * U y
  U_bound (y) : ‖U y‖ ≤ p.hard
  H : R3 → ℂ
  diff_H : Differentiable ℝ H
  H_bound (y) : ‖H y‖ ≤ p.V ^ (0.252 : ℝ)
  response (y) : g.Core y →
    ‖g.L b (p.px w.k mode) y - g.α * g.σ b * leading w.k o U H y‖ ≤
      g.α * g.area * p.hard ^ 85 * w.maxTol

namespace Probe

variable {g : Snap s o} {w : Note p} {b : Bool}
variable (P : Probe g w b) {y : R3}

def proj := p.px w.k P.mode

def correction (y) := g.α * g.σ b * P.H y

/-- Mismatch, with correction paying the axial-derivative part of the source.
`residual` gives its scalar equation; the correction is itself tiny. -/
def error (y) := P.proj y - g.gain b * P.U y - P.correction y

lemma error_add (y) : P.error y + P.correction y = P.proj y - g.gain b * P.U y :=
  sub_add_cancel _ _

variable [LPGood p]

lemma diff_proj : Differentiable ℝ P.proj :=
  (p.contDiff_band 0 w.k (by simp) P.smooth_mode).differentiable one_ne_zero

lemma continuous : Continuous P.error :=
  (P.diff_proj.continuous.sub (continuous_const.mul P.cont_U)).sub
    (continuous_const.mul P.diff_H.continuous)

def slope (y) :=
  fderiv ℝ P.proj y (axis o 0) - g.α * g.σ b * fderiv ℝ P.H y (axis o 0)

lemma along (y) : HasLineDerivAt ℝ P.error (P.slope y) y (axis o 0) := by
  have hp := (P.diff_proj y).hasFDerivAt.hasLineDerivAt (axis o 0)
  have hh := (P.diff_H y).hasFDerivAt.hasLineDerivAt (axis o 0)
  have hw := hp.sub ((P.null y).const_mul (g.gain b))
  rw [mul_zero, sub_zero] at hw
  exact hw.sub (hh.const_mul (g.α * g.σ b))

variable [OK s]

omit [LPGood p] in
lemma residual (y) :
    P.slope y - g.speed b * (Complex.I * w.k) * P.error y =
      (g.L b P.proj y - g.α * g.σ b * leading w.k o P.U P.H y) +
      g.speed b * (partialDeriv 0 P.proj y - Complex.I * w.k * P.proj y) +
      g.speed b * (Complex.I * w.k) * P.correction y := by
  rw [slope, error, Snap.L, leading, Snap.speed, Complex.ofReal_mul]
  linear_combination
    ((Real.sqrt 2 : ℝ) : ℂ) * g.α * Complex.I * w.k * P.U y * g.slope_gain b

omit [LPGood p] in
lemma correction_bound (y) : ‖P.correction y‖ ≤ p.V ^ (-0.002 : ℝ) := by
  unfold correction
  payfund [P.deep.1, P.H_bound y]

lemma crude (hy : y ∈ g.localBall) :
    ‖P.error y‖ ≤ p.V ^ (0.01 : ℝ) := by
  have hp : ‖P.proj y‖ ≤ p.hard * p.D ^ (-2 : ℝ) :=
    p.norm_band_le 0 w.k (fun z hz => P.mode_bound _ (Snap.local_step hy
      (closedBall_subset_closedBall (by norm_num) hz)))
  unfold error
  payfund [hp, P.U_bound y, P.correction_bound y]

/-- Control error in replacing x-derivative of projected mode by ik times value.
Use at a high point of `error`, so we have `Contact`. The projected mode may
itself be large; Bernstein is effective here because, discounting a plane wave,
it's small at the scale of current error, plus a tiny correction. -/
lemma rebound (hy : g.Core y) (hm : g.Contact P.error y) :
    ‖partialDeriv 0 P.proj y - Complex.I * w.k * P.proj y‖ ≤
      p.κ ^ (1.1 : ℝ) * ‖P.error y‖ + p.V ^ (-0.001 : ℝ) := by
  let d := 8 * ‖P.error y‖ + p.V ^ (-0.0015 : ℝ)
  have hu (t : ℝ) (ht : |t| ≤ 1) : ‖P.mode (y + t • unitVec 0)‖ ≤ p.V := by
    refine (P.mode_bound _ (Snap.local_step hy.ball ?_)).trans (by payfund [])
    simpa [norm_smul] using ht
  have hd (t : ℝ) (ht : |t| ≤ 1) :
      ‖P.proj (y + t • unitVec 0) - LP.wave w.k t • (g.gain b * P.U y)‖ ≤ d := by
    rw [smul_eq_mul, mul_left_comm, ← P.wave, ← P.error_add]
    unfold d
    have ht' : ‖t • (unitVec 0 : R3)‖ ≤ 1 := by simpa [norm_smul] using ht
    have h := le_add_of_sub_left_le ((hm _ ht').trans (g.cheap (ht'.trans (by norm_num))))
    payfund [h, P.correction_bound (y + t • unitVec 0)]
  have hb : ‖g.gain b * P.U y‖ ≤ p.V := by payfund [P.U_bound y]
  apply (LPGood.rebound P.smooth_mode _ hb hu hd).trans
  unfold d
  payfund []

/-- Sharp response: relative to power we pay only mild (`hard`-scale) losses,
*not* geometric losses. -/
theorem sharp (hk : w.High) (hy : dist y g.x ≤ 4) :
    ‖P.proj y - g.gain b * P.U y‖ ≤
      g.A * p.hard ^ 112 * w.maxTol / w.K := by
  -- At a penalized maximum, compare real growth to residual.
  obtain ⟨z, hz, hleg, hm⟩ := g.high_point hy P.continuous (fun _ => P.crude)
  have h := hm.read (P.along z) (g.speed b * (Complex.I * w.k))
  rw [P.residual, g.growth] at h
  have hr := P.response z hz
  change ‖g.L b P.proj z - _‖ ≤ _ at hr
  rw [← P.error_add]
  -- Rebound term absorbed because of the frequency gap.
  payfund [h, g.cheap_axis, hr, P.rebound hz hm, hleg, hk.1, hk.2,
    P.correction_bound z, P.correction_bound y]

end Probe

end Comparison

/-! ## Transmitter waves -/

variable {o : Bool}

lemma len_q (o) : ‖qaxis o‖ = 1 := by rw [← axis_zero, norm_axis]

def phase (o : Bool) : R3 →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + face o • EuclideanSpace.proj 1

lemma phase_eq (o) (y) : phase o y = y 0 + face o * y 1 := rfl

lemma phase_zero (o) : phase o (axis o 0) = 0 := by
  simp [phase_eq, qaxis]

lemma phase_x (o) : phase o (unitVec 0) = 1 := by simp [phase_eq]

lemma phase_bound (o) (y) : |phase o y| ≤ 4 * ‖y‖ := by
  have hb (i) : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
  rw [phase_eq, ← Real.norm_eq_abs]
  pay [face_abs o, hb 0, hb 1]

lemma broadcast_wave (k o d y) :
    broadcast k o d y = LP.wave k (phase o y) * d y := rfl

lemma norm_broadcast (k o d y) : ‖broadcast k o d y‖ = ‖d y‖ := by
  simp [broadcast_wave]

def plane (k : ℝ) (o : Bool) (a : ℂ) := broadcast k o (fun _ => a)

lemma norm_plane (k o a y) : ‖plane k o a y‖ = ‖a‖ :=
  norm_broadcast ..

lemma shift_plane (k o a y) (t : ℝ) :
    plane k o a (y + t • unitVec 0) = LP.wave k t * plane k o a y := by
  rw [plane, broadcast_wave, map_add, map_smul, phase_x, smul_eq_mul, mul_one,
    add_comm, LP.wave_add, mul_assoc, broadcast_wave]

lemma continuous_plane (k o a) : Continuous (plane k o a) :=
  ((LP.continuous_wave k).comp (phase o).continuous).mul continuous_const

lemma null_plane (k o a y) :
    HasLineDerivAt ℝ (plane k o a) 0 y (axis o 0) := by
  unfold HasLineDerivAt
  simp only [plane, broadcast_wave, map_add, map_smul, phase_zero, smul_zero, add_zero]
  exact hasDerivAt_const ..

lemma freeze_broadcast (k o d y z) :
    ‖broadcast k o d y - plane k o (d z) y‖ = ‖d y - d z‖ := by
  simp [broadcast_wave, plane, ← mul_sub]

lemma wave_rate (k t u) :
    ‖LP.wave k t - LP.wave k u‖ ≤ |k| * |t - u| :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (LP.hasDerivAt_wave k z).hasDerivWithinAt)
    (fun z _ => by simp) (mem_univ _) (mem_univ _)

def toQ (o : Bool) : ℂ →L[ℂ] C3 :=
  ContinuousLinearMap.toSpanSingleton ℂ (ofRealVec ℂ (qaxis o))

lemma norm_toQ (o) (a) : ‖toQ o a‖ = ‖a‖ := by
  rw [toQ, ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_ofRealVec, len_q, mul_one]

/-- The transmitter wave as a velocity along q (before multiplying
by response factor). -/
def waveVec (k o d y) := toQ o (broadcast k o d y)

lemma norm_waveVec (k o d y) : ‖waveVec k o d y‖ = ‖d y‖ := by
  rw [waveVec, norm_toQ, norm_broadcast]

variable {B : Packet} {d : R3 → ℂ} {s : Setting p} {w : Note p} {g : Snap s o}

lemma Sender.vec_rate (h : Sender p w.k B o d) (hk : w.High) (y z) :
    ‖waveVec w.k o d y - waveVec w.k o d z‖ ≤ p.hard ^ 4 * ‖y - z‖ := by
  rw [waveVec, waveVec, ← map_sub, norm_toQ]
  apply err_via (plane w.k o (d z) y)
  rw [freeze_broadcast, plane, broadcast_wave, broadcast_wave, ← sub_mul]
  have hφ : |phase o y - phase o z| ≤ 4 * ‖y - z‖ := by rw [← map_sub]; exact phase_bound ..
  payfund [hφ, wave_rate w.k (phase o y) (phase o z), h.small z, hk.2, h.broad y z]

lemma Sender.vec_cont (h : Sender p w.k B o d) (hk : w.High) :
    Continuous (waveVec w.k o d) :=
  ((lipschitzWith_iff_norm_sub_le (C := ⟨p.hard ^ 4, by payfund []⟩)).mpr (h.vec_rate hk)).continuous

/-! ## Commuting the filter -/

def atDir (v : R3) : (R3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
  { ContinuousLinearMap.apply ℝ ℂ v with map_smul' := fun _ _ => rfl }

def Snap.readL (g : Snap s o) (b) :=
  atDir (axis o 0) - g.speed b • atDir (unitVec 0)

lemma Snap.continuous_L (g : Snap s o) (b) {f : R3 → ℂ} (h : ContDiff ℝ 1 f) :
    Continuous (g.L b f) :=
  (g.readL b).continuous.comp (h.continuous_fderiv one_ne_zero)

lemma Snap.px_L [LPBase p] (g : Snap s o) (b k) {f : R3 → ℂ} (h : ContDiff ℝ 1 f) (y) :
    p.px k (g.L b f) y = g.L b (p.px k f) y := by
  change _ = g.readL b (fderiv ℝ (p.band 0 k f) y)
  rw [p.fderiv_band _ _ h, ← p.band_map _ _ (h.continuous_fderiv one_ne_zero)]
  rfl

lemma px_coord [LPBase p] {f : R3 → R3} (hf : Continuous f) (k i y) :
    p.px k (fun y => (f y i : ℂ)) y = proj p k 1 f y i := by
  rw [proj_one]
  exact p.band_map 0 k ((ofRealVec ℂ).continuous.comp hf) (EuclideanSpace.proj i) y

lemma px_mul (k : ℝ) (a : ℂ) (f : R3 → ℂ) (y) :
    p.px k (fun y => a * f y) y = a * p.px k f y :=
  p.band_smul 0 k a f y

namespace Fields

variable [LPGood p] [OK s] (f : Fields g) {y : R3}

lemma px_residual (h : g.Deep) (b) (hy : g.Core y) {source : ℂ}
    (hs : ‖proj p w.k 1 f.W y 2 - source‖ ≤ p.hard ^ 80 * w.maxTol) :
    ‖g.L b (p.px w.k (f.mode b)) y - g.α * g.σ b * source‖ ≤
      g.α * g.area * p.hard ^ 85 * w.maxTol := by
  -- Project the diagonal estimate.
  have hb : ‖g.L b (p.px w.k (f.mode b)) y - g.α * g.σ b * proj p w.k 1 f.W y 2‖ ≤
      p.hard * (g.α * p.V ^ (-0.0008 : ℝ)) := by
    have hc : Continuous (fun y => (f.W y 2 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj 2).continuous.comp f.physics.smooth_W.continuous)
    rw [← g.px_L _ _ (f.smooth_mode b), ← px_coord f.physics.smooth_W.continuous, ← px_mul]
    apply p.norm_band_sub_le _ _ (g.continuous_L _ (f.smooth_mode b)) (continuous_const.mul hc)
    intro z hz
    have hz' := closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 8 ≤ 1) hz
    exact f.diagonal h (Snap.local_step hy.ball hz') (hy.lower hz') b
  apply err_via (g.α * g.σ b * proj p w.k 1 f.W y 2)
  rw [← mul_sub]
  payfund [hb, hs]

/-- The component needed for velocity. Recoverable as the average of modes. -/
def alongQ (w : Note p) := p.px w.k (fun y => (f.V 0 y : ℂ))

lemma px_mode_pair (w : Note p) (y) :
    p.px w.k (f.mode false) y + p.px w.k (f.mode true) y = 2 * f.alongQ w y := by
  have h := p.band_add 0 w.k (f.smooth_mode false).continuous
    (f.smooth_mode true).continuous y
  simp only [mode_pair] at h
  exact h.symm.trans (px_mul ..)

end Fields

/-! ## Vorticity as a source -/

lemma source_fit {f : Fields g} {z}
    (hs : Sender p w.k B o d) (hz : dist z g.x ≤ 4)
    (hw : Close g.patch (proj p w.k 1 f.W) B (p.hard ^ 70 * w.maxTol)) :
    ∃ H, Differentiable ℝ H ∧ (∀ y, ‖H y‖ ≤ p.V ^ (0.252 : ℝ)) ∧
    ∀ y, g.Core y →
      ‖proj p w.k 1 f.W y 2 - leading w.k o (plane w.k o (d z)) H y‖ ≤
        p.hard ^ 80 * w.maxTol := by
  obtain ⟨H, hd, hb, he⟩ := hs.sends
  refine ⟨H, hd, hb, ?_⟩
  intro y hy
  have hf : ‖broadcast w.k o d y - plane w.k o (d z) y‖ ≤ p.V ^ (-0.08 : ℝ) := by
    rw [freeze_broadcast]
    rw [dist_comm] at hz
    payfund [mem_closedBall.mp hy.ball, hz, dist_triangle y g.x z, dist_eq_norm y z, hs.broad y z]
  have hj : ‖proj p w.k 1 f.W y 2 - B y 2‖ ≤ p.hard ^ 70 * w.maxTol :=
    (PiLp.norm_apply_le (proj p w.k 1 f.W y - B y) 2).trans
      (hw y (Snap.local_step hy.ball (mem_closedBall_self zero_le_one)))
  apply err_via (B y 2)
  rw [← sub_add_sub_cancel (B y 2) (leading w.k o (broadcast w.k o d) H y),
    leading, leading, add_sub_add_right_eq_sub, ← mul_sub, ← sub_sub, axis_zero]
  payfund [hj, hf, he y, w.size.hi]

variable [LPGood p] [OK s]

namespace Fields

variable (f : Fields g) {z : R3}

/-- Coarse vorticity agreement yields sharp scalar response. -/
theorem scalar (h : g.Deep) (hk : w.High)
    (hs : Sender p w.k B o d) (hz : dist z g.x ≤ 4)
    (hw : Close g.patch (proj p w.k 1 f.W) B (p.hard ^ 70 * w.maxTol)) :
    ‖f.alongQ w z - g.schur * broadcast w.k o d z‖ ≤
      g.A * p.hard ^ 120 * w.maxTol / w.K := by
  obtain ⟨H, hd, hb, he⟩ := source_fit hs hz hw
  have sharp (b) : ‖p.px w.k (f.mode b) z - g.gain b * broadcast w.k o d z‖ ≤
      g.A * p.hard ^ 112 * w.maxTol / w.K := by
    let test : Probe g w b := {
      deep := h
      mode := f.mode b
      smooth_mode := f.smooth_mode b
      mode_bound _ hy := f.mode_bound hy b
      U := plane w.k o (d z)
      cont_U := continuous_plane _ _ _
      null := null_plane _ _ _
      wave := shift_plane _ _ _
      U_bound := by intro; rw [norm_plane]; payfund [hs.small z, hk.2]
      H := H
      diff_H := hd
      H_bound := hb
      response y hy := f.px_residual h b hy (he _ hy)
    }
    exact test.sharp hk hz
  have ha := norm_add_le (p.px w.k (f.mode false) z - g.gain false * broadcast w.k o d z)
    (p.px w.k (f.mode true) z - g.gain true * broadcast w.k o d z)
  rw [sub_add_sub_comm, ← add_mul, g.gain_pair, f.px_mode_pair, mul_assoc, ← mul_sub,
    norm_mul] at ha
  payfund [ha, sharp false, sharp true]

/-! ## Back to the projected velocity -/

def real_u (y) := s.μ⁻¹ • ofRealVec ℂ (f.u y)

omit [LPGood p] [OK s] in
lemma px_real_u (k z) :
    p.px k f.real_u z = s.μ⁻¹ • proj p k 1 f.u z := by
  rw [proj_one]
  exact p.band_real_smul 0 k _ _ _

omit [LPGood p] [OK s] in
lemma in_patch (hz : dist z g.x ≤ 4) :
    closedBall z (1 / 8) ⊆ g.patch := by
  intro y hy
  apply mem_ball.mpr
  payfund [mem_closedBall.mp hy, hz, dist_triangle y z g.x]

lemma px_recover (h : g.Deep) (w : Note p) (hz : dist z g.x ≤ 4) :
    ‖s.μ⁻¹ • proj p w.k 1 f.u z - (g.n / s.μ) • toQ o (f.alongQ w z)‖ ≤ p.V ^ (-0.1 : ℝ) := by
  let L := (g.n / s.μ) • toQ o
  change ‖_ - L _‖ ≤ _
  have hv : Continuous (fun y => (f.V 0 y : ℂ)) :=
    Complex.continuous_ofReal.comp (f.smooth_V 0).continuous
  rw [← f.px_real_u, alongQ, TierBudgets.px, TierBudgets.px, ← p.band_map _ _ hv]
  have hu : Continuous f.real_u :=
    ((ofRealVec ℂ).continuous.comp f.physics.smooth_u.continuous).const_smul s.μ⁻¹
  refine (p.norm_band_sub_le 0 w.k hu (L.continuous.comp hv)
    (d := p.V ^ (-0.2 : ℝ)) ?_).trans (by payfund [])
  intro y hy
  have e : L (f.V 0 y) = ofRealVec ℂ ((g.n / s.μ * f.V 0 y) • qaxis o) := by
    rw [map_smul, mul_smul, ← Complex.coe_smul (f.V 0 y)]
    rfl
  rw [Function.comp_apply, e, real_u, ← map_smul, ← map_sub, norm_ofRealVec]
  exact f.recover h (in_patch hz hy)

lemma px_shallow (h : g.Shallow) (k) (hz : dist z g.x ≤ 4) :
    ‖s.μ⁻¹ • proj p k 1 f.u z‖ ≤ p.V ^ (-0.006 : ℝ) := by
  rw [← f.px_real_u]
  refine (p.norm_band_le 0 k (d := p.V ^ (-0.007 : ℝ)) ?_).trans (by payfund [])
  intro y hy
  rw [real_u, ← map_smul, norm_ofRealVec]
  exact f.shallow h (in_patch hz hy)

/-- Sharp velocity estimate. Near the freezing point, the normalized x-projected
velocity agrees with the target wave times response. Main error weighted by
the power; only the *maximum* tolerance is used, since this step is nonlocal.
-/
theorem pressure (h : g.Deep ∨ g.Shallow) (hk : w.High)
    (hs : Sender p w.k B o d) (hz : dist z g.x ≤ 4)
    (hw : Close g.patch (proj p w.k 1 f.W) B (p.hard ^ 70 * w.maxTol)) :
    ‖s.μ⁻¹ • proj p w.k 1 f.u z -
      response s g.F o g.x g.t • waveVec w.k o d z‖ ≤
      power s g.F o g.x g.t * (p.hard ^ 130 * w.maxTol / w.K) +
        p.V ^ (-0.005 : ℝ) := by
  rcases h with h | h
  · apply err_via ((g.n / s.μ) • toQ o (f.alongQ w z))
    rw [g.response_eq, waveVec, mul_smul, ← Complex.coe_smul g.schur,
      ← map_smul _ (g.schur : ℂ), ← smul_sub, ← map_sub, norm_smul, norm_toQ,
      smul_eq_mul, g.power_eq]
    payfund [f.scalar h hk hs hz hw, f.px_recover h w hz]
  · have hr := g.response_le
    rw [g.power_eq] at hr ⊢
    payfund [f.px_shallow h w.k hz, hr, show _ ≤ _ from h,
      norm_waveVec w.k o d z, hs.small z, hk.2]

end Fields

end VorticityPreparation.LayerGeneration.Purify.Amp

end

end OAI.MathematicalPhysics.NavierStokes
