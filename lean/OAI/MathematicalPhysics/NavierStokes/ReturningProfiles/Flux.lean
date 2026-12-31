module

public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.VectorCalculus.Energy
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Testing spatial conservation inequalities

Paper V §9.

* `test`: local spatial testing with the ball cutoff. (Works
  for both enstrophy and energy.)
* `whole`: passing to the limit of arbitrarily large balls.
* `Fading.strict`: differential inequality for enstrophy of an
  ancient flow with pointwise decay.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Flux

open Set Filter _root_.MeasureTheory Metric Topology
open scoped Analysis.VectorCalculus.FastVector

@[expose] public section

/-! ## Testing -/

def K (w : R3 → R3) (x : R3) := ‖w x‖ ^ 2

def D (w : R3 → R3) (x : R3) := ∑ i, ‖partialDeriv i w x‖ ^ 2

variable {u w : R3 → R3}

theorem smooth (h : ContDiff ℝ 2 w) : ContDiff ℝ 2 (K w) := h.norm_sq ℝ

/-- Diffusion and advection. -/
theorem transport (hu : ContDiff ℝ 1 u) (hz : ∀ x, coordDivergence u x = 0) (hw : ContDiff ℝ 2 w)
    (ν : ℝ) (x : R3) :
    2 * dot (w x) (ν • coordLaplacian w x - advect u w x) + 2*ν*D w x =
    ν * coordLaplacian (K w) x - coordDivergence (K w • u) x := by
  have dw := hw.differentiable (by decide) x
  change _ = _ - coordDivergence (fun y => K w y • u y) x
  rw [coordDivergence_smul ((smooth hw).differentiable (by decide) x)
    (hu.differentiable one_ne_zero x), hz, mul_zero, add_zero,
    show K w = (fun y => dotCLM ℝ (w y) (w y)) by ext; simp [K, dot_self],
    advect_bil u _ dw dw, lap_square (fun _ _ => dot_comm ..) hw]
  simp only [dotCLM_apply, dot_sub_right, dot_smul_right, dot_comm (advect _ _ _), dot_self, D]
  ring

/-- Pointwise curl-square identity. -/
private theorem curl_identity (hu : ContDiff ℝ 2 u) (hz : coordDivergence u = 0) (x : R3) :
    D u x = K (curl u) x + coordDivergence (advect u u) x := by
  rw [D, K, pd_sq_eq_curl_sq_add, coordDivergence_advect (hu.differentiable (by decide) x)
    hu.contDiffAt, hz]
  simp [mtrace, mentry_mul, mul_comm]

def cutoff (r : ℝ) : R3 → ℝ := cutBall 0 r (2*r)

variable {r : ℝ}

theorem cutoff_smooth : ContDiff ℝ 2 (cutoff r) := contDiff_cutBall.of_le (by decide)

theorem light (x : R3) : cutoff r x ∈ Icc 0 1 := ⟨cutBall_nonneg, cutBall_le_one⟩

theorem full (hr : 0 < r) {x : R3} (hx : ‖x‖ ≤ r) : cutoff r x = 1 :=
  cutBall_one (by linarith) (by simpa using hx)

theorem radius (hr : 0 < r) : tsupport (cutoff r) ⊆ closedBall 0 (2*r) :=
  tsupport_cutBall hr.le (by linarith)

private theorem compact (hr : 0 < r) : HasCompactSupport (cutoff r) :=
  hasCompactSupport_cutBall hr.le (by linarith)

/-- Coefficient covers Laplacian also. -/
def factor : ℝ := 10^12

theorem factor_pos : 0 < factor := by unfold factor; norm_num

private theorem bounds (hr : 0 < r) (x : R3) :
    ‖grad (cutoff r) x‖ ≤ factor / r ∧ ‖coordLaplacian (cutoff r) x‖ ≤ factor / r^2 := by
  have h : JetBoundAt 2 2 (r/8192) (cutoff r) x 36 := by
    simpa only [show 2*r-r=r by ring] using!
      (jetAt_cutBall (a := (0 : R3)) (x := x) (k := 2) hr.le (R := 2*r) (by linarith))
  rw [norm_grad_real]
  refine ⟨(h.fderiv_le (by positivity) (by decide)).trans ?_, ?_⟩
  · unfold factor; field_simp; norm_num
  · apply ((h.coordLaplacian (k := 0) (by positivity)).norm_le).trans
    unfold lapCost
    norm_num [pdCost, factor]
    field_simp
    norm_num

theorem cut_integrable (hr : 0 < r) {f : R3 → ℝ} (c : Continuous f) :
    Integrable (fun x => cutoff r x * f x) :=
  (cutoff_smooth.continuous.mul c).integrable_of_hasCompactSupport (compact hr).mul_right

variable {ν : ℝ} {k f : R3 → ℝ} {F : R3 → R3}

/-- Local charge, testing once with a cutoff. -/
theorem test (hr : 0 < r) (hν : 0 ≤ ν) (ck : ContDiff ℝ 2 k) (cF : ContDiff ℝ 1 F)
    (cf : Continuous f) (h : ∀ x, f x ≤ ν * coordLaplacian k x - coordDivergence F x) :
    ∫ x, cutoff r x * f x ≤ ∫ x in closedBall 0 (2*r),
      ν * (factor / r^2 * ‖k x‖) + factor / r * ‖F x‖ := by
  have l := (contDiff_coordLaplacian ck (m := 0) (by decide)).continuous
  have d := (contDiff_coordDivergence cF (k := 0) (by decide)).continuous
  have i := ((cut_integrable hr l).const_mul ν).sub (cut_integrable hr d)
  refine (integral_mono (cut_integrable hr cf) i (fun x => ?_)).trans ?_
  · exact (mul_le_mul_of_nonneg_left (h x) (light x).1).trans_eq (by dsimp; ring)
  have t : ContDiff ℝ 2 (cutoff r) := cutoff_smooth
  have j : Integrable (fun x => coordLaplacian (cutoff r) x * k x) := ((contDiff_coordLaplacian t (m := 0) (by decide)).continuous.mul
    ck.continuous).integrable_of_hasCompactSupport (μ := volume) (hasCompactSupport_coordLaplacian (compact hr)).mul_right
  have p := Energy.integrable_dot (hasCompactSupport_diffOp (hf := (compact hr)) grad_op)
    (contDiff_grad t (k := 0) (by decide)).continuous cF.continuous
  have e := integral_grad_dot (t.of_le (by decide)) (compact hr)
    (fun _ _ => cF.contDiffAt)
  dsimp only [Pi.sub_apply]
  rw [integral_sub ((cut_integrable hr l).const_mul ν) (cut_integrable hr d),
    sub_eq_add_neg, ← e, integral_const_mul,
    ← integral_coordLaplacian_mul t (compact hr) (fun _ _ => ck.contDiffAt),
    ← integral_const_mul, ← integral_add (j.const_mul ν) p,
    ← integral_indicator measurableSet_closedBall]
  refine integral_mono ((j.const_mul ν).add p)
    ((ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
      (Continuous.continuousOn ?_)).integrable_indicator
      measurableSet_closedBall) ?_
  · have := ck.continuous; have := cF.continuous; fun_prop
  intro x
  dsimp only
  by_cases hx : x ∈ closedBall 0 (2*r)
  · rw [indicator_of_mem hx]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hν) ?_
    · refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs, norm_mul]
      exact mul_le_mul_of_nonneg_right (bounds hr x).2 (norm_nonneg _)
    · exact (le_trans (le_abs_self _) (norm_dot_le _ (F x))).trans
        (mul_le_mul_of_nonneg_right (bounds hr x).1 (norm_nonneg _))
  · rw [indicator_of_notMem hx,
      image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (coordLaplacian (cutoff r)) from fun a => hx (radius hr (tsupport_coordLaplacian_subset a))),
      image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (grad (cutoff r)) from
          fun a => hx (radius hr (grad_op.tsupport_subset a)))]
    simp

/-- Global budget when the flux costs essentially nothing. -/
private theorem whole (hν : 0 ≤ ν) (ck : ContDiff ℝ 2 k) (cF : ContDiff ℝ 1 F)
    (cf : Continuous f) (h : ∀ x, f x ≤ ν * coordLaplacian k x - coordDivergence F x)
    (ik : Integrable k) (iF : Integrable (fun x => (1+‖x‖)⁻¹ * ‖F x‖)) (i : Integrable f) :
    ∫ x, f x ≤ 0 := by
  have left : Tendsto (fun r => ∫ x, cutoff r x * f x) atTop (nhds (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (.of_forall fun _ => (cutoff_smooth.continuous.mul cf).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun x => ?_) i.norm (.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (light x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (light x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ‖x‖] with r hr hx
      simp [full hr hx]
  let g r := (closedBall 0 (2*r)).indicator
    (fun x => ν * (factor / r^2 * ‖k x‖) + factor / r * ‖F x‖)
  have pos := factor_pos
  have right : Tendsto (fun r => ∫ x, g r x) atTop (nhds (∫ _x : R3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ν * (factor * ‖k x‖) + (3 * factor) * ((1+‖x‖)⁻¹ * ‖F x‖))
      (.of_forall fun r => (Continuous.aestronglyMeasurable ?_).indicator
        measurableSet_closedBall)
      ?_ (((ik.norm.const_mul _).const_mul _).add (iF.const_mul _))
      (.of_forall fun x => ?_)
    · have := ck.continuous; have := cF.continuous; fun_prop
    · filter_upwards [eventually_ge_atTop 1] with r hr
      refine .of_forall fun x => ?_
      unfold g
      by_cases hx : x ∈ closedBall 0 (2*r)
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity), ← mul_assoc (3*_)]
        gcongr
        · exact div_le_self pos.le (one_le_pow₀ hr)
        · simp only [mem_closedBall, dist_zero_right] at hx
          field_simp
          linarith
      · rw [indicator_of_notMem hx, norm_zero]
        positivity
    · have j := ((((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop factor).mul_const
          ‖k x‖).const_mul ν).add
          ((tendsto_id.const_div_atTop factor).mul_const ‖F x‖)
      rw [zero_mul, mul_zero, zero_mul, add_zero] at j
      refine j.congr' ?_
      filter_upwards [eventually_ge_atTop ‖x‖] with r hr
      dsimp only [g, id]
      rw [indicator_of_mem (show x ∈ closedBall 0 (2*r) by
        simp; linarith [norm_nonneg x])]
  rw [integral_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold g
  rw [integral_indicator measurableSet_closedBall]
  exact test hr hν ck cF cf h

end

/-!
## Strict enstrophy inequality with pointwise decay

For Proposition 9.4 in Paper V. We use more than just the homogeneous
Sobolev information there: we have actual decay bounds on derivatives
from the histories. In particular we can differentiate the integral
by dominated convergence. We include details on using incompressibility
to test stretching with vorticity (exact constant).
-/

@[expose] public section

def tail (x : R3) : ℝ := (1 + ‖x‖)⁻¹

def rate (ν : ℝ) (u w : R3 → R3) : R3 → R3 :=
  ν • coordLaplacian w - advect u w + advect w u

def peak (w : R3 → R3) : ℝ := ⨆ x, ‖w x‖

/-- Decay hypotheses on a slice; `u` velocity, `w` vorticity. -/
structure Fade (C : ℝ) (u w : R3 → R3) : Prop where
  nonneg : 0 ≤ C
  reg : ContDiff ℝ 2 u
  sol : coordDivergence u = 0
  nonzero : u ≠ 0
  vort : curl u = w
  smooth : ContDiff ℝ 2 w
  slow x : ‖u x‖ ≤ C * tail x
  spin x : ‖w x‖ ≤ C * tail x ^ 2
  du x : ‖fderiv ℝ u x‖ ≤ C * tail x ^ 2
  dw x : ‖fderiv ℝ w x‖ ≤ C * tail x ^ 2
  lw x : ‖coordLaplacian w x‖ ≤ C * tail x ^ 2

structure Fading (ν : ℝ) (v w : ℝ → R3 → R3) : Prop where
  pos : 0 < ν
  slices : ∀ t < 0, ∃ C, ∀ᶠ s in 𝓝 t, Fade C (v s) (w s)
  evolves : ∀ t < 0, ∀ x, HasDerivAt (fun s => w s x) (rate ν (v t) (w t) x) t

private theorem tail_pos (x : R3) : 0 < tail x := by unfold tail; positivity

private theorem tail_le (x : R3) : tail x ≤ 1 := inv_le_one_of_one_le₀ (by simp)

private theorem tail_sq (x : R3) : tail x ^ 2 ≤ tail x :=
  pow_le_of_le_one (tail_pos x).le (tail_le x) (by decide)

theorem continuous_tail : Continuous tail := by unfold tail; fun_prop (disch := intro; positivity)

end

public theorem four (a : ℝ) : Integrable (fun x => a * tail x ^ 4) := by
  have h := integrable_one_add_norm (E := R3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h.const_mul a).congr (.of_forall fun x => ?_)
  dsimp only [tail]
  rw [inv_pow, Real.rpow_neg (by positivity)]
  norm_num

variable {ν C : ℝ}

private theorem dissipation {u : R3 → R3} (h : ContDiff ℝ 2 u)
    (b : ∀ x, ‖fderiv ℝ u x‖ ≤ C * tail x ^ 2) :
    Continuous (D u) ∧ Integrable (D u) := by
  have c : Continuous (D u) := continuous_finsetSum _ fun i _ =>
    (contDiff_partialDeriv h i (m := 0) (by decide)).continuous.norm.pow 2
  refine ⟨c, (four (3*C^2)).mono' c.aestronglyMeasurable (.of_forall fun x => ?_)⟩
  rw [D, Real.norm_of_nonneg (by positivity)]
  refine (Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_partialDeriv_le i).trans (b x)) 2)).trans_eq ?_
  simp; ring

private theorem positive {u : R3 → R3} (h : ContDiff ℝ 2 u) (nz : u ≠ 0)
    (a : ∀ x, ‖u x‖ ≤ C * tail x) (b : ∀ x, ‖fderiv ℝ u x‖ ≤ C * tail x ^ 2) :
    0 < ∫ x, D u x := by
  by_contra hf
  obtain ⟨c, i⟩ := dissipation h b
  have z x : fderiv ℝ u x = 0 := by
    by_contra dne
    have p : 0 < D u x :=
      (sq_pos_of_pos (norm_pos_iff.mpr dne)).trans_le (norm_fderiv_sq_le _ _)
    exact hf (integral_pos_of_integrable_nonneg_nonzero c i
      (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) p.ne')
  apply nz
  funext x
  have ht : Tendsto (fun y => C * tail y) (cocompact R3) (𝓝 0) := by
    have i : Tendsto (fun y => 1+‖y‖) (cocompact R3) atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
    simpa [tail] using i.inv_tendsto_atTop.const_mul C
  exact norm_le_zero_iff.mp <| ge_of_tendsto' ht fun y => by
    rw [is_const_of_fderiv_eq_zero (h.differentiable (by decide)) z x y]
    exact a y

namespace Fade

variable {u w : R3 → R3} (h : Fade C u w)

include h

private theorem spin' x : ‖w x‖ ≤ C * tail x :=
  (h.spin x).trans (mul_le_mul_of_nonneg_left (tail_sq _) h.nonneg)

private theorem ik : Integrable (K w) := by
  refine (four (C^2)).mono' (Flux.smooth h.smooth).continuous.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [K, Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.spin x) 2).trans_eq (by ring)

/-- One direction suffices. -/
private theorem dirichlet : (∫ x, D u x) ≤ ∫ x, K w x := by
  obtain ⟨c, i⟩ := dissipation h.reg h.du
  have cf : ContDiff ℝ 1 (-advect u u) :=
    (contDiff_advect (h.reg.of_le (by decide)) h.reg (by decide)).neg
  rw [← sub_nonpos, ← integral_sub i h.ik]
  refine whole (ν := 0) le_rfl (Flux.smooth h.smooth) cf
    (c.sub (Flux.smooth h.smooth).continuous) (fun x => ?_) h.ik ?_ (i.sub h.ik)
  · rw [zero_mul, coordDivergence_op.neg_pi, Pi.neg_apply, zero_sub, neg_neg,
      curl_identity h.reg h.sol, h.vort, add_sub_cancel_left]
  · refine (four (C^2)).mono' (continuous_tail.mul cf.continuous.norm).aestronglyMeasurable
      (.of_forall fun x => ?_)
    have p := tail_pos x
    rw [Pi.neg_apply, norm_neg, Real.norm_of_nonneg (by positivity), advect_eq_fderiv]
    refine (mul_le_mul_of_nonneg_left (((fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul (h.du x) (h.slow x) (norm_nonneg _)
        ((norm_nonneg _).trans (h.du x)))) p.le).trans_eq ?_
    ring

private theorem positive' : 0 < ∫ x, K w x :=
  (positive h.reg h.nonzero h.slow h.du).trans_le h.dirichlet

private theorem diss_pos : 0 < ∫ x, D w x := by
  refine positive h.smooth ?_ h.spin' h.dw
  rintro rfl
  simpa [K] using h.positive'

private theorem bdd : BddAbove (range (fun x => ‖w x‖)) :=
  ⟨C, by rintro _ ⟨x, rfl⟩; exact (h.spin' x).trans (mul_le_of_le_one_right h.nonneg (tail_le x))⟩

private theorem le_peak (x) : ‖w x‖ ≤ peak w := le_ciSup h.bdd x

private theorem peak_nn : 0 ≤ peak w := (norm_nonneg _).trans (h.le_peak 0)

private theorem stretch (x) :
    2 * dot (w x) (advect w u x) ≤ peak w * (D u x + K w x) := by
  let g := ‖fderiv ℝ u x‖
  calc
    _ ≤ 2 * (peak w * (g * ‖w x‖)) := by
      rw [advect_eq_fderiv]
      gcongr
      exact ((show _ ≤ ‖dot (w x) _‖ from le_abs_self _).trans
        (norm_dot_le ..)).trans (mul_le_mul (h.le_peak x)
          ((fderiv ℝ u x).le_opNorm _) (norm_nonneg _) h.peak_nn)
    _ = peak w * (2 * (g * ‖w x‖)) := by ring
    _ ≤ _ := by
      have e : g^2 ≤ D u x := norm_fderiv_sq_le _ _
      exact mul_le_mul_of_nonneg_left (by rw [K]; linarith [sq_nonneg (g - ‖w x‖)]) h.peak_nn

private theorem slow' (x) : ‖u x‖ ≤ C :=
  (h.slow x).trans (mul_le_of_le_one_right h.nonneg (tail_le _))

private theorem bound (hn : 0 < ν) (x) :
    ‖rate ν u w x‖ ≤ ((ν + C + C) * C) * tail x ^ 2 := by
  have p := h.nonneg
  have q : ‖w x‖ ≤ C := (h.spin' x).trans (mul_le_of_le_one_right p (tail_le _))
  rw [rate, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, advect_eq_fderiv, advect_eq_fderiv]
  let e := C * tail x ^ 2
  refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg hn.le, show (ν+C+C)*C*tail x^2 = ν*e+e*C+e*C by unfold e; ring]
  gcongr
  · exact h.lw x
  · exact ((fderiv ℝ w x).le_opNorm _).trans (mul_le_mul (h.dw x) (h.slow' x)
      (norm_nonneg _) (by positivity))
  · exact ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul (h.du x) q
      (norm_nonneg _) (by positivity))

omit h in
private def changeK (ν : ℝ) (u w : R3 → R3) (x : R3) : ℝ :=
  2 * dot (w x) (rate ν u w x)

private theorem cont : Continuous (changeK ν u w) := by
  refine continuous_const.mul ?_
  simp_rw [dot_eq_inner]
  refine h.smooth.continuous.inner (.add (.sub (.const_smul ?_ _) ?_) ?_)
  · exact (contDiff_coordLaplacian h.smooth (m := 0) (by decide)).continuous
  · exact (contDiff_advect (h.reg.of_le (m := 0) (by decide)) h.smooth (by decide)).continuous
  · exact (contDiff_advect (h.smooth.of_le (m := 0) (by decide)) h.reg (by decide)).continuous

private theorem major (hn : 0 < ν) (x) :
    ‖changeK ν u w x‖ ≤ (2 * C^2 * (ν + C + C)) * tail x ^ 4 := by
  have p := h.nonneg
  rw [changeK, norm_mul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((norm_dot_le ..).trans
    (mul_le_mul (h.spin x) (h.bound hn x) (norm_nonneg _) (by positivity))) (by norm_num)).trans_eq
    (by ring)

private theorem strict (hn : 0 < ν) : (∫ x, changeK ν u w x) < 2 * peak w * ∫ x, K w x := by
  obtain ⟨c, i⟩ := dissipation h.reg h.du
  obtain ⟨d, j⟩ := dissipation h.smooth h.dw
  have k := Flux.smooth h.smooth
  have u1 := h.reg.of_le (show 1 ≤ 2 by decide)
  have cf := (k.of_le (by decide)).smul u1
  have m : Integrable (changeK ν u w) :=
    (four _).mono' h.cont.aestronglyMeasurable (.of_forall (h.major hn))
  suffices (∫ x, changeK ν u w x) + (2*ν) * (∫ x, D w x) ≤
      peak w * ((∫ x, D u x) + ∫ x, K w x) by
    have := mul_pos hn h.diss_pos
    linarith [mul_le_mul_of_nonneg_left h.dirichlet h.peak_nn]
  have g : Integrable (fun x => changeK ν u w x + 2 * ν * D w x) := m.add (j.const_mul _)
  have q : Integrable (fun x => peak w * (D u x + K w x)) := (i.add h.ik).const_mul _
  rw [← sub_nonpos, ← integral_add i h.ik, ← integral_const_mul, ← integral_const_mul,
      ← integral_add m (j.const_mul _), ← integral_sub g q]
  refine whole hn.le k cf ?_ (fun x => ?_) h.ik ?_ (g.sub q)
  · exact (h.cont.add (continuous_const.mul d)).sub
      (continuous_const.mul (c.add k.continuous))
  · rw [changeK, rate, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, dot_add_right]
    linarith [transport u1 (congrFun h.sol) h.smooth ν x, h.stretch x]
  · refine (h.ik.const_mul C).mono'
      (continuous_tail.mul cf.continuous.norm).aestronglyMeasurable (.of_forall fun x => ?_)
    change ‖tail x * ‖K w x • u x‖‖ ≤ _
    have := tail_pos x
    have : 0 ≤ K w x := sq_nonneg _
    rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg this]
    exact (mul_le_of_le_one_left (by positivity) (tail_le x)).trans
      ((mul_le_mul_of_nonneg_left (h.slow' x) this).trans_eq (mul_comm ..))

end Fade

namespace Fading

/-! ### Evolution -/

variable {v w : ℝ → R3 → R3} (h : Fading ν v w) {t : ℝ}

include h

private theorem slice (ht : t < 0) : ∃ C, Fade C (v t) (w t) :=
  (h.slices t ht).imp fun _ s => s.self_of_nhds

public theorem positive (ht : t < 0) : 0 < ∫ x, K (w t) x :=
  let ⟨_, s⟩ := h.slice ht; s.positive'

public theorem bdd (ht : t < 0) : BddAbove (range (fun x => ‖w t x‖)) :=
  let ⟨_, s⟩ := h.slice ht; s.bdd

/-- Strict enstrophy inequality. -/
public theorem strict (ht : t < 0) :
    ∃ d, HasDerivAt (fun a => ∫ x, K (w a) x) d t ∧
      d < 2 * peak (w t) * ∫ x, K (w t) x := by
  obtain ⟨C, s⟩ := h.slices t ht
  have g := s.self_of_nhds
  refine ⟨_, ?_, g.strict h.pos⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun a => Fade.changeK ν (v a) (w a))
    (s := {a | Fade C (v a) (w a)} ∩ Iio 0) (inter_mem s (gt_mem_nhds ht))
    (s.mono fun _ x => x.ik.aestronglyMeasurable) g.ik g.cont.aestronglyMeasurable
    (.of_forall fun x a ha => Fade.major ha.1 h.pos x) (four _) ?_).2
  refine .of_forall fun x a ha => ?_
  rw [Fade.changeK, dot_eq_inner]
  exact (h.evolves a ha.2 x).norm_sq

/-- Uniform time continuity also follows from the bound on ∂ₜω. -/
private theorem uniform (ht : t < 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x, dist (w s x) (w t x) < ε := by
  obtain ⟨C, g⟩ := h.slices t ht
  obtain ⟨r, hr, mem⟩ := Metric.eventually_nhds_iff.mp (g.and (gt_mem_nhds ht))
  let L := (ν + C + C)*C
  have small : ∀ᶠ s in 𝓝 t, L * ‖s-t‖ < ε :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).norm)).continuousAt.eventually
      (gt_mem_nhds (by simpa)))
  filter_upwards [Metric.ball_mem_nhds t hr, small] with s hs sm x
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ sm
  apply (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (h.evolves a (mem ha).2 x).hasDerivWithinAt) _ (Metric.mem_ball_self hr) hs
  intro a ha
  have q := (mem ha).1
  have := q.nonneg
  have := h.pos
  exact (q.bound h.pos x).trans
    (mul_le_of_le_one_right (by positivity) ((tail_sq x).trans (tail_le x)))

public theorem joint {x : R3} (ht : t < 0) :
    ContinuousAt (fun z : ℝ × R3 => w z.1 z.2) (t, x) := by
  obtain ⟨_, g⟩ := h.slice ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [continuous_fst.continuousAt.eventually (h.uniform ht (half_pos he)),
    Metric.tendsto_nhds.mp (g.smooth.continuous.comp continuous_snd).continuousAt _ (half_pos he)]
    with z hz hz'
  exact lt_of_le_of_lt (dist_triangle ..) (add_halves ε ▸ add_lt_add (hz _) hz')

public theorem peak_cont (ht : t < 0) : ContinuousAt (fun s => peak (w s)) t := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.uniform ht (half_pos he), gt_mem_nhds ht] with s hs hs'
  have le a {b : ℝ} (hb : b < 0) (d : ∀ x, dist (w a x) (w b x) < ε/2) :
      peak (w a) ≤ ε/2 + peak (w b) :=
    ciSup_le fun x => (norm_le_norm_add_norm_sub (w b x) (w a x)).trans (by
      rw [← dist_eq_norm, dist_comm, add_comm]
      exact add_le_add (d x).le (le_ciSup (h.bdd hb) x))
  rw [Real.dist_eq, abs_lt]
  have := le t hs' fun x => by rw [dist_comm]; exact hs x
  constructor <;> linarith [le s ht hs]

end Fading
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Flux
