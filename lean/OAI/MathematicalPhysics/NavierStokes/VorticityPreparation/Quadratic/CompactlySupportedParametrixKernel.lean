module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.Analysis.VectorCalculus.Identities

/-!
# A compactly supported parametrix kernel

For the local straight-column calculation in the proof of quadratic response
(Paper I, § on horizontal slices) we'll use a smooth Green function with two
cutoffs. Here we record its elementary identities.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Quadratic

open _root_.MeasureTheory Set Filter Topology
open scoped ContDiff FastVector

namespace LogProfile

def step (t : ℝ) := Real.smoothTransition (t - 1)
def slope (t : ℝ) := -(step t) / (2 * t)
/-- A rounded −log of radius, as function of squared radius. -/
def primitive (t : ℝ) := -(Real.log 2) / 2 + ∫ u in (2 : ℝ)..t, slope u

theorem smooth_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem step_hi {t} (ht : 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_lo {t} (ht : t ≤ 1) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem slope_id (t) : slope t * t = -(step t) / 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [step_lo (by norm_num : (0 : ℝ) ≤ 1)]
  unfold slope
  field_simp

theorem smooth_slope : ContDiff ℝ ∞ slope := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · apply ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht
    simp [slope, step_lo ht.le]
  · exact smooth_step.neg.contDiffAt.div
      (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) ht)

theorem slope_deriv (t) : deriv slope t * t + slope t = -(deriv step t) / 2 := by
  have h := (((smooth_slope.differentiable (by simp) t).hasDerivAt).mul (hasDerivAt_id' t))
  simpa only [mul_one] using h.unique
    (show HasDerivAt (slope * fun y => y) (-(deriv step t) / 2) t from by
      rw [show slope * (fun y => y) = (fun t => -(step t) / 2) from funext slope_id]
      exact (smooth_step.differentiable (by simp) t).hasDerivAt.neg.div_const _)

theorem deriv_primitive (t) : HasDerivAt primitive (slope t) t := by
  have h := smooth_slope.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add _

theorem smooth_primitive : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (deriv_primitive t).differentiableAt, ?_⟩
  rw [show deriv primitive = slope from funext fun t => (deriv_primitive t).deriv]
  exact smooth_slope

theorem primitive_hi {t} (ht : 2 ≤ t) : primitive t = -(Real.log t) / 2 := by
  unfold primitive
  have h (u) (hu : u ∈ uIcc 2 t) : HasDerivAt (fun x => -(Real.log x) / 2) (slope u) u := by
    rw [uIcc_of_le ht] at hu
    rw [slope, step_hi hu.1, mul_comm 2 u, ← div_div, neg_div, one_div]
    exact (Real.hasDerivAt_log ((lt_of_lt_of_le (by norm_num) hu.1).ne')).neg.div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (smooth_slope.continuous.intervalIntegrable _ _)]
  ring

def blob (t) := 2 * deriv step t
def mass := ∫ x : R2, blob (‖x‖ ^ 2)

theorem smooth_blob : ContDiff ℝ ∞ blob :=
  contDiff_const.mul (contDiff_infty_iff_deriv.mp smooth_step).2

theorem blob_hi {t} (ht : 2 < t) : blob t = 0 := by
  have h : step =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds ht).mono fun _ h => step_hi h.le
  simp [blob, h.deriv_eq]

theorem blob_nonneg (t) : 0 ≤ blob t := by
  have h : Monotone step := fun _ _ h => Real.smoothTransition.monotone (by gcongr)
  exact mul_nonneg (by norm_num) h.deriv_nonneg

theorem mass_pos : 0 < mass := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope step (by norm_num : (1 : ℝ) < 2)
    smooth_step.continuous.continuousOn (smooth_step.differentiable (by simp)).differentiableOn
  have hc : Continuous (fun x : R2 => blob (‖x‖ ^ 2)) :=
    smooth_blob.continuous.comp (by fun_prop)
  apply integral_pos_of_integrable_nonneg_nonzero (x := Real.sqrt t • unitVec 0) hc
  · apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (blob_hi (by nlinarith))
  · exact fun _ => blob_nonneg _
  · rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (zero_le_one.trans ht.1.le), blob, he, step_hi le_rfl, step_lo le_rfl]
    norm_num

/-- Window two scales: exactly zero outside; gradient pure log on middle annulus. -/
def window (a r R t : ℝ) :=
  a * (primitive (t / r ^ 2) - primitive (t / R ^ 2) + (Real.log R - Real.log r))

def window' (a r R t : ℝ) :=
  a * (slope (t / r ^ 2) / r ^ 2 - slope (t / R ^ 2) / R ^ 2)

def window'' (a r R t : ℝ) :=
  a * (deriv slope (t / r ^ 2) / r ^ 2 / r ^ 2 - deriv slope (t / R ^ 2) / R ^ 2 / R ^ 2)

theorem deriv_window (a r R t) :
    HasDerivAt (window a r R) (window' a r R t) t := by
  have h (p : ℝ) : HasDerivAt (fun t => primitive (t / p)) (slope (t / p) / p) t := by
    simpa only [← mul_div_assoc, mul_one] using!
      (deriv_primitive _).comp t ((hasDerivAt_id t).div_const p)
  exact (((h _).sub (h _)).add_const _).const_mul _

theorem deriv_window' (a r R t) :
    HasDerivAt (window' a r R) (window'' a r R t) t := by
  have h (p : ℝ) : HasDerivAt (fun t => slope (t / p)) (deriv slope (t / p) / p) t := by
    simpa only [← mul_div_assoc, mul_one] using! (smooth_slope.differentiable
      (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).div_const p)
  exact (((h _).div_const _).sub ((h _).div_const _)).const_mul _

theorem window_trace (a r R t) :
    -(4 * (window'' a r R t * t + window' a r R t)) =
      a * (blob (t / r ^ 2) / r ^ 2 - blob (t / R ^ 2) / R ^ 2) := by
  unfold window'' window' blob
  linear_combination -4 * a / r ^ 2 * slope_deriv (t / r ^ 2) +
    4 * a / R ^ 2 * slope_deriv (t / R ^ 2)

variable {r R t : ℝ}

theorem window_hi (a) (hr : 0 < r) (hR : 0 < R)
    (hl : 2 * r ^ 2 ≤ t) (hh : 2 * R ^ 2 ≤ t) : window a r R t = 0 := by
  have ht : 0 < t := (by positivity : 0 < 2 * r ^ 2).trans_le hl
  unfold window
  rw [primitive_hi ((le_div_iff₀ (by positivity)).mpr hl),
    primitive_hi ((le_div_iff₀ (by positivity)).mpr hh),
    Real.log_div ht.ne' (by positivity), Real.log_pow,
    Real.log_div ht.ne' (by positivity), Real.log_pow]
  ring

theorem window_mid (a) (hr : 0 < r) (hR : 0 < R)
    (hl : 2 * r ^ 2 ≤ t) (hh : t ≤ R ^ 2) : window' a r R t = -a / (2 * t) := by
  unfold window' slope
  rw [step_hi ((le_div_iff₀ (by positivity)).mpr hl),
    step_lo ((div_le_one (by positivity)).mpr hh)]
  have ht : 0 < t := (by positivity : 0 < 2 * r ^ 2).trans_le hl
  field_simp
  simp

end LogProfile

open LogProfile

/-- The two rows of the inverse normalized frame used by horizontal derivatives. -/
abbrev Pair := R3 × R3

namespace Pair

variable (p : Pair)

def a := dot p.1 p.1
def b := dot p.1 p.2
def c := dot p.2 p.2
/-- Gram determinant. `C` and `S` below are the adjugate and its quadratic form. -/
def D := p.a * p.c - p.b ^ 2
def C (x : R2) : R2 := !₂[p.c * x 0 - p.b * x 1, p.a * x 1 - p.b * x 0]
def S (x : R2) := dot x (p.C x)
def coeff := (mass * Real.sqrt p.D)⁻¹
def green (r R : ℝ) (x : R2) := window p.coeff r R (p.S x)
def bump (r : ℝ) (x : R2) := p.D * p.coeff * (blob (p.S x / r ^ 2) / r ^ 2)

/-- Anisotropic Laplacian for our straight-column model. -/
def traceOp (f : R2 → ℝ) (x : R2) :=
  p.a * partialDeriv 0 (partialDeriv 0 f) x + p.b * partialDeriv 0 (partialDeriv 1 f) x +
  p.b * partialDeriv 1 (partialDeriv 0 f) x + p.c * partialDeriv 1 (partialDeriv 1 f) x

def Clin : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap {
  toFun := p.C
  map_add' := by intro x y; ext i; fin_cases i <;> simp [C] <;> ring
  map_smul' := by intro c x; ext i; fin_cases i <;> simp [C] <;> ring
}

theorem C_symm (x y) : dot x (p.C y) = dot y (p.C x) := by
  simp [dot, Fin.sum_univ_two, C]; ring

theorem derivS (x) : HasFDerivAt p.S ((2 : ℝ) • dotCLM ℝ (p.C x)) x := by
  apply ((dotCLM ℝ).hasFDerivAt_of_bilinear (hasFDerivAt_id x)
    p.Clin.hasFDerivAt).congr_fderiv
  ext y
  change dot x (p.C y) + dot y (p.C x) = 2 * dot (p.C x) y
  rw [p.C_symm, dot_comm (p.C x), two_mul]

variable (r R : ℝ)

theorem pd_green (i x) :
    partialDeriv i (p.green r R) x = window' p.coeff r R (p.S x) * (2 * p.C x i) := by
  rw [← dot_unitVec_right]
  exact partialDeriv_eq_of_hasFDerivAt ((deriv_window ..).comp_hasFDerivAt x (p.derivS x)) i

theorem pd2_green (i j x) :
    partialDeriv i (partialDeriv j (p.green r R)) x =
      window' p.coeff r R (p.S x) * (2 * p.C (unitVec i) j) +
      (2 * p.C x j) * (window'' p.coeff r R (p.S x) * (2 * p.C x i)) := by
  rw [funext (p.pd_green r R j), ← dot_unitVec_right (p.C x) i]
  let l : R2 →L[ℝ] ℝ := (2 : ℝ) • ((EuclideanSpace.proj j).comp p.Clin)
  exact partialDeriv_eq_of_hasFDerivAt
    (((deriv_window' ..).comp_hasFDerivAt x (p.derivS x)).mul l.hasFDerivAt) i

/-- Windowed Green gives difference of two bumps (both mass one for positive determinant
and radii). -/
theorem trace_green (x) :
    -(p.traceOp (p.green r R) x) = p.bump r x - p.bump R x := by
  have h : p.traceOp (p.green r R) x = p.D *
      (4 * (window'' p.coeff r R (p.S x) * p.S x + window' p.coeff r R (p.S x))) := by
    simp only [traceOp, pd2_green]
    generalize window'' .. = u, window' .. = v
    simp [S, dot, Fin.sum_univ_two, C, D]
    ring
  rw [h, ← mul_neg, window_trace]
  unfold bump
  ring

theorem D_eq : p.D = ‖cross p.1 p.2‖ ^ 2 := by
  rw [← dot_self, dot_cross_cross, dot_comm p.2 p.1, ← sq]
  rfl

theorem c_pos (h : 0 < p.D) : 0 < p.c := by
  have ha : 0 ≤ p.a := by rw [a, dot_self]; positivity
  exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt (sub_pos.mp h)) ha

/-- Cholesky, for normalizing the mollifier. -/
def root : R2 →ₗ[ℝ] R2 := Matrix.toLpLin 2 2
  !![Real.sqrt p.c, -p.b / Real.sqrt p.c; 0, Real.sqrt p.D / Real.sqrt p.c]

theorem root_det (h : 0 < p.D) : LinearMap.det p.root = Real.sqrt p.D := by
  rw [root, LinearMap.det_toLpLin, Matrix.det_fin_two]
  simp
  have := p.c_pos h
  field_simp

theorem root_norm (h : 0 < p.D) (x) : ‖p.root x‖ ^ 2 = p.S x := by
  rw [← dot_self]
  simp [dot, Fin.sum_univ_two, root, Matrix.toLpLin_apply, dotProduct, S, C]
  have := p.c_pos h
  field_simp
  rw [Real.sq_sqrt this.le, Real.sq_sqrt h.le]
  unfold D
  ring

theorem integral_bump (h : 0 < p.D) (hr : 0 < r) :
    ∫ x, p.bump r x = 1 := by
  let L := r⁻¹ • p.root
  have hd : LinearMap.det L = r⁻¹ ^ 2 * Real.sqrt p.D := by
    simp [L, LinearMap.det_smul, p.root_det h, R2, V]
  have hd' : 0 < LinearMap.det L := hd.symm ▸ mul_pos (by positivity) (by positivity)
  have hc : Continuous (fun x : R2 => blob (‖x‖ ^ 2)) :=
    smooth_blob.continuous.comp (by fun_prop)
  have hx (x) : p.S x / r ^ 2 = ‖L x‖ ^ 2 := by
    rw [show L x = r⁻¹ • p.root x from rfl, norm_smul, mul_pow,
      p.root_norm h, Real.norm_eq_abs, sq_abs, inv_pow]
    ring
  simp_rw [bump, hx]
  rw [integral_const_mul, integral_div, ← integral_map
    L.continuous_of_finiteDimensional.aemeasurable hc.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd'.ne',
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hd'), smul_eq_mul, hd]
  unfold coeff
  change _ * ((_ * mass) / _) = _
  have := mass_pos
  field_simp
  exact (Real.sq_sqrt h.le).symm

theorem bump_nonneg (h : 0 < p.D) (x) : 0 ≤ p.bump r x :=
  mul_nonneg (mul_nonneg h.le (inv_nonneg.mpr <|
    mul_nonneg mass_pos.le (Real.sqrt_nonneg _)))
    (div_nonneg (blob_nonneg _) (sq_nonneg _))

theorem integrable_bump (h : 0 < p.D) (hr : 0 < r) : Integrable (p.bump r) := by
  by_contra hb
  exact zero_ne_one ((integral_undef hb).symm.trans (p.integral_bump r h hr))

theorem support_bump (hr : 0 < r) {x} (hx : p.bump r x ≠ 0) :
    p.S x ≤ 2 * r ^ 2 := by
  by_contra! h
  apply hx
  simp [bump, blob_hi ((lt_div_iff₀ (by positivity)).mpr h)]

theorem support_green (hr : 0 < r) (hR : r ≤ R) {x} (hx : p.green r R x ≠ 0) :
    p.S x < 2 * R ^ 2 := by
  by_contra! h
  exact hx (window_hi _ hr (hr.trans_le hR) ((by gcongr : _ ≤ 2 * R ^ 2).trans h) h)

theorem pd_green_mid (hr : 0 < r) (hR : 0 < R) {x}
    (hl : 2 * r ^ 2 ≤ p.S x) (hh : p.S x ≤ R ^ 2) (i) :
    partialDeriv i (p.green r R) x = -p.coeff * (p.C x i / p.S x) := by
  rw [pd_green, window_mid _ hr hR hl hh]
  ring

theorem D_mem (x) : p.D * ‖x‖ ^ 2 ≤ (p.a + p.c) * p.S x := by
  rw [← sub_nonneg]
  apply (sq_nonneg ‖p.C x‖).trans_eq
  rw [← dot_self, ← dot_self]
  simp [D, S, C, dot, Fin.sum_univ_two]
  ring

theorem tr_pos (h : 0 < p.D) : 0 < p.a + p.c := by
  have : 0 ≤ p.a := by rw [a, dot_self]; positivity
  exact add_pos_of_nonneg_of_pos this (p.c_pos h)

theorem S_pos (h : 0 < p.D) {x} (hx : x ≠ 0) : 0 < p.S x :=
  pos_of_mul_pos_right ((mul_pos h (by positivity)).trans_le (p.D_mem x)) (p.tr_pos h).le

theorem compact_green (hr : 0 < r) (hR : r ≤ R) (h : 0 < p.D) :
    HasCompactSupport (p.green r R) := by
  let L := (p.a + p.c) * (2 * R ^ 2) / p.D
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt L))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  unfold L
  rw [le_div_iff₀ h, mul_comm _ p.D]
  exact (p.D_mem x).trans (mul_le_mul_of_nonneg_left
    (p.support_green r R hr hR hx).le (p.tr_pos h).le)

theorem smooth_a : ContDiff ℝ ∞ a :=
  contDiff_dot contDiff_fst contDiff_fst

theorem smooth_b : ContDiff ℝ ∞ b :=
  contDiff_dot contDiff_fst contDiff_snd

theorem smooth_c : ContDiff ℝ ∞ c :=
  contDiff_dot contDiff_snd contDiff_snd

theorem smooth_D : ContDiff ℝ ∞ D :=
  (smooth_a.mul smooth_c).sub (smooth_b.pow 2)

theorem smooth_C : ContDiff ℝ ∞ (fun z : Pair × R2 => z.1.C z.2) := by
  rw [contDiff_piLp]
  let x (i : Fin 2) : ContDiff ℝ ∞ (fun z : Pair × R2 => z.2 i) :=
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  intro i
  fin_cases i
  · exact ((smooth_c.comp contDiff_fst).mul (x 0)).sub
      ((smooth_b.comp contDiff_fst).mul (x 1))
  · exact ((smooth_a.comp contDiff_fst).mul (x 1)).sub
      ((smooth_b.comp contDiff_fst).mul (x 0))

theorem smooth_S : ContDiff ℝ ∞ (fun z : Pair × R2 => z.1.S z.2) :=
  contDiff_dot contDiff_snd smooth_C

theorem smooth_coeff (h : 0 < p.D) : ContDiffAt ℝ ∞ coeff p :=
  (contDiffAt_const.mul (smooth_D.contDiffAt.sqrt h.ne')).inv
    (mul_pos mass_pos (Real.sqrt_pos.mpr h)).ne'

theorem smooth_joint_green (z : Pair × R2) (h : 0 < z.1.D) :
    ContDiffAt ℝ ∞ (fun w : Pair × R2 => w.1.green r R w.2) z :=
  ((z.1.smooth_coeff h).comp z contDiffAt_fst).mul
    (((smooth_primitive.comp (smooth_S.div_const (r ^ 2))).contDiffAt.sub
      (smooth_primitive.comp (smooth_S.div_const (R ^ 2))).contDiffAt).add contDiffAt_const)

theorem smooth_green (h : 0 < p.D) : ContDiff ℝ ∞ (p.green r R) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (smooth_joint_green r R (p, x) h).comp x (contDiffAt_const.prodMk contDiffAt_id)

end Pair

end VorticityPreparation.Quadratic

end

end OAI.MathematicalPhysics.NavierStokes
