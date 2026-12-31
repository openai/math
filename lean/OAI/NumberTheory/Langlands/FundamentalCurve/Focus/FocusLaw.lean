module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace

/-!
# Integral lower bound for variable chamber durations

A subobject of a bundle, e.g. a focus image, uses the eval length
of its face. For a large constant duration D the integral is simply
a degree. For smaller durations, per shortening time unit, one
pays at most the rank of the target bundle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus

open ArithmeticIntersections Arith MeasureTheory

variable {R : Arith} (v : R.Place)

def law : Measure v.Eval :=
  ENNReal.ofReal v.weight • v.law

instance : IsFiniteMeasure (law v) := by
  unfold law
  constructor
  simp

@[simp] theorem law_mass : (law v).real Set.univ = v.weight := by
  simp [law, measureReal_def, ENNReal.toReal_ofReal v.weight_pos.le]

theorem law_len {X : R.C} (h : v.IsLocal X) :
    ∫ e, e.len X ∂law v = R.deg X := by
  rw [law, integral_smul_measure, v.integral_len h, Place.len,
    ENNReal.toReal_ofReal v.weight_pos.le, smul_eq_mul,
    mul_div_cancel₀ _ v.weight_pos.ne']

theorem integrable_len (X : R.C) : Integrable (fun e => e.len X) (law v) :=
  (v.integrable_len X).smul_measure ENNReal.ofReal_ne_top

variable {v} {d : v.Eval → ℝ}

/-- Duration retained for an elementary tail estimate.
Equals d at d≤D/2 and nonpositive for d>D. -/
def retain (d : v.Eval → ℝ) (D : ℝ) (e) := min (d e) (D - d e)

def held (d : v.Eval → ℝ) (D : ℝ) := ∫ e, retain d D e ∂law v

theorem integrable_retain (i : Integrable d (law v)) (D : ℝ) :
    Integrable (retain d D) (law v) :=
  i.inf ((integrable_const D).sub i)

open Filter Topology in
theorem tendsto_held (i : Integrable d (law v)) :
    Tendsto (held d) atTop (𝓝 (∫ e, d e ∂law v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun e => ‖d e‖)
    (.of_forall fun D => (integrable_retain i D).aestronglyMeasurable) ?_ i.norm ?_
  · filter_upwards [eventually_ge_atTop 0] with D hD
    exact .of_forall fun e => by
      rw [retain, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      exact ⟨le_min (neg_abs_le _) (by linarith only [le_abs_self (d e), hD]),
        min_le_of_left_le (le_abs_self _)⟩
  · refine .of_forall fun e => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (d e + d e)] with D hD
    exact (min_eq_left (le_sub_iff_add_le.mpr hD)).symm

variable [RankQuotients.{0}] [R.TraceKit] {A : R.B}

private theorem estimate (e : v.Eval) (U : Sb (R.obj A))
    (hd : 0 ≤ d e) {D : ℝ} (hD : 0 ≤ D) :
    rk (e.face (-D) 0 U) - (D - retain d D e) * R.rank (R.gen A) ≤
      rk (e.face (-(d e)) 0 U) := by
  have fac (t : ℝ) (ht : 0 ≤ t) :
      rk (e.face (-t) 0 U) = R.rank (R.gen A) * t - e.trace U.quot t := by
    refine (e.len_face _ _ U).trans ?_
    rw [width, sub_neg_eq_add, zero_add, max_eq_left ht]; rfl
  have hn := R.rank_nonneg (R.gen A)
  rw [fac D hD]
  rcases le_total (d e) D with hlo | hhi
  · rw [fac _ hd]
    have hle : retain d D e ≤ d e := min_le_left ..
    linarith only [mul_le_mul_of_nonneg_right hle hn, e.trace_mono U.quot hlo]
  · refine le_trans ?_ (RankPP.rk_nonneg _ _)
    have hle : retain d D e ≤ 0 := min_le_of_right_le (by linarith only [hhi])
    have ht := e.trace_mono U.quot hD
    rw [e.trace_of_nonpos _ le_rfl] at ht
    linarith only [mul_le_mul_of_nonneg_right hle hn, ht]

theorem minorant (U : Sb (R.obj A))
    (i : Integrable d (law v)) (hd : ∀ e, 0 ≤ d e) {D : ℝ} (hD : 0 ≤ D) :
    ∃ g, Integrable g (law v) ∧ (∀ e, g e ≤ rk (e.face (-(d e)) 0 U)) ∧
      R.deg ((v.reduce (-D) 0).sub U).obj =
        (v.weight * D - held d D) * R.rank (R.gen A) + ∫ e, g e ∂law v := by
  let S := (v.reduce (-D) 0).sub U
  have hi : Integrable (fun e => D - retain d D e) (law v) := (integrable_const D).sub (integrable_retain i D)
  have hi' := hi.mul_const (R.rank (R.gen A))
  refine ⟨fun e => e.len S.obj - (D - retain d D e) * R.rank (R.gen A),
    (integrable_len v S.obj).sub hi', fun e => ?_, ?_⟩
  · have he : rk (e.face (-D) 0 U) = e.len S.obj := (e.Q (-D) 0).len_app S
    beta_reduce
    rw [← he]
    exact estimate _ _ (hd _) hD
  · beta_reduce
    rw [integral_sub (integrable_len ..) hi',
      law_len v ((v.isLocal_reduce ..).of_monic S.incl_monic), integral_mul_const,
      integral_sub (integrable_const _) (integrable_retain i D), integral_const,
      law_mass, smul_eq_mul, held, add_sub_cancel]

end OAI.NumberTheory.Langlands.FundamentalCurve.Focus
