module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05


namespace Select
variable {E : Type*} [NormedAddCommGroup E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite exponential moment. -/
def ExpMoment (μ : Measure Ω) (X : Ω → E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Integrable (fun ω => Real.exp (t * ‖X ω‖)) μ

lemma ExpMoment.of_moments {X : Ω → E} {A C : ℝ}
    (ha : 0 ≤ A) (hc : 0 < C)
    (hint : ∀ n : ℕ, Integrable (fun ω => ‖X ω‖ ^ n) μ)
    (hb : ∀ᶠ n : ℕ in atTop, (∫ ω, ‖X ω‖ ^ n ∂μ) ≤ A * (C * n) ^ n) :
    ExpMoment μ X := by
  let t := (1/2) / (C * Real.exp 1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, ?_⟩
  let f (n : ℕ) (ω : Ω) := (t * ‖X ω‖)^n / (n.factorial : ℝ)
  have hi (n : ℕ) : Integrable (f n) μ := by
    unfold f
    simp_rw [mul_pow]
    exact ((hint n).const_mul _).div_const _
  have hn n ω : 0 ≤ f n ω := by unfold f; positivity
  have hpos n : 0 ≤ ∫ ω, f n ω ∂μ := integral_nonneg (hn n)
  have hs : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    have hg : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply (hg.mul_left A).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hb] with n hb
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos n)]
    unfold f
    simp_rw [mul_pow]
    rw [integral_div, integral_const_mul]
    calc
      _ ≤ t ^ n * (A * (C * n) ^ n) / n.factorial := by gcongr
      _ = A * (t * C)^n * ((n:ℝ)^n / n.factorial) := by ring
      _ ≤ A * (t * C)^n * Real.exp n :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
            (by positivity)
      _ = _ := by
        have eq : t * C * Real.exp 1 = 1 / 2 := by
          unfold t; field_simp
        rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one],
          mul_assoc, ← mul_pow, eq]
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (t * ‖X ω‖)) = ∑' n, ENNReal.ofReal (f n ω) := by
    have he : HasSum (fun n => f n ω) (Real.exp (t * ‖X ω‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hn n ω) he.summable]
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Real.exp_nonneg _)).2 ?_⟩
  · have hm : AEStronglyMeasurable (fun ω => ‖X ω‖) μ := by
      simpa only [pow_one] using (hint 1).1
    exact (hm.aemeasurable.const_mul t).exp.aestronglyMeasurable
  simp_rw [he]
  rw [lintegral_tsum fun n => (hi n).aemeasurable.ennreal_ofReal]
  simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))]
  rw [← ENNReal.ofReal_tsum_of_nonneg hpos hs]
  exact ENNReal.ofReal_lt_top

lemma ExpMoment.clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E]
    {X : Ω → E} (h : ExpMoment μ X) (hm : AEStronglyMeasurable X μ) (T : E →L[ℝ] F) :
    ExpMoment μ (fun ω => T (X ω)) := by
  obtain ⟨t, ht, hi⟩ := h
  refine ⟨t / (‖T‖ + 1), by positivity, hi.mono' ?_ (.of_forall fun ω => ?_)⟩
  · exact (by fun_prop : Continuous (fun x => Real.exp (t / (‖T‖ + 1) * ‖T x‖)))
      |>.comp_aestronglyMeasurable hm
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    mul_assoc, mul_comm ‖X ω‖, add_mul]
  exact mul_le_mul_of_nonneg_left
    ((T.le_opNorm _).trans (le_add_of_nonneg_right (by positivity))) ht.le

open Complex (I)

/-- Characteristic function on affine lines. -/
lemma ExpMoment.analytic {X Y : Ω → ℝ} (h : ExpMoment μ Y)
    (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => ∫ ω, Complex.exp (↑(X ω + t * Y ω) * I) ∂μ) t := by
  obtain ⟨r, hr, hi⟩ := h
  let S := {z : ℂ | |z.im| < r/2}
  let F (z : ℂ) (ω : Ω) := Complex.exp ((X ω + z * Y ω) * I)
  let G (z : ℂ) := ∫ ω, F z ω ∂μ
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  suffices hd : DifferentiableOn ℂ G S by
    have ha : AnalyticAt ℝ G (Complex.ofRealCLM t) := AnalyticAt.restrictScalars
      (hd.analyticAt (hS.mem_nhds (by simpa [S] using half_pos hr)))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_add,
      Complex.ofReal_mul, G, F] using ha.comp (Complex.ofRealCLM.analyticAt _)
  have hb z ω (hz : z ∈ S) : ‖F z ω‖ ≤ Real.exp (r/2 * ‖Y ω‖) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp
    exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact hz.le)
  have hm z : AEStronglyMeasurable (F z) μ := by unfold F; fun_prop
  intro z hz
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z ω => F z ω * (Y ω * I))
    (hS.mem_nhds hz) (.of_forall hm) ?_ ?_ ?_ (hi.div_const (r/2))
    ?_).2.differentiableAt.differentiableWithinAt
  · refine hi.mono' (hm z) (.of_forall fun ω => (hb z ω hz).trans ?_)
    gcongr; exact half_le_self hr.le
  · exact (hm z).mul (by fun_prop)
  · refine .of_forall fun ω w hw => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      le_div_iff₀ (half_pos hr), mul_assoc, mul_comm ‖Y ω‖]
    refine (mul_le_mul (hb w ω hw)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine .of_forall fun ω w _ => ?_
    simpa only [one_mul] using
      ((((hasDerivAt_id' w).mul_const (Y ω : ℂ)).const_add _).mul_const I).cexp

end Select
end OAI.NumberTheory.BSD.C05
