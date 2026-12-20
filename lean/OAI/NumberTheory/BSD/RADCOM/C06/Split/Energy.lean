module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecificLimits.Normed

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Filter MeasureTheory TopologicalSpace
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

private def test (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (n : ℕ) : C(X, ℝ) := denseSeq C(X, ℝ) n

private def coeff (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ‖test X n‖ ^ 2)

private def eval (n : ℕ) (p : ProbabilityMeasure X) : ℝ :=
  ∫ x, test X n x ∂p

private def term (n : ℕ) (p : ProbabilityMeasure X) : ℝ :=
  coeff X n * eval n p ^ 2

/-- Bounded strictly convex energy. -/
public def energy (p : ProbabilityMeasure X) : ℝ := ∑' n, term n p

omit [MetrizableSpace X] [BorelSpace X] in
private theorem norm_int_le (p : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ‖∫ x, f x ∂p‖ ≤ ‖f‖ := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (p : Measure X)) (Eventually.of_forall f.norm_coe_le_norm)

omit [MetrizableSpace X] in
private theorem cmInt (f : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem coeff_pos (n : ℕ) : 0 < coeff X n := by unfold coeff; positivity

omit [BorelSpace X] in
private theorem term_nonneg (n : ℕ) (p : ProbabilityMeasure X) : 0 ≤ term n p :=
  mul_nonneg (coeff_pos n).le (sq_nonneg _)

omit [BorelSpace X] in
private theorem term_bound (n : ℕ) (p : ProbabilityMeasure X) :
    term n p ≤ (1 / 2) ^ n := by
  have h : ‖eval n p‖ ≤ ‖test X n‖ := norm_int_le _ _
  unfold term coeff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs]
  exact le_add_of_nonneg_of_le (by norm_num) (pow_le_pow_left₀ (abs_nonneg _) h 2)

omit [BorelSpace X] in
private theorem term_summable (p : ProbabilityMeasure X) : Summable (term · p) :=
  Summable.of_nonneg_of_le (fun n => term_nonneg n p) (fun n => term_bound n p)
    summable_geometric_two

omit [BorelSpace X] in
public theorem energy_nonneg (p : ProbabilityMeasure X) : 0 ≤ energy p :=
  tsum_nonneg fun n => term_nonneg n p

omit [BorelSpace X] in
public theorem energy_le_two (p : ProbabilityMeasure X) : energy p ≤ 2 :=
  ((term_summable p).tsum_le_tsum (fun n => term_bound n p) summable_geometric_two).trans
    tsum_geometric_two.le

public theorem continuous_energy : Continuous (energy (X := X)) := by
  refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n p => ?_)
  · exact continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap _).pow _)
  · rw [Real.norm_of_nonneg (term_nonneg _ _)]
    exact term_bound _ _

omit [MetrizableSpace X] in
private theorem continuous_test (p : ProbabilityMeasure X) :
    Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂p) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (cmInt _ _) (cmInt _ _)]
  exact norm_int_le p (f - g)

private theorem eq_of_test (p q : ProbabilityMeasure X) (h : ∀ n, eval n p = eval n q) :
    p = q := by
  have eq := (denseRange_denseSeq C(X, ℝ)).equalizer (continuous_test p) (continuous_test q)
    (funext h)
  have hlim : Tendsto (fun _ : Unit => p) (pure ()) (𝓝 q) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    exact (congrArg (@nhds ℝ _) (congrFun eq f.toContinuousMap)) ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

variable [Nonempty X]

private def term' (μ : FiniteMeasure X) (n : ℕ) : ℝ :=
  μ.mass * term n μ.normalize

omit [BorelSpace X] in
private theorem term'_hasSum (μ : FiniteMeasure X) :
    HasSum (term' μ) (μ.mass * energy μ.normalize) :=
  (term_summable μ.normalize).hasSum.mul_left _

omit [BorelSpace X] in
private theorem mass_eval (μ : FiniteMeasure X) (n : ℕ) :
    (μ.mass : ℝ) * eval n μ.normalize = ∫ x, test X n x ∂μ := by
  conv_rhs => rw [μ.self_eq_mass_smul_normalize]
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

private theorem variance {a b x y z c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : (a+b) * z = a * x + b * y) :
    (a+b) * (c*z^2) ≤ a*(c*x^2) + b*(c*y^2) ∧
    (a*(c*x^2) + b*(c*y^2) ≤ (a+b) * (c*z^2) → 0 < a → x = z) := by
  have e : a*(c*x^2) + b*(c*y^2) - (a+b) * (c*z^2) =
      c * (a * (x-z)^2 + b * (y-z)^2) := by
    linear_combination -2*c*z*h
  constructor
  · rw [← sub_nonneg, e]
    positivity
  intro hle ha'
  rw [← sub_nonpos, e] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (by have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); positivity)

private theorem term_add (μ ν : FiniteMeasure X) (n : ℕ) :
    term' (μ+ν) n ≤ term' μ n + term' ν n ∧
    (term' μ n + term' ν n ≤ term' (μ+ν) n → 0 < (μ.mass : ℝ) →
      eval n μ.normalize = eval n (μ+ν).normalize) := by
  have he : ((μ+ν).mass : ℝ) = μ.mass + (ν.mass : ℝ) := by
    change (((μ+ν : FiniteMeasure X) : Measure X)).real _ = _
    rw [FiniteMeasure.toMeasure_add, measureReal_add_apply]; rfl
  unfold term'
  rw [he]
  apply variance (by positivity) (by positivity) (coeff_pos n)
  rw [← he, mass_eval, mass_eval, mass_eval, FiniteMeasure.toMeasure_add,
    integral_add_measure (cmInt _ _) (cmInt _ _)]

public theorem energy_add_le (μ ν : FiniteMeasure X) :
    (μ+ν).mass * energy (μ+ν).normalize ≤
      μ.mass * energy μ.normalize + ν.mass * energy ν.normalize :=
  hasSum_le (fun n => (term_add μ ν n).1) (term'_hasSum _)
    ((term'_hasSum μ).add (term'_hasSum ν))

public theorem normalize_eq_of_le_energy_add (μ ν : FiniteMeasure X)
    (h : μ.mass * energy μ.normalize + ν.mass * energy ν.normalize ≤
      (μ+ν).mass * energy (μ+ν).normalize)
    (hμ : 0 < (μ.mass : ℝ)) :
    μ.normalize = (μ+ν).normalize := by
  refine eq_of_test _ _ (fun n => (term_add μ ν n).2 ?_ hμ)
  by_contra! hlt
  exact not_lt_of_ge h (hasSum_lt (fun n => (term_add μ ν n).1) hlt (term'_hasSum _)
    ((term'_hasSum μ).add (term'_hasSum ν)))

end
end OAI.NumberTheory.BSD.RADCOM.Split
