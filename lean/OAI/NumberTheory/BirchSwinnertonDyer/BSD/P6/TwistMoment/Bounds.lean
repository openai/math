module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Height
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounds and transforms

Dominated holomorphic summation and integration using the same log
bounds. Mellin of the weight g.

In logarithmic coordinates, `g_mellin` identifies the transform with
Γ(1 + z) for Re z > −1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory

/-! ## Uniform estimates for sums and integrals -/

variable {α : Type*} {c : α → ℝ}

lemma Pays.countable (hc : Pays c) : Countable α :=
  Set.countable_univ_iff.mp (hc.exp.countable_support.mono
    (fun _ _ => Real.exp_ne_zero _))

lemma Pays.cont {X : Type*} [TopologicalSpace X] {f : α → X → ℂ} {x : X} (hc : Pays c)
    (hf : ∀ᶠ y in 𝓝 x, ∀ i, ContinuousAt (f i) y ∧ Tab (f i y) (c i)) :
    ContinuousAt (fun y => ∑' i, f i y) x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hf
  exact (continuousOn_tsum
    (fun i _ hy => (hU hy i).1.continuousWithinAt)
    hc.exp (fun i _ hy => (hU hy i).2)).continuousAt (ho.mem_nhds hx)

lemma Pays.diff {f : α → ℂ → ℂ} {z : ℂ} (hc : Pays c)
    (hf : ∀ᶠ y in 𝓝 z, ∀ i, DifferentiableAt ℂ (f i) y ∧ Tab (f i y) (c i)) :
    DifferentiableAt ℂ (fun y => ∑' i, f i y) z := by
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hf
  exact (Complex.differentiableOn_tsum_of_summable_norm hc.exp
    (fun i _ hy => (hU hy i).1.differentiableWithinAt)
    ho (fun i _ hy => (hU hy i).2)).differentiableAt (ho.mem_nhds hz)

variable {p : ℝ}

lemma tail_integral (hp : 0 < p) :
    ∫ x : ℝ, rexp (-p * |x|) = 2 / p := by
  rw [integral_comp_abs (f := fun x => rexp (-p*x)), integral_exp_mul_Ioi (by linarith)]
  simp; ring

lemma tail_integrable (hp : 0 < p) :
    Integrable (fun x : ℝ => rexp (-p * |x|)) := by
  by_contra h
  have := integral_undef h
  rw [tail_integral hp] at this
  exact (show 2 / p ≠ 0 by positivity) this

lemma tail_cost (hp : 0 < p) (C : ℝ) :
    Integrable (fun x : ℝ => rexp (C - p * |x|)) := by
  simp only [sub_eq_add_neg, ← neg_mul, Real.exp_add]
  exact (tail_integrable hp).const_mul _

lemma tab_integrable (hp : 0 < p) (C : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ x, Tab (f x) (C - p * |x|)) :
    Integrable f :=
  (tail_cost hp C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

lemma tab_integral (hp : 0 < p) (C : ℝ) {f : ℝ → ℂ}
    (hb : ∀ x, Tab (f x) (C - p * |x|)) :
    Tab (∫ x, f x) (2/p + C) := by
  refine tab_of_mul ((norm_integral_le_of_norm_le (tail_cost hp C)
    (Eventually.of_forall hb)).trans ?_)
  simp only [sub_eq_add_neg, ← neg_mul, Real.exp_add, integral_const_mul, tail_integral hp]
  exact (mul_comm ..).le

lemma Pays.integral (hc : Pays c) (hp : 0 < p) {f : α → ℝ → ℂ}
    (hf : ∀ i, Continuous (f i))
    (hb : ∀ i x, Tab (f i x) (c i - p * |x|)) :
    HasSum (fun i => ∫ x, f i x) (∫ x, ∑' i, f i x) := by
  let := hc.countable
  refine hasSum_integral_of_dominated_convergence (fun i x => rexp (c i) * rexp (-p*|x|))
    (fun i => (hf i).aestronglyMeasurable) ?_ (Eventually.of_forall fun _ => hc.exp.mul_right _)
    ?_ (Eventually.of_forall fun x => (hc.summable (fun i =>
      (hb i x).mono (sub_le_self _ (by positivity)))).hasSum)
  · intro i
    refine Eventually.of_forall fun x => ?_
    rw [← Real.exp_add, neg_mul]
    exact hb i x
  · simp only [tsum_mul_right]
    exact (tail_integrable hp).const_mul _

variable {z : ℂ} {F : ℂ → ℝ → ℂ}

/-- Holomorphic dominated integration, using Cauchy to dominate the derivative. -/
lemma integral_deriv {g : ℝ → ℝ} (hg : Integrable g)
    (hf : ∀ᶠ w in 𝓝 z, Continuous (F w) ∧
      ∀ x, DifferentiableAt ℂ (fun u => F u x) w ∧ ‖F w x‖ ≤ g x) :
    HasDerivAt (fun w => ∫ x, F w x) (∫ x, deriv (fun w => F w x) z) z := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  have hs := half_pos hr
  have h₀ := hf.self_of_nhds
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w x => deriv (fun u => F u x) w) (Metric.ball_mem_nhds z hs)
    (hf.mono fun _ hw => hw.1.aestronglyMeasurable)
    (hg.mono' h₀.1.aestronglyMeasurable (Eventually.of_forall fun x => (h₀.2 x).2))
    ?_ ?_ (hg.div_const (r/2)) ?_).2
  · obtain ⟨u, hu, cu⟩ := exists_seq_forall_of_frequently
      (show ∃ᶠ w in 𝓝[≠] z, Continuous (F w) from
        ((hf.mono fun _ hw => hw.1).filter_mono nhdsWithin_le_nhds).frequently)
    refine (measurable_of_tendsto_metrizable (f := fun n x => slope (fun w => F w x) z (u n))
      ?_ ?_).aestronglyMeasurable
    · intro n
      simp only [slope_def_field]
      exact ((cu n).sub h₀.1).measurable.div_const _
    · exact tendsto_pi_nhds.mpr fun x => (h₀.2 x).1.hasDerivAt.tendsto_slope.comp hu
  · refine Eventually.of_forall fun x w hw => ?_
    have sub : Metric.closedBall w (r/2) ⊆ Metric.ball z r :=
      Metric.closedBall_subset_ball' (by rw [Metric.mem_ball] at hw; linarith)
    have hd : DifferentiableOn ℂ (fun u => F u x) (Metric.ball z r) :=
      fun u hu => ((h hu).2 x).1.differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs (hd.diffContOnCl_ball sub)
      fun _ hu => ((h (sub (Metric.sphere_subset_closedBall hu))).2 x).2
  · exact Eventually.of_forall fun x _ hw =>
      ((h (Metric.ball_subset_ball (half_le_self hr.le) hw)).2 x).1.hasDerivAt

lemma integral_diff (hp : 0 < p) (C : ℝ)
    (hf : ∀ᶠ w in 𝓝 z, Continuous (F w) ∧
      ∀ x, DifferentiableAt ℂ (fun u => F u x) w ∧ Tab (F w x) (C - p * |x|)) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x) z :=
  (integral_deriv (tail_cost hp C) hf).differentiableAt

/-! ## Exponential weights -/

lemma lose_exp (p : ℝ) (hp : 0 ≤ p) (x : ℝ) : p * x - rexp x ≤ p^2 := by
  have h := mul_le_mul_of_nonneg_left (le_fee (x/2)) hp
  have he : rexp x = (rexp (x/2))^2 := by rw [sq, ← Real.exp_add, add_halves]
  nlinarith [sq_nonneg (rexp (x/2) - p)]

/-- Smooth weight t exp(-t), in additive coordinates. -/
def g (x : ℝ) : ℂ := cexp (x - rexp x)

@[fun_prop] lemma continuous_g : Continuous g := by unfold g; fun_prop

lemma g_tab (p : ℝ) (hp : -1 ≤ p) (x : ℝ) :
    Tab (g x) ((1+p)^2 - p * x) := by
  refine (tab_exp _).mono ?_
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  linarith [lose_exp (1+p) (by linarith) x]

lemma on_log (f : ℝ → ℂ) :
    ∫ t in Set.Ioi 0, f t = ∫ x : ℝ, cexp x * f (rexp x) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [Set.image_univ, Real.range_exp, setIntegral_univ,
    abs_of_pos (Real.exp_pos _), Complex.real_smul, Complex.ofReal_exp] using h

lemma g_mellin (hz : -1 < z.re) :
    ∫ x, g x * cexp (z * x) = Complex.Gamma (1+z) := by
  rw [Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral, on_log]
  congr 1
  ext1 x
  rw [g, add_sub_cancel_left, Complex.cpow_def_of_ne_zero (by simp),
    ← Complex.ofReal_log (by positivity), Real.log_exp]
  push_cast
  simp only [← Complex.exp_add]
  ring_nf

lemma g_shift (hz : -1 < z.re) (a : ℝ) :
    ∫ x, g (a+x) * cexp (z*x) = cexp (-z*a) * Complex.Gamma (1+z) := by
  rw [← g_mellin hz, ← integral_add_left_eq_self (fun x => g x * cexp (z*x)) a,
    ← integral_const_mul]
  congr 1
  ext1 x
  rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_add]
  ring_nf

lemma eventually_re {x : ℝ} (hx : x < z.re) : ∀ᶠ w in 𝓝 z, x < w.re :=
  Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
