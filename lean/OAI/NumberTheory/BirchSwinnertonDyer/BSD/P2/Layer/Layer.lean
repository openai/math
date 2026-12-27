module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating scores by layers

Elementary formulas for first moments of a finite measure and integrals of products.
We use inclusive upper tails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer

open MeasureTheory Set

/-- Difference of two lower rays carrying weight c. -/
def step (a b c t : ℝ) : ℝ :=
  (if t ≤ b then c else 0) - if t ≤ a then c else 0

theorem step_eq_of_le {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    step a b c = (Ioc a b).indicator (fun _ => c) := by
  ext t
  simp only [step, indicator_apply, mem_Ioc]
  split_ifs <;> grind

theorem step_swap (a b c : ℝ) : step a b c = step b a (-c) := by
  ext t
  simp only [step]
  split_ifs <;> abel

private theorem step_int (a b c : ℝ) :
    Integrable (step a b c) ∧
    (∫ t, step a b c t) = c * (b - a) ∧
    (∫ t, ‖step a b c t‖) = ‖c * (b - a)‖ := by
  wlog h : a ≤ b generalizing a b c
  · rw [step_swap, show c * (b-a) = (-c) * (a-b) by ring]
    exact this _ _ _ (le_of_not_ge h)
  rw [step_eq_of_le h, integrable_indicator_iff measurableSet_Ioc]
  refine ⟨integrableOn_const (by simp), ?_, ?_⟩
  · rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · simp only [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm, norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr h)]

theorem integrable_step (a b c : ℝ) : Integrable (step a b c) := (step_int ..).1
theorem integral_step (a b c : ℝ) : (∫ t, step a b c t) = c * (b - a) :=
  (step_int ..).2.1
theorem integral_norm_step (a b c : ℝ) : (∫ t, ‖step a b c t‖) = ‖c * (b - a)‖ :=
  (step_int ..).2.2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integrable_uncurry_step {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hi : Integrable (fun x => c x * (b x - a x)) μ) :
    Integrable (Function.uncurry (fun x => step (a x) (b x) (c x))) (μ.prod volume) := by
  refine (integrable_prod_iff ?_).mpr ⟨Filter.Eventually.of_forall (fun x =>
    integrable_step (a x) (b x) (c x)), ?_⟩
  · unfold Function.uncurry step
    refine Measurable.aestronglyMeasurable (Measurable.sub ?_ ?_) <;>
      apply Measurable.ite <;> try apply measurableSet_le
    all_goals fun_prop
  · simpa only [Function.uncurry, integral_norm_step] using hi.norm

/-- Pairing with a score by integrating over its thresholds. -/
theorem integral_mul [SFinite μ] {Y W : α → ℝ} (hY : Measurable Y) (hW : Measurable W)
    (hi : Integrable W μ) (hp : Integrable (fun x => W x * Y x) μ) :
    Integrable (fun t => (∫ x in {y | t ≤ Y y}, W x ∂μ) -
      if t ≤ 0 then ∫ x, W x ∂μ else 0) ∧
    (∫ x, W x * Y x ∂μ) =
      ∫ t, ((∫ x in {y | t ≤ Y y}, W x ∂μ) - if t ≤ 0 then ∫ x, W x ∂μ else 0) := by
  have hu := integrable_uncurry_step (μ := μ) (a := fun _ => 0)
    measurable_const hY hW (by simpa)
  have hs (t : ℝ) :
      (∫ x in {y | t ≤ Y y}, W x ∂μ) - (if t ≤ 0 then ∫ x, W x ∂μ else 0) =
      ∫ x, step 0 (Y x) (W x) t ∂μ := by
    have hm : MeasurableSet {y | t ≤ Y y} := measurableSet_le measurable_const hY
    simp only [step, ← integral_indicator hm]
    split
    · rw [← integral_sub (hi.indicator hm) hi]
      simp [indicator_apply]
    · simp [indicator_apply]
  simp_rw [hs]
  exact ⟨hu.integral_prod_right, by rw [← integral_integral_swap hu]; simp [integral_step]⟩

theorem layer_cake (ν : Measure ℝ) [IsFiniteMeasure ν] (hi : Integrable id ν) :
    Integrable (fun t => ν.real (Ici t) - if t ≤ 0 then ν.real univ else 0) ∧
    (∫ x, x ∂ν) = ∫ t, (ν.real (Ici t) - if t ≤ 0 then ν.real univ else 0) := by
  simpa [integral_const, Ici] using
    integral_mul (μ := ν) (W := fun _ => 1) measurable_id measurable_const
      (integrable_const _) (by simpa)

/-- Write the layer integral on a compact interval containing all scores. -/
theorem on_interval (F : ℝ → ℝ) (w : ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ t ≤ a, F t = w) (hb : ∀ t, b < t → F t = 0)
    (hi : Integrable (fun t => F t - if t ≤ 0 then w else 0)) :
    IntervalIntegrable F volume a b ∧
    (∫ t, (F t - if t ≤ 0 then w else 0)) = (∫ t in a..b, F t) + a * w := by
  have hm (t) :
      (Ioc a b).indicator F t = F t - (if t ≤ 0 then w else 0) - step 0 a w t := by
    simp only [indicator_apply, mem_Ioc, step]
    split_ifs <;> grind
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
      ← integrable_indicator_iff measurableSet_Ioc, funext hm]
    exact hi.sub (integrable_step ..)
  · rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
      funext hm, integral_sub hi (integrable_step ..), integral_step]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer
