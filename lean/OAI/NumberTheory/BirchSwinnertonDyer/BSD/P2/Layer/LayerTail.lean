module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second moment via both tails

If all combined put and call prices past zero decrease then so does the second moment.
We quantify this by the loss of first absolute moment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}

/-- For nonnegative r, the sum of prices of a call at r and a put at -r. -/
def tail (μ : Measure α) (X : α → ℝ) (r : ℝ) : ℝ := ∫ x, (|X x| - r)⁺ ∂μ

@[simp] theorem tail_zero : tail μ X 0 = ∫ x, |X x| ∂μ := by
  simp [tail]

theorem triangle_integral {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun r => (x - r)⁺) (Ioi 0) ∧
    (∫ r in Ioi 0, (x - r)⁺) = x ^ 2 / 2 := by
  have h : (Ioi 0).indicator (fun r => (x - r)⁺) =
      (Ioc 0 x).indicator (fun r => x - r) := by
    ext r
    simp only [indicator_apply, mem_Ioi, mem_Ioc, posPart_def]
    split_ifs <;> grind
  rw [← integrable_indicator_iff measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, h,
    integrable_indicator_iff measurableSet_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hx]
  constructor
  · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

variable [IsFiniteMeasure μ]

theorem tail_bounds (h : Integrable X μ) {r : ℝ} (hr : 0 ≤ r) :
    tail μ X 0 - μ.real univ * r ≤ tail μ X r ∧ tail μ X r ≤ tail μ X 0 := by
  rw [tail_zero, tail]
  have hi := (h.abs.sub (integrable_const r)).pos_part
  constructor
  · rw [← smul_eq_mul, ← integral_const, ← integral_sub h.abs (integrable_const _)]
    exact integral_mono (h.abs.sub (integrable_const _)) hi (fun _ => le_max_left ..)
  · exact integral_mono hi h.abs
      (fun _ => max_le (sub_le_self _ hr) (abs_nonneg _))

theorem tail_sq (h : MemLp X 2 μ) :
    IntegrableOn (tail μ X) (Ioi 0) ∧
    (∫ x, X x ^ 2 ∂μ) = 2 * ∫ r in Ioi 0, tail μ X r := by
  have hi : Integrable (Function.uncurry fun x r => (|X x| - r)⁺)
      (μ.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall (fun x => (triangle_integral (abs_nonneg (X x))).1), ?_⟩
      simp_rw [Function.uncurry, Real.norm_of_nonneg (posPart_nonneg _),
        (triangle_integral (abs_nonneg _)).2, sq_abs]
      exact h.integrable_sq.div_const _
    · change AEStronglyMeasurable (fun p : α × ℝ => max (‖X p.1‖ - p.2) 0) _
      apply AEStronglyMeasurable.sup
      · apply AEStronglyMeasurable.sub
        · exact h.aestronglyMeasurable.comp_fst.norm
        · fun_prop
      · fun_prop
  refine ⟨hi.integral_prod_right, ?_⟩
  unfold tail
  rw [← integral_integral_swap hi]
  simp_rw [(triangle_integral (abs_nonneg _)).2, sq_abs, integral_div]
  ring

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν] {Y : β → ℝ}

theorem tail_mono (hx : MemLp X 2 μ) (hy : MemLp Y 2 ν)
    (h : ∀ r : ℝ, 0 ≤ r → tail ν Y r ≤ tail μ X r) :
    (∫ y, Y y ^ 2 ∂ν) ≤ ∫ x, X x ^ 2 ∂μ := by
  rw [(tail_sq hx).2, (tail_sq hy).2]
  gcongr 1
  exact setIntegral_mono_on (tail_sq hy).1 (tail_sq hx).1 measurableSet_Ioi
    (fun _ hr => h _ (mem_Ioi.mp hr).le)

theorem tail_loss (hx : MemLp X 2 μ) (hy : MemLp Y 2 ν)
    (h : ∀ r : ℝ, 0 ≤ r → tail ν Y r ≤ tail μ X r) :
    (tail μ X 0 - tail ν Y 0) ^ 2 ≤
      μ.real univ * ((∫ x, X x ^ 2 ∂μ) - ∫ y, Y y ^ 2 ∂ν) := by
  by_cases hm : μ = 0
  · have ht : tail ν Y 0 = tail μ X 0 :=
      le_antisymm (h _ le_rfl) (by simp [hm]; positivity)
    simp [ht, hm]
  let m := μ.real univ
  have hm' : 0 < m := ENNReal.toReal_pos
    (Measure.measure_univ_pos.mpr hm).ne' (measure_ne_top _ _)
  let u := (tail μ X 0 - tail ν Y 0) / m
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (h _ le_rfl)) hm'.le
  have he : m * u = tail μ X 0 - tail ν Y 0 := mul_div_cancel₀ _ hm'.ne'
  have ht : m * (u ^ 2 / 2) ≤
      (∫ r in Ioi 0, tail μ X r) - ∫ r in Ioi 0, tail ν Y r := by
    rw [← (triangle_integral hu).2, ← integral_const_mul,
      ← integral_sub (tail_sq hx).1 (tail_sq hy).1]
    refine setIntegral_mono_on ((triangle_integral hu).1.const_mul _)
      ((tail_sq hx).1.sub (tail_sq hy).1) measurableSet_Ioi ?_
    intro r hr
    replace hr := (mem_Ioi.mp hr).le
    rw [posPart_def, mul_max_of_nonneg _ _ hm'.le, mul_sub, he, mul_zero]
    refine max_le ?_ (sub_nonneg.mpr (h _ hr))
    linarith only [(tail_bounds (hx.integrable (by norm_num)) hr).1,
      (tail_bounds (hy.integrable (by norm_num)) hr).2]
  rw [← he, (tail_sq hx).2, (tail_sq hy).2]
  linarith only [mul_le_mul_of_nonneg_left ht hm'.le]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer
