module

public import OAI.NumberTheory.HeckeWeil.AR.Area

/-!
# Real centered-tail layers

Scalar layer formulas for first and second moment (for `Recognition`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Layers

/-- Tail mass centered at the step profile for zero. -/
def tail (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real (Ici t) - if t ≤ 0 then μ.real univ else 0

/-- `f` on the oriented interval from 0 to `x`. -/
def ker (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (if t ≤ x then f t else 0) - (if t ≤ 0 then f t else 0)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

lemma ker_integral (hf : Continuous f) (x : ℝ) :
    Integrable (ker f x) ∧ (∫ t, ker f x t) = ∫ t in (0 : ℝ)..x, f t := by
  have e : ker f x = fun t => (Ioc 0 x).indicator f t - (Ioc x 0).indicator f t := by
    ext
    simp only [ker, indicator_apply, mem_Ioc]
    grind
  rw [e]
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator f) :=
    hf.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  refine ⟨(hi ..).sub (hi ..), ?_⟩
  rw [integral_sub (hi ..) (hi ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rfl

lemma ker_tail (t : ℝ) : (∫ x, ker f x t ∂μ) = f t * tail μ t := by
  have e : (fun x => ker f x t) =
      fun x => (Ici t).indicator (fun _ => f t) x - (if t ≤ 0 then f t else 0) := by
    ext; simp [ker, indicator_apply]
  rw [e, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
    integral_indicator_const _ measurableSet_Ici, integral_const, smul_eq_mul, smul_eq_mul, tail]
  split <;> ring

/-- Layer identity by Fubini; the sign condition gives integrability. -/
lemma integral (hf : Continuous f)
    (hsign : ∀ x, 0 ≤ ker f x ∨ ker f x ≤ 0)
    {F : ℝ → ℝ} (he : ∀ x, (∫ t in (0 : ℝ)..x, f t) = F x) (hF : Integrable F μ) :
    Integrable (fun t => f t * tail μ t) ∧
    (∫ t, f t * tail μ t) = ∫ x, F x ∂μ := by
  have ex (x : ℝ) := (ker_integral hf x).2.trans (he x)
  have hn (x : ℝ) : (∫ t, ‖ker f x t‖) = ‖F x‖ := by
    rw [← ex]
    simp only [Real.norm_eq_abs]
    rcases hsign x with h | h
    · simp only [show ∀ t, |ker f x t| = ker f x t from fun t => abs_of_nonneg (h t),
        abs_of_nonneg (integral_nonneg h)]
    · simp only [show ∀ t, |ker f x t| = -ker f x t from fun t => abs_of_nonpos (h t),
        abs_of_nonpos (integral_nonpos h), integral_neg]
  have hp : Integrable (Function.uncurry (ker f)) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · exact ⟨.of_forall fun x => (ker_integral hf x).1,
        by simpa only [Function.uncurry, hn] using hF.norm⟩
    · apply Measurable.aestronglyMeasurable
      exact (.sub (.ite (measurableSet_le measurable_snd measurable_fst)
          (hf.measurable.comp measurable_snd) measurable_const)
        (.ite (measurableSet_le measurable_snd measurable_const)
          (hf.measurable.comp measurable_snd) measurable_const))
  simp only [← ker_tail, ← integral_integral_swap hp, ex]
  exact ⟨hp.integral_prod_right, trivial⟩

lemma tail_mean (h : Integrable (fun x => x) μ) :
    Integrable (tail μ) ∧ (∫ t, tail μ t) = ∫ x, x ∂μ := by
  have hs (x : ℝ) : 0 ≤ ker (fun _ => 1) x ∨ ker (fun _ => 1) x ≤ 0 := by
    rcases le_total 0 x with g | g
    · left; intro t; change (0 : ℝ) ≤ _; unfold ker; grind
    · right; intro t; change _ ≤ (0 : ℝ); unfold ker; grind
  simpa using integral continuous_const hs (fun x => by simp) h

lemma tail_square (h : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (2 * t) * tail μ t) ∧
    (∫ t, (2 * t) * tail μ t) = ∫ x, x ^ 2 ∂μ := by
  refine integral (by fun_prop) (fun x => Or.inl ?_) (fun x => ?_) h
  · intro t
    change (0 : ℝ) ≤ _; unfold ker; grind
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma tail_both (h : Integrable (fun x => x) μ) (k : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (1 + |t|) * tail μ t) := by
  have hi : Integrable (fun t => |t| * tail μ t) := by
    refine (tail_square k).1.mono
      (continuous_abs.aestronglyMeasurable.mul (tail_mean h).1.1) (.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, show |(2 : ℝ)| = 2 from by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _)
  simp only [add_mul, one_mul]
  exact (tail_mean h).1.add hi

lemma tail_left (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (fun s => μ.real (Ici s)) (Iic t) t := by
  unfold ContinuousWithinAt
  have e (s : ℝ) : μ.real (Ici s) = ∫ x, (Ici s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((integrable_const _).indicator measurableSet_Ici).1)
    (.of_forall fun _ => .of_forall fun _ => by rw [indicator_apply]; split <;> simp)
    (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  rcases le_or_gt t x with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem (mem_Ici.mpr h), indicator_of_mem (mem_Ici.mpr ((mem_Iic.mp hs).trans h))]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs
    rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge),
      indicator_of_notMem (mt mem_Ici.mp (show x < s from hs).not_ge)]

end OAI.NumberTheory.HeckeWeil.AR.Layers
