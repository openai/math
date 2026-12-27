module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Mean

/-!
# Clipping and pairings
-/

@[expose] public noncomputable section

/-!
## Gaussian clipping estimates

We use cubic moments to make clipping errors small uniformly for centered
Gaussians of bounded variance. No product independence required.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Gaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev law (v : ℝ) : Measure ℝ := gaussianReal 0 v.toNNReal

variable {v V h : ℝ}

theorem memLp : MemLp id 2 (law v) := memLp_id_gaussianReal' _ (by norm_num)

theorem second (hv : 0 ≤ v) : (∫ x, x ^ 2 ∂law v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [Real.coe_toNNReal v hv] using h

theorem scale (c : ℝ) : (law v).map (fun x => c * x) = law (c ^ 2 * v) := by
  unfold law
  rw [gaussianReal_map_const_mul, mul_zero, Real.toNNReal_mul (sq_nonneg _),
    Real.toNNReal_of_nonneg (sq_nonneg _)]

/-- Uniform bound for the absolute third moment. -/
def cubic (V : ℝ) : ℝ := Real.sqrt V ^ 3 * ∫ x, |x| ^ 3 ∂law 1

theorem cubic_nonneg : 0 ≤ cubic V :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))

theorem integrable_abs_pow : Integrable (fun x => |x| ^ 3) (law v) :=
  (memLp_id_gaussianReal' _ (by norm_num)).integrable_norm_pow (by norm_num)

theorem third (hv : 0 ≤ v) (hV : v ≤ V) :
    (∫ x, |x| ^ 3 ∂law v) ≤ cubic V := by
  have hs := scale (v := 1) (Real.sqrt v)
  rw [Real.sq_sqrt hv, mul_one] at hs
  rw [← hs, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]
  unfold cubic
  gcongr

def clip (h x : ℝ) : ℝ := max (-h) (min h x)

@[fun_prop] theorem clip_continuous (h : ℝ) : Continuous (clip h) := by unfold clip; fun_prop

theorem clip_abs (hh : 0 ≤ h) (x : ℝ) : |clip h x| ≤ h :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

theorem clip_self {x : ℝ} (h : |x| ≤ v) : clip v x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem integral_clip (hh : 0 ≤ h) : (∫ x, clip h x ∂law v) = 0 := by
  have hs : (law v).map (fun x => -x) = law v := by
    unfold law
    rw [gaussianReal_map_neg, neg_zero]
  have hn (x) : clip h (-x) = -clip h x := by unfold clip; grind
  have hi : (∫ x, clip h x ∂law v) = -∫ x, clip h x ∂law v := by
    nth_rw 1 [← hs]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hn, integral_neg]
  linarith

private theorem clip_pointwise (hh : 0 < h) (x y : ℝ) :
    |x * y - clip h x * clip h y| ≤ 2 * (|x| ^ 3 + |y| ^ 3) / h := by
  wlog hxy : |y| ≤ |x| generalizing x y
  · rw [mul_comm x, mul_comm (clip h x), add_comm (|x| ^ 3)]
    exact this _ _ (le_of_not_ge hxy)
  rcases le_total |x| h with hx | hx
  · rw [clip_self hx, clip_self (hxy.trans hx)]
    rw [sub_self, abs_zero]; positivity
  rw [le_div_iff₀ hh]
  have he : |x * y - clip h x * clip h y| ≤ 2 * (|x| * |x|) := by
    rw [two_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      gcongr
    · rw [abs_mul]
      gcongr 1 <;> exact (clip_abs hh.le _).trans hx
  calc
    _ ≤ 2 * (|x| * |x|) * |x| := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ |y| ^ 3 by positivity]

theorem clip_pair (hh : 0 < h) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {v₁ v₂ : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) (H₁ : v₁ ≤ V) (H₂ : v₂ ≤ V)
    (hv₁ : μ.map Prod.fst = law v₁) (hv₂ : μ.map Prod.snd = law v₂) :
    |(∫ p, p.1 * p.2 ∂μ) - (∫ p, clip h p.1 * clip h p.2 ∂μ)| ≤ 4 * cubic V / h := by
  have m₁ : MeasurePreserving Prod.fst μ (law v₁) := ⟨measurable_fst, hv₁⟩
  have m₂ : MeasurePreserving Prod.snd μ (law v₂) := ⟨measurable_snd, hv₂⟩
  have i₁ : Integrable (fun p => |p.1| ^ 3) μ :=
    (m₁.integrable_comp integrable_abs_pow.1).mpr integrable_abs_pow
  have i₂ : Integrable (fun p => |p.2| ^ 3) μ :=
    (m₂.integrable_comp integrable_abs_pow.1).mpr integrable_abs_pow
  have ic : Integrable (fun p => clip h p.1 * clip h p.2) μ := by
    refine Integrable.of_bound (by fun_prop) (h * h) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (clip_abs hh.le _) (clip_abs hh.le _) (abs_nonneg _) hh.le
  have ie : Integrable (fun p => 2 * (|p.1| ^ 3 + |p.2| ^ 3) / h) μ :=
    ((i₁.add i₂).const_mul _).div_const _
  have ih : Integrable (fun p => p.1 * p.2) μ :=
    (memLp.comp_measurePreserving m₁).integrable_mul (memLp.comp_measurePreserving m₂)
  rw [← integral_sub ih ic]
  calc
    _ ≤ ∫ p, 2 * (|p.1| ^ 3 + |p.2| ^ 3) / h ∂μ :=
      abs_integral_le_integral_abs.trans
        (integral_mono (ih.sub ic).abs ie fun p => clip_pointwise hh ..)
    _ ≤ _ := by
      rw [integral_div, integral_const_mul, integral_add i₁ i₂]
      have x := third h₁ H₁
      have y := third h₂ H₂
      rw [← hv₁, integral_map (by fun_prop) (by fun_prop)] at x
      rw [← hv₂, integral_map (by fun_prop) (by fun_prop)] at y
      gcongr 1
      linarith

end BSD.P7.Gaussian

/-! ## Clip construction -/

namespace BSD.P7.Energy
open P2 SharedCat MeasureTheory Set

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (f g : Score L) {h : ℝ}

def clip (h : ℝ) (f : Score L) : Score L := (f ⊓ Score.const h) ⊔ Score.const (-h)

theorem le_clip (h) : Score.const (-h) ≤ clip h f := le_sup_right

theorem clip_le (hh : 0 ≤ h) : clip h f ≤ Score.const h :=
  sup_le inf_le_right (Score.const_mono (by linarith))

theorem law_clip (h) : (clip h f).law = f.law.map (Gaussian.clip h) := by
  rw [clip, Score.law_sup_const, Score.law_inf_const, Measure.map_map]
  · congr 1
    ext; simp [Gaussian.clip, max_comm, min_comm]
  all_goals fun_prop

private theorem pair_clip_left (h) :
    (clip h f).pair g = (f.pair g).map (fun z => (Gaussian.clip h z.1, z.2)) := by
  refine Score.ext_real_rect fun a b => ?_
  rw [Score.pair_rect, clip, Score.level_sup, Score.level_inf, Score.level_const,
    Score.level_const, measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  by_cases h₁ : a ≤ -h
  · rw [_root_.ite_eq_left h₁, sup_top_eq, top_inf_eq,
      show (fun z : ℝ × ℝ => (Gaussian.clip h z.1, z.2)) ⁻¹' _ = Prod.snd ⁻¹' Ici b by
        ext; simp [Gaussian.clip, h₁],
      measureReal_def, ← Measure.map_apply measurable_snd measurableSet_Ici, Score.pair_snd,
      ← measureReal_def, Score.law_Ici]
  rw [_root_.ite_eq_right h₁, sup_bot_eq]
  by_cases h₂ : a ≤ h
  · rw [_root_.ite_eq_left h₂, inf_top_eq,
      show (fun z : ℝ × ℝ => (Gaussian.clip h z.1, z.2)) ⁻¹' _ = Ici a ×ˢ Ici b by
        ext; simp [Gaussian.clip, h₁, h₂, Prod.le_def], Score.pair_rect]
  · rw [_root_.ite_eq_right h₂,
      show (fun z : ℝ × ℝ => (Gaussian.clip h z.1, z.2)) ⁻¹' _ = ∅ by
        ext; simp [Gaussian.clip, h₁, h₂]]
    simp

theorem pair_clip (h) :
    (clip h f).pair (clip h g) =
      (f.pair g).map (fun z => (Gaussian.clip h z.1, Gaussian.clip h z.2)) := by
  rw [pair_clip_left, ← Score.pair_swap, pair_clip_left, ← f.pair_swap g,
    Measure.map_map, Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

def tail (V h) := 4 * Gaussian.cubic V / h

theorem tail_nonneg (V) (hh : 0 ≤ h) : 0 ≤ tail V h := by
  have := Gaussian.cubic_nonneg (V := V)
  unfold tail
  positivity

theorem clip_box (hh : 0 ≤ h) : Box h (clip h f) := ⟨le_clip _ _, clip_le f hh⟩

theorem clip_pair_error (hh : 0 < h)
    {v₁ v₂ V : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) (H₁ : v₁ ≤ V) (H₂ : v₂ ≤ V)
    (hf : f.law = Gaussian.law v₁) (hg : g.law = Gaussian.law v₂) :
    |(clip h f).inner (clip h g) - f.inner g| ≤ tail V h := by
  rw [Score.inner, pair_clip, integral_map (by fun_prop) (by fun_prop), abs_sub_comm]
  exact Gaussian.clip_pair hh h₁ h₂ H₁ H₂
    (by rw [Score.pair_fst, hf]) (by rw [Score.pair_snd, hg])

end

end BSD.P7.Energy

end OAI.NumberTheory.BirchSwinnertonDyer
