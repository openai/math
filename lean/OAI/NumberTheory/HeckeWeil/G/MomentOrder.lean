module
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw

/-!
# Third absolute moment via strikes
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Third

open AR MeasureTheory Set

private def ker (x t : ℝ) := 6 * t * max (|x| - t) 0

private lemma ker_point (x : ℝ) :
    ENNReal.ofReal (|x| ^ 3) = ∫⁻ t in Ioi 0, ENNReal.ofReal (ker x t) := by
  let g (t : ℝ) := (6 * |x|) * t - 6 * t ^ 2
  have ie : ∫ t in Ioc 0 |x|, g t = |x| ^ 3 := by
    unfold g
    rw [← intervalIntegral.integral_of_le (abs_nonneg x),
      intervalIntegral.integral_sub (by exact (by fun_prop : Continuous _).intervalIntegrable ..)
        (by exact (by fun_prop : Continuous _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
    generalize |x| = v
    norm_num; ring
  have gx (t) (ht : t ∈ Ioc 0 |x|) : g t = ker x t := by
    rw [ker, max_eq_left (sub_nonneg.mpr ht.2)]
    dsimp [g]; ring
  rw [← ie, ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous g).integrableOn_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      rw [gx _ ht, ker]; have := ht.1; positivity)]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases h : t ∈ Ioc 0 |x|
  · rw [indicator_of_mem h, indicator_of_mem (show t ∈ Ioi 0 from h.1), gx _ h]
  rw [indicator_of_notMem h]
  by_cases k : t ∈ Ioi 0
  · have le : |x| ≤ t := le_of_not_ge fun e => h ⟨k, e⟩
    rw [indicator_of_mem k, ker, max_eq_right (sub_nonpos.mpr le), mul_zero, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem k]

/-- Combined strikes for law and reflected law. -/
def both (μ : Measure ℝ) (t : ℝ) : ℝ :=
  strike μ t + strike (μ.map (-·)) t

private lemma formula {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (6 * t * both μ t) := by
  simp_rw [ker_point]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ker p.1 p.2)) := by
    unfold ker; fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have nn : 0 ≤ᵐ[μ] fun x => ker x t := .of_forall fun x => mul_nonneg (by positivity)
    (le_max_right _ _)
  have m : Integrable (fun x => ker x t) μ :=
    ((hμ.abs.sub (integrable_const _)).sup (integrable_const _)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal m nn,
    both, strike, strike, integral_map (by fun_prop) (by fun_prop),
    ← integral_add (f := fun x => max (x - t) 0) (g := fun x => max (-x - t) 0)
      ((hμ.sub (integrable_const _)).sup (integrable_const _))
      ((hμ.neg.sub (integrable_const _)).sup (integrable_const _)),
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ker]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_right (show -x - t ≤ 0 by linarith), add_zero]
  · rw [abs_of_nonpos h, max_eq_right (show x - t ≤ 0 by linarith), zero_add]

/-- A finite third absolute moment transfers under domination in
symmetric calls. Use the positive-part representation of `|x|³`. -/
lemma transfer {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x => x) μ)
    (hν : Integrable (fun x => x) ν)
    (kν : Integrable (fun x => |x| ^ 3) ν)
    (h : ∀ t, 0 < t → both μ t ≤ both ν t) :
    Integrable (fun x => |x| ^ 3) μ ∧ (∫ x, |x| ^ 3 ∂μ) ≤ ∫ x, |x| ^ 3 ∂ν := by
  have le : (∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂ν := by
    rw [formula hμ, formula hν]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h t ht)
      (mul_nonneg (by norm_num) (le_of_lt ht))))
  have nn {μ : Measure ℝ} : 0 ≤ᵐ[μ] (fun x => |x| ^ 3) :=
    .of_forall fun _ => pow_nonneg (abs_nonneg _) _
  rw [← ofReal_integral_eq_lintegral_ofReal kν nn] at le
  have km : Integrable (fun x => |x| ^ 3) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal nn).mpr (le.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal km nn,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae nn)] at le
  exact ⟨km, le⟩

end OAI.NumberTheory.HeckeWeil.G.Third
