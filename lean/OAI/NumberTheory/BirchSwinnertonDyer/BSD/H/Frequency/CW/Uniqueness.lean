module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t : ℝ}


/-! Cramér–Wold off zero for equality on hinges, assuming second moment
finite on one side. Used to identify one-row prices. -/

namespace CW

open scoped ComplexConjugate

def e (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)
def k (x : ℝ) := e x - 1 - (x:ℂ) * Complex.I

@[fun_prop] lemma e_cont : Continuous e := by unfold e; fun_prop
@[simp] lemma norm_e (x) : ‖e x‖ = 1 := by simp [e]
@[simp] lemma k_zero : k 0 = 0 := by simp [k,e]
@[simp] lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (x y) : e (x+y) = e x * e y := by simp [e, add_mul, Complex.exp_add]
lemma e_neg (x) : e (-x) = conj (e x) := by simp [e, ← Complex.exp_conj]
lemma k_neg (x) : k (-x) = conj (k x) := by simp [k,e_neg]

lemma e_deriv (x : ℝ) : HasDerivAt e (e x * Complex.I) x := by
  simpa [e] using! (((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).cexp

def ker (x b : ℝ) := max (x-b) 0 • (-e b)
abbrev vol : Measure ℝ := volume.restrict (Set.Ioi 0)

@[simp] lemma ker_norm (x b) : ‖ker x b‖ = max (x-b) 0 := by
  simp [ker, abs_of_nonneg (le_max_right (x-b) 0)]

lemma ker_int (x : ℝ) :
    (∫ b, ker x b ∂vol) = k (max x 0) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 x)
    measurableSet_Ioi Set.Ioc_subset_Ioi_self]
  swap
  · rintro b ⟨hb, hn⟩
    have : x < b := not_le.mp fun h => hn ⟨hb,h⟩
    simp [ker, this.le]
  rcases le_total x 0 with hx|hx
  · simp [hx]
  have d (b) (hb : b ∈ Set.uIcc 0 x) :
      HasDerivAt (fun r : ℝ => (1 + ((x:ℂ)-r)*Complex.I) * e r) (ker x b) b := by
    rw [Set.uIcc_of_le hx] at hb
    convert! (((((hasDerivAt_id' b).ofReal_comp.const_sub (x:ℂ)).mul_const
      Complex.I).const_add 1).mul (e_deriv b)) using 1
    rw [ker, max_eq_left (by linarith [hb.2]), Complex.real_smul]
    push_cast
    linear_combination -((x:ℂ)-b)*e b * Complex.I_sq
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (Continuous.intervalIntegrable (by unfold ker; fun_prop) ..)]
  simp [hx,k]; ring

lemma ker_bound (x : ℝ) :
    Integrable (ker x) vol ∧ ‖∫ b, ‖ker x b‖ ∂vol‖ ≤ x^2 := by
  let s := Set.Ioc 0 |x|
  let f := s.indicator (fun _ => |x|)
  have h : ∀ᵐ b ∂vol, ‖ker x b‖ ≤ f b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    rw [ker_norm]
    rcases le_or_gt b |x| with h|h
    · rw [show f b = |x| from Set.indicator_of_mem (show b ∈ s from ⟨hb,h⟩) (fun _ => |x|)]
      exact max_le (by linarith [le_abs_self x]) (abs_nonneg _)
    rw [max_eq_right (by linarith [le_abs_self x])]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hi : Integrable f vol :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by simp))).restrict
  refine ⟨hi.mono' (by unfold ker; fun_prop) h,
    (norm_integral_le_of_norm_le hi (by simpa only [norm_norm] using h)).trans ?_⟩
  unfold f s vol
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
  simp [Real.volume_real_Ioc, ← pow_two]

variable {μ ν : Measure E}

def Same (μ ν : Measure E) (f : E → ℂ) : Prop :=
  Integrable f μ ∧ Integrable f ν ∧ ∫ x, f x ∂μ = ∫ x, f x ∂ν

section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

lemma Same.add {f g} (h : Same μ ν f) (k : Same μ ν g) :
    Same μ ν (fun x => f x + g x) :=
  ⟨h.1.add k.1, h.2.1.add k.2.1, by rw [integral_add h.1 k.1, integral_add h.2.1 k.2.1, h.2.2, k.2.2]⟩

lemma Same.sub {f g} (h : Same μ ν f) (k : Same μ ν g) :
    Same μ ν (fun x => f x - g x) :=
  ⟨h.1.sub k.1, h.2.1.sub k.2.1, by rw [integral_sub h.1 k.1, integral_sub h.2.1 k.2.1, h.2.2, k.2.2]⟩

lemma Same.conj' {f} (h : Same μ ν f) :
    Same μ ν (fun x => conj (f x)) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2.1,
    by rw [integral_conj, integral_conj, h.2.2]⟩

end

omit [FiniteDimensional ℝ E] in
lemma same_of_hinge [SFinite μ] [SFinite ν]
    (hm : Integrable (fun x => ‖x‖^2) μ)
    (h : ∀ (a : E) (b : ℝ), 0 < b →
      Integrable (fun x => max (⟪x,a⟫-b) 0) ν ∧
      ∫ x, max (⟪x,a⟫-b) 0 ∂μ = ∫ x, max (⟪x,a⟫-b) 0 ∂ν)
    (a : E) :
    Same μ ν (fun x => k ⟪x,a⟫) := by
  suffices ∀ a, Same μ ν (fun x => k (max ⟪x,a⟫ 0)) by
    convert (this a).add (this (-a)).conj' using 1
    ext1 x
    rw [inner_neg_right]
    rcases le_total 0 ⟪x,a⟫ with hs|hs
    · simp [hs]
    rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), k_neg]
    simp
  intro a
  let f (x : E) (b) := ker ⟪x,a⟫ b
  have hf : Continuous (Function.uncurry f) := by unfold Function.uncurry f ker; fun_prop
  have hi : Integrable (Function.uncurry f) (μ.prod vol) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨.of_forall fun x => (ker_bound ⟪x,a⟫).1, (hm.mul_const (‖a‖^2)).mono' ?_ ?_⟩
    · exact hf.norm.aestronglyMeasurable.integral_prod_right'
    refine .of_forall fun x => (ker_bound ⟪x,a⟫).2.trans ?_
    rw [← mul_pow]; exact sq_le_sq.mpr ((abs_real_inner_le_norm ..).trans (le_abs_self _))
  have hp : ∀ᵐ b ∂vol, 0 < b := ae_restrict_mem measurableSet_Ioi
  have hj : Integrable (Function.uncurry f) (ν.prod vol) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    constructor
    · filter_upwards [hp] with b hb
      exact (h a b hb).1.smul_const (-e b)
    refine hi.norm.integral_prod_right.congr ?_
    filter_upwards [hp] with b hb
    simpa [Function.uncurry,f] using (h a b hb).2
  simp_rw [← ker_int]
  change Same μ ν (fun x => ∫ b, f x b ∂vol)
  refine ⟨hi.integral_prod_left, hj.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, integral_integral_swap hj]
  apply integral_congr_ae
  filter_upwards [hp] with b hb
  simp only [f, ker, integral_smul_const, (h a b hb).2]

def d (a x : E) : ℝ := 2 - 2 * Real.cos ⟪x,a⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma d_nonneg (a x : E) : 0 ≤ d a x := by unfold d; linarith [Real.cos_le_one ⟪x,a⟫]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma same_diff (h : ∀ a, Same μ ν (fun x => k ⟪x,a⟫)) (a b : E) :
    Same μ ν (fun x => d a x • e ⟪x,b⟫) := by
  convert (((h b).add (h b)).sub (h (b+a))).sub (h (b + -a)) using 1
  ext1 x
  rw [inner_add_right, inner_add_right, inner_neg_right]
  unfold d k
  rw [e_add, e_add, Complex.real_smul]
  push_cast
  rw [Complex.cos, neg_mul]
  unfold e
  push_cast
  ring_nf

lemma restrict_d (h : ∀ a, Same μ ν (fun x => k ⟪x,a⟫)) (a : E) :
    μ.restrict {x | 0 < d a x} = ν.restrict {x | 0 < d a x} := by
  let f (x) := ENNReal.ofReal (d a x)
  have hf : Measurable f := by unfold f d; fun_prop
  have fin (ρ : Measure E) (hi : Integrable (fun x => d a x • e ⟪x,0⟫) ρ) :
      IsFiniteMeasure (ρ.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simpa only [hasFiniteIntegral_iff_norm, norm_smul, norm_e, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (d_nonneg a _)] using hi.2
  have := fin μ (same_diff h a 0).1
  have := fin ν (same_diff h a 0).2.1
  have eq : μ.withDensity f = ν.withDensity f := by
    apply Measure.ext_of_charFun
    ext1 b
    simp_rw [charFun, integral_withDensity_eq_integral_toReal_smul hf
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [f, ENNReal.toReal_ofReal (d_nonneg ..)]
    exact (same_diff h a b).2.2
  have hs : MeasurableSet {x | 0 < d a x} :=
    measurableSet_lt measurable_const (by unfold d; fun_prop)
  have he : ({x | 0 < d a x} : Set E).indicator 1 = f * f⁻¹ := by
    ext1 x
    rw [Pi.mul_apply, Pi.inv_apply]
    by_cases hx : 0 < d a x
    · rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
      simp [hx]
    simp [hx, f, ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
  simp_rw [← withDensity_indicator_one hs, he, withDensity_mul _ hf hf.inv, eq]

open TopologicalSpace in
lemma restrict_ne_zero (h : ∀ a, Same μ ν (fun x => k ⟪x,a⟫)) :
    μ.restrict {0}ᶜ = ν.restrict {0}ᶜ := by
  have hu : {(0:E)}ᶜ = ⋃ n : ℕ, {x | 0 < d (denseSeq E n) x} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, _root_.Set.mem_ofPred_eq]
    constructor
    · intro hx
      have ho : IsOpen {a | 0 < d a x} := isOpen_lt continuous_const (by unfold d; fun_prop)
      refine (denseRange_denseSeq E).exists_mem_open ho ⟨(Real.pi / ‖x‖^2) • x, ?_⟩
      have : ‖x‖^2 ≠ 0 := by positivity
      simp [d,real_inner_smul_right,div_mul_cancel₀ _ this]
    · rintro ⟨_,hx⟩ rfl
      simp [d] at hx
  rw [hu, Measure.restrict_iUnion_congr]
  exact fun n => restrict_d h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.CW
