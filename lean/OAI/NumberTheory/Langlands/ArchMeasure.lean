module

public import OAI.NumberTheory.Langlands.ArchDensity

/-!
# Measure API for archimedean density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable (a : ℝ)

lemma archMeasure_ac :
    archMeasure a ≪ volume.restrict (Ioi 0) :=
  withDensity_absolutelyContinuous _ _

instance : SigmaFinite (archMeasure a) := by unfold archMeasure; infer_instance

instance : NullSingletonClass (archMeasure a) where
  measure_singleton _ := archMeasure_ac a (measure_singleton _)

lemma archMeasure_ae_pos : ∀ᵐ x ∂archMeasure a, 0 < x :=
  (archMeasure_ac a).ae_le (ae_restrict_mem measurableSet_Ioi)

variable {a} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma arch_smul_ae (a) (f : ℝ → E) :
    (fun x ↦ (ENNReal.ofReal (archDensity a x)).toReal • f x)
      =ᵐ[volume.restrict (Ioi 0)] fun x ↦ archDensity a x • f x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (archDensity_pos _ hx).le]

lemma integrable_archMeasure_iff {f : ℝ → E} :
    Integrable f (archMeasure a) ↔ IntegrableOn (fun x ↦ archDensity a x • f x) (Ioi 0) :=
  (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))).trans
    (integrable_congr (arch_smul_ae a f))

lemma integral_archMeasure (a : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂archMeasure a = ∫ x in Ioi (0 : ℝ), archDensity a x • f x :=
  (integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)) _).trans
    (integral_congr_ae (arch_smul_ae a f))

lemma integrable_arch_id (ha : 0 < a) :
    Integrable (fun x ↦ x) (archMeasure a) :=
  integrable_archMeasure_iff.mpr (integrable_archDensity_mul ha)

lemma archMeasure_Ici_lt_top (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    archMeasure a (Ici b) < ⊤ :=
  (integrable_arch_id ha).measure_ge_lt_top hb

lemma integrable_arch_pow (ha : 0 < a) (n : ℕ) :
    Integrable (fun x ↦ x^(n+1)) (archMeasure a) := by
  let b := a/2
  have hb : 0 < b := half_pos ha
  apply integrable_archMeasure_iff.mpr
  refine ((integrable_archDensity_mul hb).integrable.mul_const
    ((n.factorial : ℝ)/b^n)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (archDensity_pos _ hx).le (by positivity))]
  have hl : x^n ≤ Real.exp (b*x) * (n.factorial / b^n) := by
    have := (div_le_iff₀ (by exact_mod_cast n.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp (b*x) (by positivity) n)
    rw [mul_pow] at this
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    rwa [mul_comm (x^n)]
  have he := archDensity_mul_exp a (-b) x
  rw [neg_neg, show a + -b = b by unfold b; ring] at he
  rw [pow_succ, ← he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hx.le)
    (archDensity_pos a hx).le).trans (by ring_nf; exact le_rfl)

lemma integrable_arch_min (ha : 0 < a) {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) :
    Integrable (fun x ↦ min (t*x) D) (archMeasure a) :=
  integrable_archMeasure_iff.mpr (integrable_archDensity_mul_min ha ht hD)

private lemma small_bound (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) :
    archDensity a x * min (t*x) 2 ≤ 5 * (t / (1+t*x)) := by
  have hd : archDensity a x * x ≤ 1+1/2 := by
    apply (archDensity_mul_le _ hx).trans
    apply (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx.le))).trans
    gcongr
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hm : min (t*x) 2 * (1+t*x) ≤ 3*t*x := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (t*x) 2)
      (show 0 ≤ t*x by positivity)
    linarith [min_le_left (t*x) 2]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hm (archDensity_pos a hx).le).trans
  nlinarith

lemma integral_arch_min_bound (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ x, min (t*x) 2 ∂archMeasure a) ≤ C * Real.log (2+t) := by
  let B := ∫ x in Ioi (1:ℝ), archDensity a x * 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨5+|B|/Real.log 2, by positivity, fun t ht ↦ ?_⟩
  let g (x) := t / (1+t*x)
  have hg : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have := hx.1
    positivity
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x ↦ Real.log (1+t*x)) (g x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have := hx.1
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul t).const_add 1).log (by positivity)
  have he : ∫ x in Ioc (0:ℝ) 1, g x = Real.log (1+t) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg]
    simp
  have hi := integrable_archDensity_mul_min ha ht (show 0 ≤ (2:ℝ) by norm_num)
  rw [integral_archMeasure]
  simp_rw [smul_eq_mul]
  have h0 := hi.mono_set (show Ioc 0 1 ⊆ Ioi (0:ℝ) from Ioc_subset_Ioi_self)
  have h1 := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union
    (show Disjoint (Ioc 0 1) (Ioi (1:ℝ)) from
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy)
    measurableSet_Ioi h0 h1, add_mul]
  apply add_le_add
  · refine (setIntegral_mono_on h0 (hg.1.integrable.const_mul 5)
      measurableSet_Ioc (fun _ hx ↦ small_bound ha ht hx.1 hx.2)).trans ?_
    rw [integral_const_mul, he]
    gcongr
    norm_num
  · have htail := (integrable_archDensity_Ioi ha zero_lt_one).integrable.mul_const 2
    apply le_trans (b := B)
    · exact setIntegral_mono_on h1 htail measurableSet_Ioi fun x hx ↦
        mul_le_mul_of_nonneg_left (min_le_right _ _) (archDensity_pos _ (zero_lt_one.trans hx)).le
    · apply (le_abs_self _).trans
      calc
        |B| = |B|/Real.log 2 * Real.log 2 := by field_simp
        _ ≤ _ := by gcongr; linarith

end OAI.NumberTheory.Langlands
