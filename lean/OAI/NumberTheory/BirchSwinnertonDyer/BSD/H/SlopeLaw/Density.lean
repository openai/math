module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw

open MeasureTheory Set Filter Topology
open scoped ENNReal

def root (x : ℝ) := Real.sqrt (1 + x^2)

lemma root_sq (x : ℝ) : root x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)
lemma root_pos (x : ℝ) : 0 < root x := Real.sqrt_pos.mpr (by positivity)
lemma root_ge (x : ℝ) : 1 ≤ root x := by nlinarith [root_sq x, root_pos x]
@[simp] lemma root_neg (x : ℝ) : root (-x) = root x := by simp [root]
@[simp] lemma root_zero : root 0 = 1 := by simp [root]
lemma abs_le_root (x : ℝ) : |x| ≤ root x := by nlinarith [root_sq x, root_pos x, sq_abs x]

@[fun_prop] lemma root_cont : Continuous root := by unfold root; fun_prop

lemma root_deriv (x : ℝ) : HasDerivAt root (x / root x) x := by
  convert! ((hasDerivAt_const x (1:ℝ)).fun_add (hasDerivAt_pow 2 x)).sqrt (by positivity) using 1
  simp [root]
  ring

def density (x : ℝ) := 1 / (2 * root x ^ 3)

lemma density_pos (x : ℝ) : 0 < density x := by have := root_pos x; unfold density; positivity
lemma density_le (x : ℝ) : density x ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (root_ge x)))
@[simp] lemma density_neg (x : ℝ) : density (-x) = density x := by simp [density]
@[simp] lemma density_zero : density 0 = 1/2 := by simp [density]
@[fun_prop] lemma density_cont : Continuous density := by
  unfold density
  exact continuous_const.div (continuous_const.mul (root_cont.pow _)) fun x => by
    have := root_pos x
    positivity

def law : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (density x))

lemma root_density_le (x : ℝ) : root x * density x ≤ (1 + x^2)⁻¹ := by
  have := root_pos x
  rw [density, ← root_sq]
  field_simp
  norm_num

lemma density_integrable : Integrable density :=
  integrable_inv_one_add_sq.mono' density_cont.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (density_pos x).le]
      exact (le_mul_of_one_le_left (density_pos x).le (root_ge x)).trans (root_density_le x))

lemma density_mul_integrable : Integrable (fun x => density x * x) :=
  integrable_inv_one_add_sq.mono' (density_cont.mul continuous_id').aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [mul_comm, norm_mul, Real.norm_of_nonneg (density_pos x).le]
      exact (mul_le_mul_of_nonneg_right (abs_le_root x) (density_pos x).le).trans (root_density_le x))

lemma root_top : Tendsto root atTop atTop :=
  tendsto_atTop_mono (fun x => (le_abs_self x).trans (abs_le_root x)) tendsto_id

lemma ratio_top : Tendsto (fun x => x / root x) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x => 1 - (root x)⁻¹)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp root_top))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have := root_pos x
    field_simp
    nlinarith [root_sq x]
  · exact Eventually.of_forall fun x => (div_le_one (root_pos x)).mpr ((le_abs_self x).trans (abs_le_root x))

lemma density_tail (a : ℝ) :
    ∫ x in Ioi a, density x = 1/2 - a / root a / 2 := by
  have d (x) : HasDerivAt (fun x => x / root x / 2) (density x) x := by
    have := root_pos x
    convert! ((hasDerivAt_id' x).div (root_deriv x) this.ne').div_const 2 using 1
    unfold density
    field_simp
    linarith [root_sq x]
  exact integral_Ioi_of_hasDerivAt_of_tendsto (d a).continuousAt.continuousWithinAt
    (fun x _ => d x) density_integrable.integrableOn (ratio_top.div_const 2)

lemma density_mul_tail (a : ℝ) :
    ∫ x in Ioi a, density x * x = (root a)⁻¹ / 2 := by
  have d (x) : HasDerivAt (fun x => -(root x)⁻¹ / 2) (density x * x) x := by
    have := root_pos x
    convert! ((root_deriv x).inv this.ne').neg.div_const 2 using 1
    unfold density
    ring
  simpa [neg_div] using integral_Ioi_of_hasDerivAt_of_tendsto (d a).continuousAt.continuousWithinAt
    (fun x _ => d x) density_mul_integrable.integrableOn ((tendsto_inv_atTop_zero.comp root_top).neg.div_const 2)

lemma d_meas : Measurable (fun x => ENNReal.ofReal (density x)) :=
  density_cont.measurable.ennreal_ofReal

lemma setIntegral {s} (hs : MeasurableSet s) (g : ℝ → ℝ) :
    ∫ x in s, g x ∂law = ∫ x in s, density x * g x := by
  rw [law, setIntegral_withDensity_eq_setIntegral_toReal_smul d_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp [ENNReal.toReal_ofReal (density_pos _).le]

lemma mass {s} (hs : MeasurableSet s) : law.real s = ∫ x in s, density x := by
  simpa using setIntegral hs (fun _ => 1)

lemma integrable : Integrable (fun x => x) law := by
  rw [law, integrable_withDensity_iff_integrable_smul' d_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa [ENNReal.toReal_ofReal (density_pos _).le] using density_mul_integrable

instance : NullSingletonClass law := by unfold law; infer_instance

instance : IsProbabilityMeasure law where
  measure_univ := by
    have hm : law.real univ = 1 := by
      have h := integral_comp_neg_Iic 0 density
      simp only [density_neg, neg_zero] at h
      rw [mass MeasurableSet.univ, setIntegral_univ, ← integral_add_compl
        (measurableSet_Ioi (a := (0:ℝ))) density_integrable, compl_Ioi, h, density_tail]
      norm_num
    exact (ENNReal.toReal_eq_one_iff _).mp hm

instance : Measure.IsNegInvariant law := by
  constructor
  change law.map Neg.neg = law
  ext s hs
  rw [Measure.map_apply measurable_neg hs, law, withDensity_apply _ (hs.preimage measurable_neg),
    withDensity_apply _ hs]
  have h := setLIntegral_map hs d_meas measurable_neg (μ := volume)
  simpa [Measure.map_neg_eq_self] using h.symm

lemma mass_le {a b : ℝ} (h : a ≤ b) : law.real (Icc a b) ≤ (b-a)/2 := by
  rw [mass measurableSet_Icc]
  calc
    _ ≤ ∫ _ in Icc a b, (1:ℝ)/2 := integral_mono density_integrable.integrableOn
      (integrable_const _) density_le
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le h, smul_eq_mul, mul_one_div]

lemma mass_Ioi (a) : law.real (Ioi a) = 1/2 - a / root a / 2 := by
  rw [mass measurableSet_Ioi, density_tail]

lemma mass_pos : law.real (Ioi 0) = 1/2 := by simp [mass_Ioi]

lemma integral_Ioi (a) : ∫ x in Ioi a, x ∂law = (root a)⁻¹ / 2 := by
  rw [setIntegral measurableSet_Ioi, density_mul_tail]

lemma integral_posPart : ∫ x, x⁺ ∂law = 1/2 := by
  have he (x : ℝ) : x⁺ = (Ioi (0:ℝ)).indicator (fun x => x) x := by
    rcases lt_or_ge 0 x with h|h
    · rw [posPart_eq_self.mpr h.le, indicator_of_mem (mem_Ioi.mpr h)]
    · rw [posPart_eq_zero.mpr h, indicator_of_notMem (mt mem_Ioi.mp h.not_gt)]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, integral_Ioi, root_zero, inv_one]

lemma hinge {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    ∫ x, max a (b + H*x) ∂law =
      (a+b)/2 + H * root ((a-b)/H) / 2 := by
  let y := (a-b)/H
  have eq (x : ℝ) : max a (b + H*x) =
      a + (Ioi y).indicator (fun x => b-a + H*x) x := by
    by_cases hx : x ∈ Ioi y
    · rw [indicator_of_mem hx]
      have h := (div_lt_iff₀ hH).mp hx
      rw [max_eq_right (by linarith)]
      ring
    · rw [indicator_of_notMem hx, add_zero]
      have h := (le_div_iff₀ hH).mp (not_lt.mp hx)
      exact max_eq_left (by linarith)
  simp_rw [eq]
  have hi : Integrable (fun x => b-a + H*x) law := (integrable_const (b-a)).add (integrable.const_mul H)
  rw [integral_add (integrable_const _) (hi.indicator measurableSet_Ioi), integral_const,
    probReal_univ, one_smul, integral_indicator measurableSet_Ioi,
    integral_add (integrable_const _) ((integrable.const_mul H).integrableOn), setIntegral_const,
    mass_Ioi, integral_const_mul, integral_Ioi, smul_eq_mul]
  change _ = (a+b)/2 + H * root y / 2
  have hab : y*H = a-b := div_mul_cancel₀ _ hH.ne'
  have := root_pos y
  field_simp
  linear_combination -H * root_sq y - y * hab

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw
