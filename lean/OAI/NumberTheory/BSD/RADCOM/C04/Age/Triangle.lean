module

public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Rates
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# More age volumes

One and two axes, especially triangles.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Set Filter MeasureTheory

namespace C04.FA

variable {a h β t : ℝ}

lemma clip01_eq_zero {x : ℝ} (hx : x ≤ 0) : clip01 x = 0 := by
  rw [clip01, max_eq_right hx, min_eq_left zero_le_one]

lemma clip01_eq_one {x : ℝ} (hx : 1 ≤ x) : clip01 x = 1 :=
  min_eq_right (hx.trans (le_max_left ..))

lemma fraction_mul_of_le (ha : 0 < a) (hβ : 0 < β) (ht : 0 ≤ t) (hle : t ≤ h) (ha' : t ≤ β * a) :
    fraction a h β t * h = t ^ 2 / (2*(β*a)) := by
  let f (u : ℝ) := clip01 ((t-u)/(β*a))
  have hc : Continuous f :=
    continuous_clip01.comp ((continuous_const.sub continuous_id).div_const _)
  have tail : (∫ u in t..h, f u) = 0 := by
    rw [← intervalIntegral.integral_zero (a := t) (b := h)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hle] at hu
    exact clip01_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.1) (by positivity))
  have body : (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, (t-u)/(β*a) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    exact clip01_eq (div_nonneg (sub_nonneg.mpr hu.2) (by positivity))
      ((div_le_one (by positivity)).mpr ((sub_le_self _ hu.1).trans ha'))
  rw [fraction_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t h),
    tail, body, add_zero, intervalIntegral.integral_div, intervalIntegral.integral_sub
      intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

end C04.FA
open C04.FA

lemma Age.uniform_real_Iio {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (Age.uniform a).real (Iio t) = clip01 (t / a) := by
  have ae : (Iio t : Set ℝ) =ᵐ[Age.uniform a] (Iic t : Set ℝ) :=
    Measure.ae_smul_measure (ae_restrict_of_ae Iio_ae_eq_Iic) _
  rw [measureReal_congr ae]
  rcases le_total t 0 with ht | ht
  · rw [clip01_eq_zero (div_nonpos_of_nonpos_of_nonneg ht ha.le),
      ← measureReal_empty (μ := Age.uniform a)]
    exact measureReal_congr ((Age.ae_mem_uniform a).mono fun _ hr =>
      propext (iff_of_false (not_le.mpr (ht.trans_lt hr.1)) id))
  rcases le_total a t with h | h
  · rw [clip01_eq_one ((one_le_div ha).mpr h)]
    have ae : (Iic t : Set ℝ) =ᵐ[Age.uniform a] (univ : Set ℝ) :=
      (Age.ae_mem_uniform a).mono fun _ hr => propext (iff_of_true (hr.2.trans h) trivial)
    rw [measureReal_congr ae, Measure.real, Age.uniform_univ ha, ENNReal.toReal_one]
  rw [Jet.uniform_real_Iic ha ⟨ht, h⟩, clip01_eq (by positivity) ((div_le_one ha).mpr h)]

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {i j : ι} {β h d : ℝ}

namespace Jet

lemma axes_real_lt (ha : ∀ i, 0 < a i) (i : ι) (t : ℝ) :
    (axes a).real {y | y i < t} = clip01 (t / a i) := by
  have (i : ι) : IsProbabilityMeasure (Age.uniform (a i)) := ⟨Age.uniform_univ (ha i)⟩
  rw [← Age.uniform_real_Iio (ha i)]
  exact (measurePreserving_eval (fun i => Age.uniform (a i)) i).measureReal_preimage
    measurableSet_Iio.nullMeasurableSet

lemma fiber_real_cone (hh : 0 ≤ h) (ha : ∀ i, 0 < a i) (i : ι) (hβ : 0 < β) (t : ℝ) :
    (fiber h a).real {z | z.1 + β * z.2 i < t} = fraction (a i) h β t * h := by
  let U : Event ι := {z | z.1 + β * z.2 i < t}
  have lower : IsLowerSet U := fun _ _ h =>
    lt_of_le_of_lt (add_le_add h.1 (mul_le_mul_of_nonneg_left (h.2 i) hβ.le))
  have piece (u) : Prod.mk u ⁻¹' U = {y | y i < (t-u)/β} := by
    ext y
    change u + β * y i < t ↔ _
    rw [mem_ofPred, lt_div_iff₀' hβ, lt_sub_iff_add_lt']
  rw [fiber_real_eq lower hh, fraction_mul]
  simp_rw [piece, axes_real_lt ha, div_div]


lemma axes_mass_triangle (ha : ∀ i, 0 < a i) (hne : i ≠ j)
    (hd : 0 ≤ d) (hi : d ≤ a i) (hj : d ≤ a j) :
    (axes a).real {y | y i + y j < d} = d ^ 2 / (2 * a i * a j) := by
  classical
  let g := fun z : ℝ × (ι → ℝ) => Function.update z.2 i z.1
  have hp : MeasurePreserving g ((Age.uniform (a i)).prod (axes a)) (axes a) :=
    (axes_refresh (ha i)).comp (f := Prod.swap) ⟨measurable_swap, Measure.prod_swap⟩
  have he : g ⁻¹' {y | y i + y j < d} = {z | z.1 + 1 * z.2 j < d} := by
    ext; simp [g, hne.symm]
  rw [← hp.measureReal_preimage
    ((measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet),
    he, Age.uniform, Measure.prod_smul_left, measureReal_def, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (ha i).le),
    ← measureReal_def]
  rw [fiber_real_cone (ha i).le ha j zero_lt_one d,
    fraction_mul_of_le (ha j) zero_lt_one hd hi (by simpa using hj)]
  ring


lemma axes_real_pair_lt (ha : ∀ i, 0 < a i) (hne : i ≠ j) (s t : ℝ) :
    (axes a).real {y | y i < s ∧ y j < t} = clip01 (s / a i) * clip01 (t / a j) := by
  classical
  have he :
      (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2) ⁻¹' {y | y i < s ∧ y j < t}
        = {y | y i < s} ×ˢ Iio t := by ext; simp [hne]
  have hm : MeasurableSet {y : ι → ℝ | y i < s ∧ y j < t} :=
    ((measurable_pi_apply i) measurableSet_Iio).inter ((measurable_pi_apply j) measurableSet_Iio)
  rw [← (axes_refresh (ha j)).measureReal_preimage hm.nullMeasurableSet,
    he, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, axes_real_lt ha, Age.uniform_real_Iio (ha j)]

lemma fiber_real_snd (hh : 0 ≤ h) (a : ι → ℝ) (Y : Set (ι → ℝ)) :
    (fiber h a).real (Prod.snd ⁻¹' Y) = h * (axes a).real Y := by
  rw [show (Prod.snd ⁻¹' Y : Set (ℝ × _)) = univ ×ˢ Y by ext; simp,
    Measure.real, fiber, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh]
  rfl

lemma fiber_mass_triangle (hh : 0 ≤ h) (ha : ∀ i, 0 < a i) (hne : i ≠ j)
    (hd : 0 ≤ d) (hi : d ≤ a i) (hj : d ≤ a j) :
    (fiber h a).real {z | z.2 i + z.2 j < d} = h * (d ^ 2 / (2 * a i * a j)) := by
  rw [← axes_mass_triangle ha hne hd hi hj, ← fiber_real_snd hh]
  rfl

end Jet

namespace Age

lemma law_real_cone (B : Box) (ha : ∀ i, 0 < a i) (i : ι) (hβ : 0 < β) (t : ℝ) :
    (law B a).real {r | r.u + β * r.y i < t} = B.mass * fraction (a i) B.h β t := by
  refine (Jet.law_snd B a {z | z.1 + β * z.2 i < t}).trans ?_
  rw [Jet.fiber_real_cone B.h_nonneg ha i hβ t, Box.mass]
  ring

lemma law_real_y (B : Box) (a : ι → ℝ) (Y : Set (ι → ℝ)) :
    (law B a).real (Age.y ⁻¹' Y) = B.mass * (Jet.axes a).real Y := by
  refine (Jet.law_snd B a (Prod.snd ⁻¹' Y)).trans ?_
  rw [Jet.fiber_real_snd B.h_nonneg, Box.mass]
  ring

lemma law_mass_triangle (B : Box) (ha : ∀ i, 0 < a i) (hne : i ≠ j)
    (hd : 0 ≤ d) (hi : d ≤ a i) (hj : d ≤ a j) :
    (law B a).real {r | r.y i + r.y j < d} = B.mass * (d ^ 2 / (2 * a i * a j)) := by
  rw [← Jet.axes_mass_triangle ha hne hd hi hj, ← law_real_y]
  rfl

lemma law_pair_lower (B : Box) (ha : ∀ i, 0 < a i) (hne : i ≠ j) (hβ : 0 < β) (s t : ℝ) :
    B.mass * clip01 ((s-B.h)/(β*a i)) * clip01 ((t-B.h)/(β*a j)) ≤
      (law B a).real {r | r.u + β * r.y i < s ∧ r.u + β * r.y j < t} := by
  rw [mul_assoc, ← div_div, ← div_div (t-B.h),
    ← Jet.axes_real_pair_lt ha hne, ← law_real_y]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_rectangle B a] with r hr
  rintro ⟨hi, hj⟩
  have hu := hr.2.1.2
  rw [lt_div_iff₀' hβ, lt_sub_iff_add_lt'] at hi hj
  exact ⟨(add_le_add_left hu _).trans_lt hi, (add_le_add_left hu _).trans_lt hj⟩

end Age
end OAI.NumberTheory.BSD.RADCOM
