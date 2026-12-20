module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Shell
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

/-!
# Wedge Gaussian content and momentum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Fan

open Set MeasureTheory OAI.NumberTheory.RankCircuits.Momentum ProbabilityTheory
open OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open scoped RealInnerProductSpace

local notation "γ" => stdGaussian Base


lemma integral_dR_id {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    IntegrableOn (fun x => x) (Ioo a b) dR ∧
    (∫ x in Ioo a b, x ∂dR) = Real.log (b/a) := by
  rw [integrableOn_dR _ measurableSet_Ioo, setIntegral_dR _ measurableSet_Ioo]
  have he : (fun x : ℝ => x / x^2) = (fun x => x⁻¹) := by
    funext x; by_cases h : x = 0
    · simp [h]
    · field_simp
  have nz : 0 ∉ uIcc a b := by rw [uIcc_of_le hb]; exact fun h => ha.not_ge h.1
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    integral_inv nz, ← intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
  exact ⟨intervalIntegrable_inv_iff.mpr (.inr nz), rfl⟩

namespace Ap
variable (A : Ap) (ι : Tilt)

lemma content_add (x y : Base) :
    A.content ι (x+y) = A.content ι x + A.content ι y := by
  simp only [content, inner_add_left]
  rw [integral_add (Gaussian.integ x).integrableOn (Gaussian.integ y).integrableOn, mul_add]

lemma content_smul (s : ℝ) (x : Base) :
    A.content ι (s • x) = s * A.content ι x := by
  simp only [content, real_inner_smul_left, integral_const_mul, mul_left_comm _ s]

def momentum : Base →ₗ[ℝ] ℝ where
  toFun := A.content ι
  map_add' := A.content_add ι
  map_smul' := A.content_smul ι

lemma wedge_shell_inner {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    {S : Set Base} (hS : S = {q | |⟪r ι,q⟫| ∈ Ioo a b}) (d : Base) :
    IntegrableOn (fun q => ⟪d,q⟫) (A.wedge ι ∩ S) (Λ Base) ∧
    (∫ q in A.wedge ι ∩ S, ⟪d,q⟫ ∂(Λ Base)) = Real.log (b/a) * A.content ι d := by
  have hw := (A.isOpen_wedge ι).measurableSet
  rw [content, ← integral_indicator hw, ← integrableOn_indicator_iff hw,
    inter_comm, ← setIntegral_indicator hw]
  have ne : r ι ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_r]; exact one_ne_zero)
  refine shell_integral ha hb ne hS ((by fun_prop : Measurable (fun q => ⟪d,q⟫)).indicator hw)
    ((Gaussian.integ d).indicator hw) ?_
  intro t ht q
  by_cases h : q ∈ A.wedge ι
  · rw [indicator_of_mem ((A.smul_mem_wedge ht).mpr h), indicator_of_mem h,
      real_inner_smul_right]
  · rw [indicator_of_notMem (mt (A.smul_mem_wedge ht).mp h), indicator_of_notMem h, mul_zero]

lemma wedge_band_inner {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    {B : Set Base} (hB : B = {q | ⟪r ι,q⟫ ∈ Ioo a b}) (d : Base) :
    IntegrableOn (fun q => ⟪d,q⟫) (A.wedge ι ∩ B) (Λ Base) ∧
    (∫ q in A.wedge ι ∩ B, ⟪d,q⟫ ∂(Λ Base)) = Real.log (b/a) * A.content ι d := by
  have e : A.wedge ι ∩ B = A.wedge ι ∩ {q | |⟪r ι,q⟫| ∈ Ioo a b} := by
    ext q; rw [hB]
    exact and_congr_right fun h => by simp only [mem_ofPred, abs_of_pos (A.r_pos h)]
  rw [e]
  exact A.wedge_shell_inner ι ha hb rfl d

lemma content_r_eq [Density] : A.content ι (r ι) = slope.real (Ioo A.left A.right) := by
  have hb : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨hi, he⟩ := integral_dR_id zero_lt_one hb
  have h := (A.wedge_band_inner ι zero_lt_one hb rfl (r ι)).2.symm.trans
    (A.wedge_band ι measurableSet_Ioo (fun _ h => zero_lt_one.trans h.1) hi).2
  rwa [he, div_one, Real.log_exp, one_mul, mul_one] at h

lemma content_r_le [Density] : A.content ι (r ι) ≤ (1+3*A.eps)*A.v/2 := by
  rw [A.content_r_eq]
  exact (Density.slope_Ioo A.slope_lt.le).trans
    (div_le_div_of_nonneg_right A.slope_width (by norm_num))

lemma content_nonneg (d : Base) (h : ∀ q ∈ A.wedge ι, 0 ≤ ⟪d,q⟫) :
    0 ≤ A.content ι d :=
  mul_nonneg (by positivity) (setIntegral_nonneg (A.isOpen_wedge ι).measurableSet h)

lemma content_mono {d d' : Base} (h : ∀ q ∈ A.wedge ι, ⟪d,q⟫ ≤ ⟪d',q⟫) :
    A.content ι d ≤ A.content ι d' :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on (Gaussian.integ d).integrableOn
    (Gaussian.integ d').integrableOn (A.isOpen_wedge ι).measurableSet h) (by positivity)

lemma content_r_nonneg : 0 ≤ A.content ι (r ι) :=
  A.content_nonneg ι _ (fun _ h => (A.r_pos h).le)

variable {ι}

lemma mass_nonneg (hi : slanted ι) : 0 ≤ A.mass ι :=
  A.content_nonneg ι _ (fun _ h => by rw [inner_core]; exact (A.fst_pos hi h).le)

lemma mass_le [Density] (hi : slanted ι) :
    A.mass ι ≤ A.hi * ((1+3*A.eps)*A.v/2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.content_r_le ι) A.hi_pos.le)
  rw [← A.content_smul]
  exact A.content_mono ι (fun _ h => by
    rw [inner_core, real_inner_smul_left]; exact (A.fst_range hi h).2.le)

end Ap
end OAI.NumberTheory.BSD.RADCOM.Fan
