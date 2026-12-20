module

public import OAI.NumberTheory.BSD.C11.Tag.Sum
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.SpecificCodomains.Pi

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open G MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {a : ℝ}

namespace TagLaw

private local instance : SeminormedAddCommGroup Plane :=
  (inferInstance : NormedAddCommGroup Plane).toSeminormedAddCommGroup

private local instance : NormedSpace ℝ Plane := inferInstance

section

variable {f f' : Ω → Tag} (h : TagLaw a μ f)
include h

lemma integrable_Tg (h' : TagLaw a μ f') (w) :
    Integrable (fun x => (f x).T.quad w • (f' x).g) μ :=
  ((h.memLp_T (quad w)).smul h'.memLg).integrable (q := 1) le_rfl

lemma integral_Tg (w) : ∫ x, (f x).T.quad w • (f x).g ∂μ = a • Herm.outer w := by
  refine Herm.ext fun i j => ?_
  rw [Herm.smul_apply, Herm.outer_apply, star_trivial, smul_eq_mul, ← mul_assoc]
  change entry i j _ = _
  rw [← (entry i j).integral_comp_comm (h.integrable_Tg h w), ← raw_eq,
    ← h.raw_cross_g i j w]
  · congr 1
    ext x
    rw [map_smul, smul_eq_mul,mul_comm]
    rfl
  · exact (entry i j).integrable_comp (h.integrable_Tg h w)

lemma integral_Tg_indep (h' : TagLaw a μ f') (hi : IndepFun f f' μ) (w) :
    ∫ x, (f x).T.quad w • (f' x).g ∂μ = 0 := by
  have hi' : IndepFun (fun x => (f x).T.quad w) (fun x => (f' x).g) μ :=
    hi.comp ((quad w).continuous.measurable.comp measurable_snd) measurable_fst
  rw [hi'.integral_fun_smul_eq_smul_integral (h.memLp_T (quad w)).aestronglyMeasurable
    h'.memLg.aestronglyMeasurable,
    h'.mean_g, smul_zero]

end

variable {f : ι → Ω → Tag} (h : ∀ i, TagLaw a μ (f i)) (b : ℝ) (w : ι → Fin 2 → ℝ)
  (hi : Pairwise fun i j => IndepFun (f i) (f j) μ)
include h

lemma integrable_sumTg (i) :
    Integrable (fun x => (b + ∑ j, (f j x).T.quad (w j)) • (f i x).g) μ := by
  simp_rw [add_smul,Finset.sum_smul]
  refine Integrable.add ((h i).integrable_g.smul b) (integrable_finsetSum _ fun j _ =>
    (h j).integrable_Tg (h i) _)

include hi

lemma integral_sumTg (i) :
    ∫ x, (b + ∑ j, (f j x).T.quad (w j)) • (f i x).g ∂μ = a • Herm.outer (w i) := by
  have hb : Integrable (fun x => b • (f i x).g) μ := (h i).integrable_g.smul b
  simp_rw [add_smul,Finset.sum_smul]
  rw [integral_add hb (integrable_finsetSum _ fun j _ => (h j).integrable_Tg (h i) (w j)),
    integral_finsetSum _ (fun j _ => (h j).integrable_Tg (h i) (w j)), integral_smul,
    (h i).mean_g,smul_zero,zero_add,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (h i).integral_Tg _
  · exact fun j _ hji => (h j).integral_Tg_indep (h i) (hi hji) _

lemma integral_sumTg_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : (ι → Plane) →L[ℝ] E) :
    ∫ x, (b + ∑ j, (f j x).T.quad (w j)) • S (fun i => (f i x).g) ∂μ =
      a • S (fun i => Herm.outer (w i)) := by
  simp_rw [← map_smul]
  rw [S.integral_comp_comm]
  · congr 1
    funext i
    rw [eval_integral]
    · exact integral_sumTg h b w hi i
    · exact integrable_sumTg h b w
  · exact integrable_pi_iff.mpr (integrable_sumTg h b w)

omit hi in
lemma mean_g_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : (ι → Plane) →L[ℝ] E) :
    ∫ x, S (fun i => (f i x).g) ∂μ = 0 := by
  rw [S.integral_comp_comm]
  · convert S.map_zero using 2
    funext i
    rw [eval_integral]
    · exact (h i).mean_g
    · exact fun j => (h j).integrable_g
  · exact integrable_pi_iff.mpr (fun i => (h i).integrable_g)

end TagLaw
end OAI.NumberTheory.BSD.C11
