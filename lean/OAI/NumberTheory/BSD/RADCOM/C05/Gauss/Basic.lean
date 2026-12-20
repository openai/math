module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Centered Gaussian spaces
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

instance (priority := low) (μ : Measure E) [Centered μ] : Nice μ := by
  have : IsGaussian μ := Centered.isGaussian
  refine ⟨inferInstance, inferInstance, inferInstance, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  simp only [dist_zero_right]
  have h : MemLp (fun x ↦ 1 + ‖x‖) n μ :=
    (memLp_const (μ := μ) (p := n) (1 : ℝ)).add ((IsGaussian.memLp_id μ n (by simp)).norm)
  have p (x : E) : ‖1+‖x‖‖ = 1+‖x‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [p] using h.integrable_norm_pow hn

theorem avg_id (μ : Measure E) [Centered μ] : avg μ (fun x ↦ x) = 0 := by
  rw [avg_eq Pleasant.id.integrable]
  exact Centered.mean_zero

instance : Centered (gauss ℝ) := by
  rw [gauss_real]
  exact ⟨inferInstance, integral_id_gaussianReal⟩

theorem centered_of_avg_id (μ : Measure E) [hμ : IsGaussian μ]
    (h : avg μ (fun x ↦ x) = 0) : Centered μ := by
  refine ⟨hμ, ?_⟩
  exact (avg_eq (f := fun x ↦ x) IsGaussian.integrable_id).symm.trans h

instance (μ : Measure E) (ν : Measure F) [Centered μ] [Centered ν] :
    Centered (μ.prod ν) := by
  have : IsGaussian μ := Centered.isGaussian
  have : IsGaussian ν := Centered.isGaussian
  apply centered_of_avg_id
  apply Prod.ext
  · rw [← avg_fst]
    exact (avg_comp measurePreserving_fst (fun x ↦ x) Pleasant.id).trans (avg_id μ)
  · rw [← avg_snd]
    exact (avg_comp measurePreserving_snd (fun x ↦ x) Pleasant.id).trans (avg_id ν)

variable {ι : Type*} [Fintype ι]

instance (μ : ι → Measure E) [∀ i, Centered (μ i)] : Centered (Measure.pi μ) := by
  have : ∀ i, IsGaussian (μ i) := fun i ↦ Centered.isGaussian
  have : IsGaussian (Measure.pi μ) := by
    have hev (i : ι) : HasGaussianLaw (Function.eval i) (Measure.pi μ) :=
      { aemeasurable := (measurePreserving_eval μ i).measurable.aemeasurable
        isGaussian_map := by rw [(measurePreserving_eval μ i).map_eq]; infer_instance }
    have hid : HasGaussianLaw id (Measure.pi μ) :=
      iIndepFun.hasGaussianLaw hev
        (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
    simpa only [Measure.map_id] using hid.isGaussian_map
  apply centered_of_avg_id
  funext i
  rw [← avg_apply]
  exact (avg_comp (measurePreserving_eval μ i) (fun x ↦ x) Pleasant.id).trans (avg_id (μ i))

instance [Std E] [Std F] [Centered (gauss E)] [Centered (gauss F)] :
    Centered (gauss (E × F)) := by
  rw [gauss_prod]
  infer_instance

instance [Std E] [Centered (gauss E)] : Centered (gauss (ι → E)) := by
  rw [gauss_pi]
  infer_instance

theorem Centered.map (μ : Measure E) [Centered μ] (A : E →ₗ[ℝ] F) :
    Centered (μ.map A) := by
  have : IsGaussian μ := Centered.isGaussian
  let L := A.toContinuousLinearMap
  have : IsGaussian (μ.map A) := isGaussian_map L
  refine ⟨inferInstance, ?_⟩
  change (∫ x, x ∂(μ.map L)) = _
  rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  exact (L.integral_comp_comm IsGaussian.integrable_id).trans
    (by rw [show (∫ x, id x ∂μ) = 0 from Centered.mean_zero, map_zero])

theorem map_dual (μ : Measure E) [Centered μ] (A : E →ₗ[ℝ] ℝ) :
    μ.map A = gaussianReal 0 (avg μ (fun x ↦ A x ^ 2)).toNNReal := by
  have : IsGaussian μ := Centered.isGaussian
  let L := A.toContinuousLinearMap
  have h0 : (∫ x, L x ∂μ) = 0 := by
    rw [← avg_eq (Pleasant.clm L).integrable]
    exact (avg_clm μ L (fun x ↦ x)).trans (by rw [avg_id, map_zero])
  refine (IsGaussian.map_eq_gaussianReal L).trans ?_
  rw [variance_of_integral_eq_zero (by fun_prop) h0, h0,
    ← avg_eq (Pleasant.integrable (by fun_prop))]
  rfl

theorem Centered.ext {μ ν : Measure E} [Centered μ] [Centered ν]
    (h : ∀ L : E →ₗ[ℝ] ℝ, avg μ (fun x ↦ L x ^ 2) = avg ν (fun x ↦ L x ^ 2)) :
    μ = ν := by
  have := Nice.finite (μ := μ)
  have := Nice.finite (μ := ν)
  apply Measure.ext_of_charFunDual; funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have : μ.map L = ν.map L := by
    change μ.map L.toLinearMap = ν.map L.toLinearMap
    rw [map_dual, map_dual, h]
  rw [this]

theorem avg_map (μ : Measure E) [Centered μ] (A : E →ₗ[ℝ] F)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : F → V} (hf : Pleasant f) :
    avg (μ.map A) f = avg μ (fun x ↦ f (A x)) := by
  have := Centered.map μ A
  exact (avg_comp (g := A) ⟨(Pleasant.linear A).measurable, rfl⟩ f hf).symm

theorem map_eq {μ : Measure E} [Centered μ] {ν : Measure F} [Centered ν]
    (A : E →ₗ[ℝ] G) (B : F →ₗ[ℝ] G)
    (h : ∀ L : G →ₗ[ℝ] ℝ, avg μ (fun x ↦ L (A x) ^ 2) = avg ν (fun x ↦ L (B x) ^ 2)) :
    μ.map A = ν.map B := by
  have := Centered.map μ A
  have := Centered.map ν B
  apply Centered.ext; intro L
  rw [avg_map μ A (by fun_prop), avg_map ν B (by fun_prop)]
  exact h L

theorem preserving {μ : Measure E} [Centered μ] {ν : Measure F} [Centered ν]
    (A : E →ₗ[ℝ] F)
    (h : ∀ L : F →ₗ[ℝ] ℝ, avg μ (fun x ↦ L (A x) ^ 2) = avg ν (fun x ↦ L x ^ 2)) :
    MeasurePreserving A μ ν :=
  ⟨(Pleasant.linear A).measurable, (map_eq A LinearMap.id h).trans Measure.map_id⟩

theorem preserving_neg (μ : Measure E) [Centered μ] :
    MeasurePreserving (fun x ↦ -x) μ μ := by
  refine preserving (-LinearMap.id) ?_
  simp

section gauss

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable [Std E] [Std F] [Centered (gauss E)] [Centered (gauss F)]

theorem gauss_fubini {f : E × F → V} (hf : Pleasant f) :
    avg (gauss (E × F)) f = avg (gauss E) (fun x ↦ avg (gauss F) (fun y ↦ f (x,y))) :=
  avg_prod hf

theorem gauss_fubini_symm {f : E × F → V} (hf : Pleasant f) :
    avg (gauss (E × F)) f = avg (gauss F) (fun y ↦ avg (gauss E) (fun x ↦ f (x,y))) :=
  avg_prod_symm hf

theorem gauss_eval (i : ι) {f : E → V} (hf : Pleasant f) :
    avg (gauss (ι → E)) (fun x ↦ f (x i)) = avg (gauss E) f :=
  avg_comp (measurePreserving_eval (fun _ ↦ gauss E) i) f hf

theorem preserving_eval_pair {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x ↦ (x i,x j)) (Measure.pi (fun _ ↦ μ)) (μ.prod μ) := by
  have h : iIndepFun (fun i : ι ↦ Function.eval i) (Measure.pi (fun _ ↦ μ)) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hi := measurePreserving_eval (fun _ ↦ μ) i
  have hj := measurePreserving_eval (fun _ ↦ μ) j
  refine ⟨by fun_prop, ((h.indepFun hij).map_prod_eq_prod_map_map
    hi.measurable.aemeasurable hj.measurable.aemeasurable).trans ?_⟩
  rw [hi.map_eq,hj.map_eq]

theorem gauss_eval_pair {i j : ι} (hij : i ≠ j) (f : E × E → V) (hf : Pleasant f) :
    avg (gauss (ι → E)) (fun x ↦ f (x i,x j)) = avg (gauss (E × E)) f :=
  avg_comp (preserving_eval_pair (gauss E) hij) f hf

theorem gauss_sq_real : avg (gauss ℝ) (fun x ↦ x ^ 2) = 1 := by
  rw [avg_eq (Pleasant.integrable (by fun_prop)), gauss_real]
  change (∫ x, id x ^ 2 ∂gaussianReal 0 1) = 1
  rw [
    ← variance_of_integral_eq_zero (X := id) (by fun_prop) integral_id_gaussianReal,
    variance_id_gaussianReal]
  simp

theorem gauss_coord (i : ι) : avg (gauss (ι → ℝ)) (fun x ↦ x i) = 0 :=
  (gauss_eval i Pleasant.id).trans (avg_id (gauss ℝ))

theorem gauss_coord_mul [DecidableEq ι] (i j : ι) :
    avg (gauss (ι → ℝ)) (fun x ↦ x i * x j) = if i = j then 1 else 0 := by
  split
  · subst j
    simp only [← sq]
    exact (gauss_eval i (f := fun x ↦ x^2) (by fun_prop)).trans gauss_sq_real
  · rename_i hij
    have h : Pleasant (fun x : ℝ × ℝ ↦ x.1 * x.2) := by fun_prop
    refine (gauss_eval_pair hij _ h).trans ?_
    rw [gauss_fubini h]
    simp only [avg_mul_id, avg_id, mul_zero, avg_zero]

end gauss

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
