module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaGaussian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Consistency under orthogonal projections. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A coisometry preserves the standard Gaussian. The function `g` witnesses
the adjoint; no need to bundle it as a linear isometry. -/
theorem map_stdGaussian_of_inner (f : E → F) (hf : Measurable f)
    (g : F → E) (hi : ∀ x y, ⟪f x, y⟫ = ⟪x, g y⟫)
    (hg : ∀ y, ‖g y‖ = ‖y‖) :
    Measure.map f (stdGaussian E) = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext y
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  simp only [hi]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hg]

/-- Compatibility of scale mixtures. -/
theorem map_gaussian_scale_mixture
    (f : E → F) (hf : Measurable f) (hs : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hg : Measure.map f (stdGaussian E) = stdGaussian F)
    (μ : Measure ℝ) [SFinite μ] :
    Measure.map f (Measure.map (fun x => x.1⁻¹ • x.2) (μ.prod (stdGaussian E))) =
      Measure.map (fun x => x.1⁻¹ • x.2) (μ.prod (stdGaussian F)) := by
  have hp := Measure.map_prod_map μ (stdGaussian E) measurable_id hf
  rw [Measure.map_id, hg] at hp
  rw [hp, Measure.map_map hf (by fun_prop), Measure.map_map (by fun_prop)
    (measurable_id.prodMap hf)]
  congr 1
  funext x
  exact hs _ _

theorem map_Λ_of_inner [Nontrivial F] (f : E → F) (hf : Measurable f)
    (g : F → E) (hi : ∀ x y, ⟪f x, y⟫ = ⟪x, g y⟫)
    (hg : ∀ y, ‖g y‖ = ‖y‖) :
    Measure.map f (Λ E) = Λ F := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  have : Nontrivial E := ⟨g y, 0, norm_pos_iff.mp (by rw [hg]; exact norm_pos_iff.mpr hy)⟩
  have hs (r : ℝ) (x : E) : f (r • x) = r • f x := by
    apply ext_inner_right ℝ
    intro y
    rw [hi, real_inner_smul_left, real_inner_smul_left, hi]
  rw [Λ_eq_gaussian, Λ_eq_gaussian, Measure.map_smul _ hf.aemeasurable,
    map_gaussian_scale_mixture f hf hs (map_stdGaussian_of_inner f hf g hi hg)]

theorem map_Λ_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) : Measure.map e (Λ E) = Λ F := by
  cases subsingleton_or_nontrivial F with
  | inl h =>
    have := e.injective.subsingleton
    rw [Λ_zero_of_subsingleton, Λ_zero_of_subsingleton, Measure.map_zero]
  | inr h =>
    refine map_Λ_of_inner _ e.continuous.measurable e.symm ?_ (e.symm.norm_map)
    intro x y
    rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

theorem map_Λ_adjoint [Nontrivial F] (e : F →ₗᵢ[ℝ] E) :
    Measure.map e.toContinuousLinearMap.adjoint (Λ E) = Λ F :=
  map_Λ_of_inner _ (by fun_prop) e (fun _ _ => ContinuousLinearMap.adjoint_inner_left _ _ _)
    e.norm_map

theorem map_Λ_inner_unit {v : E} (hv : ‖v‖ = 1) :
    Measure.map (fun z => ⟪v, z⟫) (Λ E) = Λ ℝ := by
  refine map_Λ_of_inner _ (by fun_prop) (fun x => x • v) ?_ ?_
  · intro x y
    rw [real_inner_smul_right, real_inner_comm v x, Real.inner_apply, mul_comm]
  · intro y
    rw [norm_smul, hv, mul_one]

theorem map_Λ_inner {v : E} (hv : v ≠ 0) :
    Measure.map (fun z => ⟪v, z⟫) (Λ E) = ENNReal.ofReal ‖v‖ • Λ ℝ := by
  let w := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn]
  have he : (fun z => ⟪v, z⟫) =
      (fun t : ℝ => ‖v‖ • t) ∘ (fun z => ⟪w, z⟫) := by
    funext z
    simp [w, real_inner_smul_left, hn]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_Λ_inner_unit hw, map_smul_Λ hn, abs_norm]

theorem map_stdGaussian_inner_unit {v : E} (hv : ‖v‖ = 1) :
    Measure.map (fun z => ⟪v, z⟫) (stdGaussian E) = stdGaussian ℝ := by
  refine map_stdGaussian_of_inner _ (by fun_prop) (fun x => x • v) ?_ ?_
  · intro x y
    rw [real_inner_smul_right, real_inner_comm v x, Real.inner_apply, mul_comm]
  · intro y
    rw [norm_smul, hv, mul_one]

section
variable {v w : E}
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma pair_inner (x : E) (z : ℂ) :
    ⟪Complex.mk ⟪v, x⟫ ⟪w, x⟫, z⟫ = ⟪x, z.re • v + z.im • w⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x v, real_inner_comm x w, Complex.inner]
  simp

private lemma pair_norm (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪v, w⟫ = 0)
    (z : ℂ) : ‖z.re • v + z.im • w‖ = ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (z.re • v + z.im • w)), norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul, hv, hw,
    Complex.norm_def z, Complex.normSq_apply]
  simp [Real.norm_eq_abs, ← sq]
end

omit [FiniteDimensional ℝ E] in
theorem measurable_inner_pair (v w : E) :
    Measurable (fun x => Complex.mk ⟪v, x⟫ ⟪w, x⟫) := by
  change Measurable (fun x => Complex.equivRealProdCLM.symm (⟪v, x⟫, ⟪w, x⟫))
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (by fun_prop)

theorem map_stdGaussian_inner_pair {v w : E}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪v, w⟫ = 0) :
    Measure.map (fun z => Complex.mk ⟪v, z⟫ ⟪w, z⟫) (stdGaussian E) = stdGaussian ℂ :=
  map_stdGaussian_of_inner _ (measurable_inner_pair v w)
    (fun z => z.re • v + z.im • w) pair_inner (pair_norm hv hw h)

theorem map_Λ_inner_pair {v w : E}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪v, w⟫ = 0) :
    Measure.map (fun z => Complex.mk ⟪v, z⟫ ⟪w, z⟫) (Λ E) = Λ ℂ :=
  map_Λ_of_inner _ (measurable_inner_pair v w)
    (fun z => z.re • v + z.im • w) pair_inner (pair_norm hv hw h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
