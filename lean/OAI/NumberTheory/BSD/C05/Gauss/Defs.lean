module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

section White

variable (ι : Type*) [Fintype ι]

/-- IID standard Gaussian entries. -/
@[expose] def white : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance isGaussian_pi {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsGaussian (μ i)] :
    IsGaussian (Measure.pi μ) := by
  rw [← Measure.map_id (μ := Measure.pi μ)]
  apply HasGaussianLaw.isGaussian_map
  refine iIndepFun.hasGaussianLaw (X := fun i => Function.eval i) ?_ ?_
  · intro i
    refine ⟨(measurePreserving_eval μ i).aemeasurable, ?_⟩
    rw [(measurePreserving_eval μ i).map_eq]
    infer_instance
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

instance : IsGaussian (white ι) := by unfold white; infer_instance

end White

section Av

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private theorem extExists : ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f μ →
    L f = ∫ x, f x ∂μ := by
  let p : Submodule ℝ (Ω → ℝ) :=
    { carrier := {f | Integrable f μ}
      add_mem' := fun h₁ h₂ => Integrable.add h₁ h₂
      zero_mem' := integrable_zero _ _ _
      smul_mem' := fun c _ h => Integrable.smul c h }
  let l : p →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f.val x ∂μ
      map_add' := fun f g => integral_add f.prop g.prop
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨L, h⟩ := LinearMap.exists_extend l
  exact ⟨L, fun f hf => DFunLike.congr_fun h ⟨f, hf⟩⟩

def avBase : (Ω → ℝ) →ₗ[ℝ] ℝ := (extExists μ).choose

theorem avBase_eq (f : Ω → ℝ) (hf : Integrable f μ) :
    avBase μ f = ∫ x, f x ∂μ := (extExists μ).choose_spec _ hf

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private def avDual (f : Ω → V) : Module.Dual ℝ (Module.Dual ℝ V) where
  toFun l := avBase μ (fun x => l (f x))
  map_add' _ _ := map_add (avBase μ) _ _
  map_smul' c _ := map_smul (avBase μ) c _

/-- A total linear extension of Bochner expectation on integrable functions
with values in a finite dimensional real vector space. Positivity / change
of variables / etc. will only be used on integrable functions. -/
def av (f : Ω → V) : V := (Module.evalEquiv ℝ V).symm (avDual μ f)

theorem dual_av (f : Ω → V) (l : V →ₗ[ℝ] ℝ) :
    l (av μ f) = avBase μ (fun x => l (f x)) :=
  DFunLike.congr_fun ((Module.evalEquiv ℝ V).apply_symm_apply (avDual μ f)) l

end Av

/-- Polynomial growth, with measurability. Composes even through
nonseparable metric spaces. -/
@[fun_prop]
structure Slow {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (f : E → F) : Prop where
  growth (x₀ : E) : ∃ n : ℕ, ∀ x, dist (f x) (f x₀) ≤ (2 + dist x x₀) ^ n
  onSep (s : Set E) [SecondCountableTopology s] :
    StronglyMeasurable[borel s] (fun x : s => f x)

end OAI.NumberTheory.BSD
