module

public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian frames foundations

Small public definitions for BSD/C05. In `OAI.NumberTheory.BSD.RADCOM.Gauss`:

* `gauss E` is the canonical centered Gaussian probability for
  `E = ℝ` or types built from it with finite products.
* `avg μ f` is a totally linear average, extending the integral
  on integrable functions into finite-dimensional spaces.
* `Pleasant f` captures regularity (measurement on separable
  ranges, polynomial growth). Closed under composition.
  `Nice μ` spaces integrate all pleasant functions.

See companion files for APIs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss

public section

/-! ### Gaussian spaces -/

/-- Choice of probability measure. Used to build standard Gaussian
products; actual Gaussianity/centering expressed separately by
`Centered` so `gauss E` has few implicit parameters. -/
class Std (E : Type*) [MeasurableSpace E] where
  measure : Measure E
  prob : IsProbabilityMeasure measure

/-- Standard Gaussian in products built from ℝ. -/
@[expose] def gauss (E : Type*) [MeasurableSpace E] [Std E] : Measure E :=
  Std.measure

instance (E : Type*) [MeasurableSpace E] [Std E] :
    IsProbabilityMeasure (gauss E) := Std.prob

instance : Std ℝ where
  measure := gaussianReal 0 1
  prob := inferInstance

theorem gauss_real : gauss ℝ = gaussianReal 0 1 := rfl

section
variable (E F ι : Type*) [MeasurableSpace E] [Std E] [MeasurableSpace F] [Std F]
  [Fintype ι]

instance : Std (E × F) where
  measure := (gauss E).prod (gauss F)
  prob := inferInstance

theorem gauss_prod : gauss (E × F) = (gauss E).prod (gauss F) := rfl

instance : Std (ι → E) where
  measure := Measure.pi fun _ ↦ gauss E
  prob := inferInstance

theorem gauss_pi : gauss (ι → E) = Measure.pi (fun _ ↦ gauss E) := rfl

end

/-- Centered Gaussian. Intended in finite dimensions, or
second-countable Banach spaces. -/
class Centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop where
  isGaussian : IsGaussian μ
  mean_zero : ∫ x : E, x ∂μ = 0

/-! ### Tameness -/

/-- A function of at most polynomial growth,
strongly measurable on each separable subset.
This formulation allows e.g. identity functions and
pairing maps on nonseparable flag spaces. -/
@[fun_prop]
structure Pleasant {X Y : Type*} [PseudoMetricSpace X] [Zero X]
    [PseudoMetricSpace Y] [Zero Y] (f : X → Y) : Prop where
  sm : ∀ s : Set X, TopologicalSpace.IsSeparable s →
    let : MeasurableSpace s := borel s
    StronglyMeasurable (fun x : s ↦ f x)
  growth : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
    ∀ x, dist (f x) 0 ≤ C * (1 + dist x 0) ^ n

/-- Tame measure on a large class of spaces. -/
class Nice {X : Type*} [PseudoMetricSpace X] [Zero X] [MeasurableSpace X]
    (μ : Measure X) : Prop where
  finite : IsFiniteMeasure μ
  borel : BorelSpace X
  sc : SecondCountableTopology X
  moments (n : ℕ) : Integrable (fun x ↦ (1 + dist x 0) ^ n) μ

end

/-! ### Algebraic averages

We first extend the Bochner integral of real-valued functions to a
linear functional on all functions. Then we use the algebraic bidual
to get functorial averages in finite dimensions.
-/

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exBase (μ : Measure Ω) : ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ,
    ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let S : Submodule ℝ (Ω → ℝ) :=
    { carrier := {f | Integrable f μ}
      add_mem' := Integrable.add
      zero_mem' := integrable_zero ..
      smul_mem' := fun c _ ↦ Integrable.smul c }
  let A : S →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f.val x ∂μ
      map_add' := fun f g ↦ integral_add f.property g.property
      map_smul' := fun c f ↦ integral_smul c f.val }
  obtain ⟨L,h⟩ := A.exists_extend
  exact ⟨L, fun f hf ↦ DFunLike.congr_fun h ⟨f,hf⟩⟩

private def base (μ : Measure Ω) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  (exBase μ).choose

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exAvg (μ : Measure Ω) :
    ∃ A : (Ω → E) →ₗ[ℝ] E, FiniteDimensional ℝ E →
      ∀ f (L : E →ₗ[ℝ] ℝ), L (A f) = base μ (fun x ↦ L (f x)) := by
  by_cases h : FiniteDimensional ℝ E
  · let B (f : Ω → E) : Module.Dual ℝ (Module.Dual ℝ E) :=
      { toFun := fun L ↦ base μ (fun x ↦ L (f x))
        map_add' := fun L L' ↦ (base μ).map_add (L ∘ f) (L' ∘ f)
        map_smul' := fun c L ↦ (base μ).map_smul c (L ∘ f) }
    have ba (f) (L) : B f L = base μ (fun x ↦ L (f x)) := rfl
    let B' : (Ω → E) →ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ E) :=
      { toFun := B
        map_add' := fun f g ↦ LinearMap.ext fun L ↦ by
          simp only [ba, Pi.add_apply, map_add, LinearMap.add_apply]
          exact (base μ).map_add (L ∘ f) (L ∘ g)
        map_smul' := fun c f ↦ LinearMap.ext fun L ↦ by
          simp only [ba, Pi.smul_apply, map_smul, LinearMap.smul_apply]
          exact (base μ).map_smul c (L ∘ f) }
    exact ⟨(Module.evalEquiv ℝ E).symm.toLinearMap.comp B',
      fun _ f L ↦ Module.apply_evalEquiv_symm_apply ℝ E L (B f)⟩
  · exact ⟨0, fun h' ↦ False.elim (h h')⟩

/-- Algebraic averaging operator. -/
public def avgLM (μ : Measure Ω) : (Ω → E) →ₗ[ℝ] E :=
  (exAvg μ).choose

/-- Algebraic average. Linear on **all** functions, to spare users
of the frames machinery repeated integrability proofs.

In finite dimensions, functorial in the output module and agrees
with the Bochner integral for integrable functions. No monotonicity,
Fubini, or change-of-variable properties without integrability!
-/
@[expose] public def avg (μ : Measure Ω) (f : Ω → E) : E := avgLM μ f

public theorem avgLM_apply (μ : Measure Ω) (f : Ω → E) :
    avgLM μ f = avg μ f := rfl

variable [FiniteDimensional ℝ E]

private theorem base_eq (μ : Measure Ω) (f : Ω → E) (L : E →ₗ[ℝ] ℝ) :
    L (avg μ f) = base μ (fun x ↦ L (f x)) :=
  (exAvg μ).choose_spec ‹_› f L

public theorem avg_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (μ : Measure Ω) (L : E →ₗ[ℝ] F) (f : Ω → E) :
    avg μ (fun x ↦ L (f x)) = L (avg μ f) := by
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext; intro L'
  exact (base_eq μ _ L').trans (base_eq μ f (L'.comp L)).symm

end

public theorem avg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure Ω} {f : Ω → E} (h : Integrable f μ) :
    avg μ f = ∫ x, f x ∂μ := by
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext; intro L
  change L (avg μ f) = L _
  rw [base_eq]
  let Lc := LinearMap.toContinuousLinearMap L
  exact ((exBase μ).choose_spec _ (Lc.integrable_comp h)).trans
    (Lc.integral_comp_comm h)

end OAI.NumberTheory.BSD.RADCOM.Gauss
