module
public import OAI.NumberTheory.BSD.C05.Gauss.Defs

/-!
# Linearity of av

Lemmas rewrite av through linear operations even on non-integrable
expressions; positivity and integral-comparisons restricted to integrables.
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

section Module

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem via_dual {x y : U} (h : ∀ l : U →ₗ[ℝ] ℝ, l x = l y) : x = y := by
  apply (Module.evalEquiv ℝ U).injective
  exact LinearMap.ext h

theorem av_congr {μ : Measure Ω} {f g : Ω → U} (h : ∀ x, f x = g x) :
    av μ f = av μ g :=
  congrArg _ (funext h)

theorem av_lm (L : U →ₗ[ℝ] V) (f : Ω → U) :
    av μ (fun x => L (f x)) = L (av μ f) := by
  apply via_dual
  intro l
  rw [dual_av, ← LinearMap.comp_apply, dual_av]; rfl

@[simp]
theorem av_add (f g : Ω → U) :
    av μ (fun x => f x + g x) = av μ f + av μ g := by
  apply via_dual
  intro l
  rw [map_add, dual_av, dual_av, dual_av, ← map_add]
  simp [Pi.add_def]

@[simp]
theorem av_smul (c : ℝ) (f : Ω → U) : av μ (fun x => c • f x) = c • av μ f :=
  av_lm _ (LinearMap.lsmul ℝ U c) _

@[expose]
def avLinear : (Ω → U) →ₗ[ℝ] U where
  toFun := av μ
  map_add' := av_add μ
  map_smul' := av_smul μ

@[simp] theorem avLinear_apply (f : Ω → U) : avLinear μ f = av μ f := rfl

@[simp] theorem av_zero : av μ (fun _ => (0 : U)) = 0 :=
  map_zero (avLinear μ)

@[simp] theorem av_neg (f : Ω → U) : av μ (fun x => -f x) = -av μ f :=
  map_neg (avLinear μ) _

@[simp] theorem av_sub (f g : Ω → U) : av μ (fun x => f x - g x) = av μ f - av μ g :=
  map_sub (avLinear μ) _ _

@[simp] theorem av_smul_const (f : Ω → ℝ) (x : U) :
    av μ (fun a => f a • x) = av μ f • x :=
  av_lm _ ((LinearMap.lsmul ℝ U).flip x) _

@[simp] theorem av_const_mul (c : ℝ) (f : Ω → ℝ) :
    av μ (fun x => c * f x) = c * av μ f :=
  av_smul μ _ _

@[simp] theorem av_mul_const (f : Ω → ℝ) (c : ℝ) :
    av μ (fun x => f x * c) = av μ f * c :=
  av_smul_const μ _ _

@[simp] theorem av_div_const (f : Ω → ℝ) (c : ℝ) :
    av μ (fun x => f x / c) = av μ f / c := by
  simp [div_eq_mul_inv]

@[simp] theorem av_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → U) :
    av μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av μ (f i) := by
  simp_rw [← Finset.sum_apply]
  exact map_sum (avLinear μ) _ _

theorem av_const_finite [IsFiniteMeasure μ] (x : U) :
    av μ (fun _ => x) = μ.real Set.univ • x := by
  apply via_dual
  intro l
  rw [dual_av, avBase_eq μ _ (integrable_const _), integral_const, map_smul]

@[simp] theorem av_const [IsProbabilityMeasure μ] (x : U) :
    av μ (fun _ => x) = x := by simp [av_const_finite]

omit [FiniteDimensional ℝ V] in
theorem av_lm₂ {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (f : Ω → U) (v : V) :
    av μ (fun x => B (f x) v) = B (av μ f) v :=
  av_lm _ (B.flip v) _

theorem av_apply {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (f : Ω → ∀ i, V i) (i : ι) :
    av μ f i = av μ (fun x => f x i) :=
  (av_lm μ (LinearMap.proj (R := ℝ) (φ := V) i) f).symm

theorem av_apply_lm (f : Ω → U →ₗ[ℝ] V) (x : U) :
    av μ f x = av μ (fun a => f a x) :=
  (av_lm₂ μ (LinearMap.id : _ →ₗ[ℝ] (U →ₗ[ℝ] V)) f x).symm

@[simp] theorem av_fst (f : Ω → U × V) :
    (av μ f).1 = av μ (fun x => (f x).1) :=
  (av_lm _ (LinearMap.fst ℝ U V) _).symm

@[simp] theorem av_snd (f : Ω → U × V) :
    (av μ f).2 = av μ (fun x => (f x).2) :=
  (av_lm _ (LinearMap.snd ℝ U V) _).symm

@[simp] theorem av_prod (f : Ω → U) (g : Ω → V) :
    av μ (fun x => (f x, g x)) = (av μ f, av μ g) := by
  ext <;> simp

end Module

section Inner

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

@[simp] theorem av_inner_const (f : Ω → E) (x : E) :
    av μ (fun a => inner ℝ (f a) x) = inner ℝ (av μ f) x :=
  av_lm₂ _ (innerₗ E) _ _

@[simp] theorem av_const_inner (x : E) (f : Ω → E) :
    av μ (fun a => inner ℝ x (f a)) = inner ℝ x (av μ f) :=
  av_lm _ (innerₗ E x) _

end Inner

theorem av_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure Ω} {f : Ω → E} (hf : Integrable f μ) :
    av μ f = ∫ x, f x ∂μ := by
  apply via_dual
  intro l
  rw [dual_av, avBase_eq]
  · exact l.toContinuousLinearMap.integral_comp_comm hf
  · exact l.toContinuousLinearMap.integrable_comp hf

end OAI.NumberTheory.BSD
