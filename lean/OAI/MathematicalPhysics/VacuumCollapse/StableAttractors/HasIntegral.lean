module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bundling integrability and integral

For integral computations it can be convenient to carry the integrability
and the value together, as in `HasSum`. Here the value is simply the
Bochner integral, so use complete spaces as usual.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory Filter

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrable with prescribed integral. -/
structure HasIntegral (μ : Measure α) (f : α → E) (x : E) : Prop where
  int : Integrable f μ
  eq : (∫ a, f a ∂μ) = x

variable {μ : Measure α} {ν : Measure β} {f g : α → E} {x y : E}

lemma HasIntegral.Extensions.MeasureTheory.Integrable.hasIntegral (hf : Integrable f μ) :
    HasIntegral μ f (∫ a, f a ∂μ) := ⟨hf, rfl⟩

namespace HasIntegral

lemma unique (h : HasIntegral μ f x) (h' : HasIntegral μ f y) : x = y :=
  h.eq.symm.trans h'.eq

lemma congr (h : HasIntegral μ f x) (he : f =ᵐ[μ] g) : HasIntegral μ g x :=
  ⟨h.int.congr he, (integral_congr_ae he.symm).trans h.eq⟩

lemma trans (h : HasIntegral μ f x) (he : x = y) : HasIntegral μ f y := he ▸ h

lemma zero : HasIntegral μ (fun _ => (0 : E)) 0 :=
  ⟨integrable_zero .., integral_zero ..⟩

lemma const [CompleteSpace E] [IsFiniteMeasure μ] (x : E) :
    HasIntegral μ (fun _ => x) (μ.real Set.univ • x) :=
  ⟨integrable_const x, integral_const x⟩

lemma add (hf : HasIntegral μ f x) (hg : HasIntegral μ g y) :
    HasIntegral μ (fun a => f a + g a) (x+y) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eq, hg.eq]⟩

lemma sub (hf : HasIntegral μ f x) (hg : HasIntegral μ g y) :
    HasIntegral μ (fun a => f a - g a) (x-y) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eq, hg.eq]⟩

lemma neg (hf : HasIntegral μ f x) : HasIntegral μ (fun a => -f a) (-x) :=
  ⟨hf.int.neg, by rw [integral_neg, hf.eq]⟩

lemma smul (c : ℝ) (hf : HasIntegral μ f x) :
    HasIntegral μ (fun a => c • f a) (c • x) :=
  ⟨hf.int.smul c, by rw [integral_smul, hf.eq]⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → α → E} {x : ι → E}
    (h : ∀ i ∈ s, HasIntegral μ (f i) (x i)) :
    HasIntegral μ (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, x i) :=
  ⟨integrable_finsetSum _ (fun i hi => (h i hi).int),
    (integral_finsetSum _ (fun i hi => (h i hi).int)).trans
      (Finset.sum_congr rfl fun i hi => (h i hi).eq)⟩

lemma clm [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) (h : HasIntegral μ f x) :
    HasIntegral μ (fun a => A (f a)) (A x) :=
  ⟨A.integrable_comp h.int, by rw [← h.eq, A.integral_comp_comm h.int]⟩

lemma smul_right [CompleteSpace E] {r : α → ℝ} {c : ℝ} (h : HasIntegral μ r c) (x : E) :
    HasIntegral μ (fun a => r a • x) (c • x) :=
  h.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

lemma comp {f : β → E} (h : HasIntegral ν f x) {p : α → β} (hp : MeasurePreserving p μ ν) :
    HasIntegral μ (fun a => f (p a)) x := by
  refine ⟨(hp.integrable_comp h.int.aestronglyMeasurable).mpr h.int, ?_⟩
  rw [← h.eq, ← hp.map_eq, integral_map hp.measurable.aemeasurable]
  rw [hp.map_eq]
  exact h.int.aestronglyMeasurable

lemma add_measure {μ₁ μ₂ : Measure α} (h₁ : HasIntegral μ₁ f x) (h₂ : HasIntegral μ₂ f y) :
    HasIntegral (μ₁ + μ₂) f (x+y) :=
  ⟨h₁.int.add_measure h₂.int, by rw [integral_add_measure h₁.int h₂.int, h₁.eq, h₂.eq]⟩

lemma smul_measure {c : ENNReal} (h : HasIntegral μ f x) (hc : c ≠ ⊤) :
    HasIntegral (c • μ) f (c.toReal • x) :=
  ⟨h.int.smul_measure hc, by rw [integral_smul_measure, h.eq]⟩

lemma norm_le (h : HasIntegral μ f x) : ‖x‖ ≤ ∫ a, ‖f a‖ ∂μ := by
  rw [← h.eq]
  exact norm_integral_le_integral_norm _

variable [SFinite μ] [SFinite ν] {f : α × β → E}

lemma left (h : HasIntegral (μ.prod ν) f x) :
    HasIntegral μ (fun a => ∫ b, f (a, b) ∂ν) x :=
  ⟨h.int.integral_prod_left, (integral_prod _ h.int).symm.trans h.eq⟩

lemma right (h : HasIntegral (μ.prod ν) f x) :
    HasIntegral ν (fun b => ∫ a, f (a, b) ∂μ) x :=
  ⟨h.int.integral_prod_right, (integral_prod_symm _ h.int).symm.trans h.eq⟩

lemma of_left (hint : Integrable f (μ.prod ν))
    (h : HasIntegral μ (fun a => ∫ b, f (a, b) ∂ν) x) : HasIntegral (μ.prod ν) f x :=
  ⟨hint, (integral_prod _ hint).trans h.eq⟩

lemma of_right (hint : Integrable f (μ.prod ν))
    (h : HasIntegral ν (fun b => ∫ a, f (a, b) ∂μ) x) : HasIntegral (μ.prod ν) f x :=
  ⟨hint, (integral_prod_symm _ hint).trans h.eq⟩

end HasIntegral

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
