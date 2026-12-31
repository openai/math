module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integrals with values in an algebraic vector space

For locally constant compactly supported functions (and other functions with
finite-dimensional range), e.g., in smooth representation theory. Use evaluation
against all algebraic linear functionals. No topology on the vector space.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace OAI.MeasureTheory.Langlands

variable {X : Type*} [MeasurableSpace X]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

/-- An algebraic weak integral and integrability against every linear functional. -/
structure HasWeakIntegral (μ : Measure X) (f : X → V) (v : V) : Prop where
  integrable (l : V →ₗ[ℂ] ℂ) : Integrable (fun x => l (f x)) μ
  eval (l : V →ₗ[ℂ] ℂ) : l v = ∫ x, l (f x) ∂μ

/-- Existence of the weak integral (including integrability). -/
def WeakIntegrable (μ : Measure X) (f : X → V) : Prop :=
  ∃ v, HasWeakIntegral μ f v

open Classical in
def weakIntegral (μ : Measure X) (f : X → V) : V :=
  if h : WeakIntegrable μ f then h.choose else 0

variable {μ : Measure X} {f g : X → V} {v w : V}

lemma WeakIntegrable.hasWeakIntegral (h : WeakIntegrable μ f) :
    HasWeakIntegral μ f (weakIntegral μ f) := by
  rw [weakIntegral, dite_eq_left h]
  exact h.choose_spec

namespace HasWeakIntegral

lemma weakIntegrable (h : HasWeakIntegral μ f v) : WeakIntegrable μ f := ⟨_,h⟩

lemma unique (h : HasWeakIntegral μ f v) (h' : HasWeakIntegral μ f w) : v = w :=
  Module.eval_apply_injective ℂ (LinearMap.ext (fun l => (h.eval l).trans (h'.eval l).symm))

lemma weakIntegral_eq (h : HasWeakIntegral μ f v) : weakIntegral μ f = v :=
  h.weakIntegrable.hasWeakIntegral.unique h

lemma map (h : HasWeakIntegral μ f v) (T : V →ₗ[ℂ] W) :
    HasWeakIntegral μ (fun x => T (f x)) (T v) :=
  ⟨fun l => h.integrable (l.comp T), fun l => h.eval (l.comp T)⟩

lemma add (h : HasWeakIntegral μ f v) (h' : HasWeakIntegral μ g w) :
    HasWeakIntegral μ (fun x => f x + g x) (v + w) where
  integrable l := by simp only [map_add]; exact (h.integrable l).add (h'.integrable l)
  eval l := by
    simp only [map_add]
    rw [h.eval, h'.eval, integral_add (h.integrable l) (h'.integrable l)]

lemma smul (h : HasWeakIntegral μ f v) (c : ℂ) :
    HasWeakIntegral μ (fun x => c • f x) (c • v) :=
  h.map (c • LinearMap.id)

lemma zero : HasWeakIntegral μ (fun _ => (0 : V)) 0 := ⟨by simp, by simp⟩

end HasWeakIntegral

namespace WeakIntegrable

lemma integrable (h : WeakIntegrable μ f) (l : V →ₗ[ℂ] ℂ) :
    Integrable (fun x => l (f x)) μ :=
  h.hasWeakIntegral.integrable _

lemma eval (h : WeakIntegrable μ f) (l : V →ₗ[ℂ] ℂ) :
    l (weakIntegral μ f) = ∫ x, l (f x) ∂μ :=
  h.hasWeakIntegral.eval _

lemma of_finiteDimensional [FiniteDimensional ℂ V]
    (h : ∀ l : V →ₗ[ℂ] ℂ, Integrable (fun x => l (f x)) μ) : WeakIntegrable μ f := by
  let T : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun l => ∫ x, l (f x) ∂μ
      map_add' := fun l m => integral_add (h l) (h m)
      map_smul' := fun c l => integral_smul c _ }
  obtain ⟨v,hv⟩ := (Module.evalEquiv ℂ V).surjective T
  exact ⟨v,h, DFunLike.congr_fun hv⟩

lemma map (h : WeakIntegrable μ f) (T : V →ₗ[ℂ] W) :
    WeakIntegrable μ (fun x => T (f x)) :=
  (h.hasWeakIntegral.map T).weakIntegrable

lemma of_mem (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (hs : ∀ x, f x ∈ S) (h : ∀ l : V →ₗ[ℂ] ℂ, Integrable (fun x => l (f x)) μ) :
    WeakIntegrable μ f := by
  have hh : WeakIntegrable μ (fun x => (⟨f x,hs x⟩ : S)) := of_finiteDimensional (by
    intro l
    obtain ⟨l',hl⟩ := l.exists_extend
    rw [← hl]
    exact h l')
  exact hh.map S.subtype

lemma of_range_finite (hf : (Set.range f).Finite)
    (h : ∀ l : V →ₗ[ℂ] ℂ, Integrable (fun x => l (f x)) μ) : WeakIntegrable μ f := by
  let := FiniteDimensional.span_of_finite ℂ hf
  exact of_mem (Submodule.span ℂ (Set.range f))
    (fun x => Submodule.subset_span (Set.mem_range_self x)) h

lemma of_isLocallyConstant [TopologicalSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasureOnCompacts μ] (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    WeakIntegrable μ f := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  apply of_range_finite
  · have hi : (f '' tsupport f).Finite := (hc.image hf.continuous).finite_of_discrete
    apply (hi.insert 0).subset
    rintro _ ⟨x,rfl⟩
    exact or_iff_not_imp_left.mpr (fun hn => ⟨x, subset_closure hn,rfl⟩)
  · intro l
    exact (hf.comp l).continuous.integrable_of_hasCompactSupport (hc.comp_left (map_zero l))

end WeakIntegrable

lemma weakIntegral_map (h : WeakIntegrable μ f) (T : V →ₗ[ℂ] W) :
    weakIntegral μ (fun x => T (f x)) = T (weakIntegral μ f) :=
  (h.hasWeakIntegral.map T).weakIntegral_eq

lemma weakIntegral_add (h : WeakIntegrable μ f) (h' : WeakIntegrable μ g) :
    weakIntegral μ (fun x => f x + g x) = weakIntegral μ f + weakIntegral μ g :=
  (h.hasWeakIntegral.add h'.hasWeakIntegral).weakIntegral_eq

lemma weakIntegral_smul (h : WeakIntegrable μ f) (c : ℂ) :
    weakIntegral μ (fun x => c • f x) = c • weakIntegral μ f :=
  (h.hasWeakIntegral.smul c).weakIntegral_eq

lemma weakIntegral_zero : weakIntegral μ (fun _ => (0 : V)) = 0 :=
  HasWeakIntegral.zero.weakIntegral_eq

lemma weakIntegral_mem (h : WeakIntegrable μ f) (S : Submodule ℂ V) (hs : ∀ x, f x ∈ S) :
    weakIntegral μ f ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change S.mkQ _ = _
  rw [← weakIntegral_map h, show (fun x => S.mkQ (f x)) = fun _ => 0 from
    funext fun x => (Submodule.Quotient.mk_eq_zero _).mpr (hs x), weakIntegral_zero]

end OAI.MeasureTheory.Langlands
