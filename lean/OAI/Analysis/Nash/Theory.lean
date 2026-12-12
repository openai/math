module

public import OAI.Analysis.Nash.Basic
public import OAI.Analysis.Nash.AlgebraicGerms
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Theory of complex Nash germs

The theory of complex Nash germs includes algebraicity, uniqueness at independent tuples,
behavior under field automorphisms and derivations, and Nash parametrizations of finite
tuples.
-/

public section

namespace OAI.Analysis.Nash

open Filter Topology

class NashTheory : Prop where
  mem_aclQ {ι : Type} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ} (hf : NashAt x f) :
    f x ∈ aclQ x
  nashAt_of_mem_aclQ {ι : Type} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
      (hf : AnalyticAt ℂ f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ aclQ y) : NashAt x f
  nashAt_of_mem_aclQ_ai {ι : Type} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
      (hf : AnalyticAt ℂ f x)
      (h : ∀ᶠ y in 𝓝 x, AlgebraicIndependent ℚ y → f y ∈ aclQ y) : NashAt x f
  exists_nash_of_mem {ι : Type} [Fintype ι] {x : ι → ℂ} {z : ℂ} (hz : z ∈ aclQ x) :
    ∃ f : (ι → ℂ) → ℂ, NashAt x f ∧ f x = z
  eventuallyEq_of_eq {ι : Type} [Fintype ι] {x : ι → ℂ} {f g : (ι → ℂ) → ℂ}
      (hf : NashAt x f) (hg : NashAt x g)
      (hx : AlgebraicIndependent ℚ x) (h : f x = g x) : f =ᶠ[𝓝 x] g
  eventually_galNear {ι : Type} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
      (hf : NashAt x f) :
    ∀ᶠ (σ : ℂ ≃+* ℂ) in galNear (aclQ x), f (σ ∘ x) = σ (f x)
  derivation_apply {ι : Type} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
      (hf : NashAt x f) (D : Derivation ℚ ℂ ℂ) :
    D (f x) = fderiv ℂ f x (D ∘ x)
  exists_nash {κ : Type} [Fintype κ] (z : κ → ℂ) :
    ∃ (n : ℕ) (p : Fin n → κ), Function.Injective p ∧
      AlgebraicIndependent ℚ (z ∘ p) ∧
      ∃ f : (Fin n → ℂ) → κ → ℂ,
        NashAt (z ∘ p) f ∧ f (z ∘ p) = z ∧ ∀ w i, f w (p i) = w i
  exists_extend_nash {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℂ}
      (hx : AlgebraicIndependent ℚ x) (z : κ → ℂ) :
    ∃ (n : ℕ) (p : Fin n → κ), Function.Injective p ∧
      AlgebraicIndependent ℚ (Sum.elim x (z ∘ p)) ∧
      ∃ f : (ι ⊕ Fin n → ℂ) → κ → ℂ,
        NashAt (Sum.elim x (z ∘ p)) f ∧ f (Sum.elim x (z ∘ p)) = z ∧
          ∀ w i, f w (p i) = w (.inr i)

export NashTheory (nashAt_of_mem_aclQ nashAt_of_mem_aclQ_ai exists_nash_of_mem
  exists_nash exists_extend_nash)

namespace NashAt

export NashTheory (mem_aclQ eventuallyEq_of_eq eventually_galNear derivation_apply)

end NashAt

end OAI.Analysis.Nash
