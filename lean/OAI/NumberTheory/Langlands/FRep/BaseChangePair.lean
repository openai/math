module

public import OAI.NumberTheory.Langlands.FRep.FiniteCocycles
import OAI.NumberTheory.Langlands.FRep.BaseChangeInjective
import OAI.NumberTheory.Langlands.FRep.BaseChangeSurjective
import Mathlib.RingTheory.Flat.Basic

/-!
# Pairs of subspaces compatible with coefficient extension
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E]
    {L : Type} [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    {X : FRep E G}

/-- The preimage of `n` under the canonical map is exactly `L ⊗ m`. -/
@[expose] def BaseChangePair (m : Submodule E X.H1) (n : Submodule L (X.baseChange L).H1) : Prop :=
  ∀ z, X.baseChangeH1 L z ∈ n ↔ z ∈ m.baseChange L

variable {m : Submodule E X.H1} {n : Submodule L (X.baseChange L).H1}

lemma BaseChangePair.extend_mem (h : BaseChangePair m n) (c : X.H1) :
    X.extendH1 L c ∈ n ↔ c ∈ m := by
  simpa [one_tmul_mem_baseChange_iff] using h ((1 : L) ⊗ₜ[E] c)

variable [CompleteSpace E]

def FiniteCocycles.equivH1 (hf : X.FiniteCocycles L) :
    L ⊗[E] X.H1 ≃ₗ[L] (X.baseChange L).H1 :=
  LinearEquiv.ofBijective (X.baseChangeH1 L)
    ⟨X.injective_baseChangeH1 L, hf.surjective_baseChangeH1⟩

lemma FiniteCocycles.equivH1_apply (hf : X.FiniteCocycles L) (z) :
    hf.equivH1 z = X.baseChangeH1 L z := by rfl

/-- Canonical isomorphism under finite coefficients. -/
def BaseChangePair.equiv (h : BaseChangePair m n) (hf : X.FiniteCocycles L) :
    L ⊗[E] m ≃ₗ[L] n := by
  let f := m.subtype.baseChange L
  have hinj : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap _ m.subtype_injective
  let g := X.baseChangeH1 L ∘ₗ f
  have mem (x) : g x ∈ n := (h _).mpr ⟨x,rfl⟩
  refine LinearEquiv.ofBijective (g.codRestrict n mem) ⟨?_,?_⟩
  · intro x y e
    exact hinj (X.injective_baseChangeH1 L (congrArg Subtype.val e))
  · intro y
    obtain ⟨z,hz⟩ := hf.surjective_baseChangeH1 y.val
    obtain ⟨w,rfl⟩ := (h z).mp (hz.symm ▸ y.property)
    exact ⟨w,Subtype.ext hz⟩

lemma BaseChangePair.equiv_apply (h : BaseChangePair m n) (hf : X.FiniteCocycles L)
    (z) : (h.equiv hf z).val = X.baseChangeH1 L (m.subtype.baseChange L z) := by rfl

end OAI.NumberTheory.Langlands.FRep
