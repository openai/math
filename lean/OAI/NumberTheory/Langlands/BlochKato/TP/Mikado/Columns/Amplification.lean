module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!

# Recording W ⊗ T with basis-independent maps

No choice of tensor product module is needed. We use explicit scalar
action A, balanced evaluation e, and for every finite basis a bijective
column sum.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
open Function

/-- T over field k, W a module with commuting k action, e : T → maps
from W to X. `Columns.Full` presents X by W-columns indexed by a basis
of T, compatibly with taking any basis. -/
structure Columns (R k T W X : Type) [Ring R]
    [Field k] [AddCommGroup T] [Module k T]
    [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X] where
  act : k →+* Module.End R W
  e : T →+ (W →ₗ[R] X)
  balance (a : k) (t) (x) : e (a • t) x = e t (act a x)

namespace Columns

variable {k T W X R : Type} [Ring R]
    [Field k] [AddCommGroup T] [Module k T]
    [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (c : Columns R k T W X)

def sum {I : Type} [Fintype I] (t : I → T) : (I → W) →ₗ[R] X where
  toFun x := ∑ i, c.e (t i) (x i)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

def Full : Prop :=
  FiniteDimensional k T ∧
  ∀ (I : Type) [Fintype I] (b : Module.Basis I k T), Bijective (c.sum b)

/-- Apply a target map. -/
def map {Y : Type} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    Columns R k T W Y where
  act := c.act
  e := {
    toFun t := f ∘ₗ c.e t
    map_zero' := by simp
    map_add' := by simp [LinearMap.comp_add]
  }
  balance a t x := congrArg f (c.balance a t x)

/-- Criterion for injecting: the jointly readable linear observations. -/
def readers : Submodule k (Module.Dual k T) where
  carrier := {f | ∀ (I : Type) [Fintype I] (t : I → T) (x : I → W),
    (∑ i, c.e (t i) (x i)) = 0 →
    (∑ i, c.act (f (t i)) (x i)) = 0}
  zero_mem' := by intro _ _ _ _ _; simp
  add_mem' := by
    intro f g hf hg I _ t x h
    simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
    rw [hf _ t x h, hg _ t x h, add_zero]
  smul_mem' := by
    intro a f hf I _ t x h
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, Module.End.mul_apply]
    rw [← map_sum, hf _ t x h, map_zero]

theorem readers_top [FiniteDimensional k T]
    (h : ∀ t, (∀ f ∈ c.readers, f t = 0) → t = 0) :
    c.readers = ⊤ := by
  have hr : c.readers.dualCoannihilator = ⊥ :=
    bot_unique fun t ht => h t ((Submodule.mem_dualCoannihilator t).mp ht)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := c.readers), hr]
  simp

lemma injective {I : Type} [Fintype I] (t : I → T)
    (ht : LinearIndependent k t) (h : c.readers = ⊤) : Injective (c.sum t) := by
  classical
  obtain ⟨g, hg⟩ := ht.repr.exists_extend
  have g_t (i) : g (t i) = Finsupp.single i 1 := by
    let z : Submodule.span k (Set.range t) :=
      ⟨t i,Submodule.subset_span (Set.mem_range_self i)⟩
    exact (DFunLike.congr_fun hg z).trans (ht.repr_eq_single i z rfl)
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  have mem : Finsupp.lapply i ∘ₗ g ∈ c.readers := by simp only [h]; trivial
  have re := mem _ t x hx
  rw [Finset.sum_eq_single i] at re
  · simpa [g_t] using re
  · intro j _ hne
    simp [g_t, hne]
  · simp

end Columns
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
