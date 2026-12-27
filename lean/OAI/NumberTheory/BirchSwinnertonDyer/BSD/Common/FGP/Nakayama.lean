module

import Mathlib.NumberTheory.Padics.ProperSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TowerLimit
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Module.Compact

/-!
# Separatedness, completeness and finite generation

A p-adic module is finitely generated if and only if it is separated
with finite reduction modulo p. The backward direction uses compactness
of a finite free module mapping onto the reduction.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP

open Function

variable (p : Nat.Primes)
  {A : Type*} [AddCommGroup A] [Module ℤ_[p] A]

section
variable [Module.Finite ℤ_[p] A]

lemma sep (x : A) (h : ∀ n, ModPow.mk p n x = 0) : x = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hp : (p : ℤ_[p]) ∈ I := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  change x ∈ (⊥ : Submodule ℤ_[p] A)
  rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.IsMaximal.ne_top inferInstance),
    Submodule.mem_iInf]
  intro n
  obtain ⟨y,hy⟩ := (ModPow.mk_eq_zero ..).mp (h n)
  rw [← hy, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) trivial

lemma ext {x y : A} (h : ∀ n, ModPow.mk p n x = ModPow.mk p n y) : x = y :=
  sub_eq_zero.mp (sep p _ fun n ↦ by rw [map_sub, h, sub_self])

variable (A)

lemma compact [TopologicalSpace A] [IsModuleTopology ℤ_[p] A] : CompactSpace A :=
  letI := _root_.IsModuleTopology.isTopologicalAddGroup ℤ_[p] A
  Module.Finite.compactSpace ℤ_[p] A

/-- A finite type module identifies with the limit of its reductions. -/
lemma towerLimit :
    IsTowerLimit (fun n ↦ ModPow.desc (Nat.le_succ n)) (fun n (x : A) ↦ ModPow.mk p n x) := by
  let := moduleTopology ℤ_[p] A
  have := compact p A
  exact .of_compact (fun _ _ ↦ ModPow.desc_mk ..) (ext p)
    (fun n ↦ ModPow.mk_surjective p n) (fun n ↦ ModPow.continuous_mk p n)

variable [TopologicalSpace A] [IsModuleTopology ℤ_[p] A]

lemma continuous_iff {B : Type*} [TopologicalSpace B] (f : B → A) :
    Continuous f ↔ ∀ n, Continuous (ModPow.mk p n ∘ f) :=
  letI := compact p A
  (towerLimit p A).continuous_iff (fun n ↦ ModPow.continuous_mk p n) f

include p in
lemma t2Space : T2Space A := by
  let := compact p A
  have hc : Continuous (fun x : A ↦ fun n ↦ ModPow.mk p n x) :=
    continuous_pi fun n ↦ ModPow.continuous_mk p n
  exact (hc.isClosedEmbedding (towerLimit p A).injective).isEmbedding.t2Space

end

section
variable {B : Type*} [AddCommGroup B] [Module ℤ_[p] B]
  (f : B →ₗ[ℤ_[p]] A) (h : Surjective (ModPow.mk p 1 ∘ f))

include h

lemma exists_approx (n : ℕ) (x : A) :
    ∃ y, ModPow.mk p n (f y) = ModPow.mk p n x := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, eq_comm, ModPow.mk_eq_zero]
    exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨a,ha⟩ := (ModPow.mk_eq_mk ..).mp hy.symm
    obtain ⟨z,hz⟩ := h (ModPow.mk p 1 a)
    obtain ⟨b,hb⟩ := (ModPow.mk_eq_mk ..).mp hz.symm
    rw [pow_one] at hb
    refine ⟨y + p.val ^ n • z, ?_⟩
    rw [eq_comm, ModPow.mk_eq_mk]
    refine ⟨b, ?_⟩
    rw [map_add, map_nsmul, ← sub_sub, ← ha, ← smul_sub, ← hb, pow_succ, mul_smul]

lemma surjective_of_modPow [Module.Finite ℤ_[p] B]
    (hsep : ∀ x : A, (∀ n, ModPow.mk p n x = 0) → x = 0) :
    Surjective f := by
  intro x
  let := moduleTopology ℤ_[p] B
  have := compact p B
  let s (n) := {y | ModPow.mk p n (f y) = ModPow.mk p n x}
  have hd (n) : s (n+1) ⊆ s n := by
    intro y hy
    simpa [s] using congrArg (ModPow.desc (Nat.le_succ n)) hy
  have hc (n) : IsClosed (s n) :=
    isClosed_eq
      (IsModuleTopology.continuous_of_linearMap ((ModPow.mkₗ p n).comp f)) continuous_const
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd (fun n ↦ exists_approx p f h n x) (hc 0).isCompact hc
  exact ⟨y, sub_eq_zero.mp (hsep _ fun n ↦
    (map_sub ..).trans (sub_eq_zero.mpr (Set.mem_iInter.mp hy n)))⟩

end

variable (A)

/-- Finite generation from separation and finite reduction. -/
lemma finite_of_modPow (hf : Finite (ModPow p 1 A))
    (hsep : ∀ x : A, (∀ n, ModPow.mk p n x = 0) → x = 0) :
    Module.Finite ℤ_[p] A := by
  choose x hx using ModPow.mk_surjective p 1 (A := A)
  let S := Submodule.span ℤ_[p] (Set.range x)
  have : Module.Finite ℤ_[p] S :=
    Module.Finite.span_of_finite _ (Set.finite_range x)
  have hs : Surjective (ModPow.mk p 1 ∘ S.subtype) :=
    fun a ↦ ⟨⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩, hx a⟩
  exact .of_surjective S.subtype (surjective_of_modPow p S.subtype hs hsep)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP
