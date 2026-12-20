module

public import OAI.NumberTheory.BSD.AG.Coh.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Tactic.Ring

/-!
# Euler characteristic

Vanishing, finiteness, and Euler additivity for a short exact sequence of
sheaves, via elementary manipulations with its LES.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open Function Module

namespace Exact

section
variable {M N P : Type*} {G : Type*}

theorem surjective [Zero P] {f : M → N} {g : N → P}
    (h : Function.Exact f g) (hP : Subsingleton P) : Surjective f :=
  fun y ↦ (h y).mp (hP.elim _ _)

theorem subsingleton [Zero P] {f : M → N} {g : N → P}
    (h : Function.Exact f g) (hM : Subsingleton M) (hP : Subsingleton P) :
    Subsingleton N :=
  (surjective h hP).subsingleton

theorem injective [AddGroup N] [AddGroup P] [FunLike G N P] [AddMonoidHomClass G N P]
    {f : M → N} {g : G} (h : Function.Exact f g) (hM : Subsingleton M) :
    Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (h y).mp hy
  obtain ⟨x₀,hx₀⟩ := (h 0).mp (map_zero _)
  rwa [hM.elim x x₀]
end

section

variable {K M N P : Type*} [Field K]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module K M] [Module K N] [Module K P]

theorem finite (f : M →ₗ[K] N) (g : N →ₗ[K] P) (h : Function.Exact f g)
    (hM : Module.Finite K M) (hP : Module.Finite K P) : Module.Finite K N :=
  .of_exact (Function.Exact.iff_linearMap_rangeRestrict.mp h) g.surjective_rangeRestrict

end

end Exact

namespace Sh

variable {X Y : Space} {M N P : Sh X}

structure FiniteCoh (K : Type) [Field K] [Over K X] (M : Sh X) : Prop where
  finite (n : ℕ) : Module.Finite K (M.H n)
  bounded : ∃ d, ∀ n > d, Subsingleton (M.H n)

def euler (K : Type) [Field K] [Over K X] (M : Sh X) : ℤ :=
  ∑ᶠ n, (-1)^n * (Module.finrank K (M.H n) : ℤ)

variable {K : Type} [Field K] [Over K X] [Over K Y] {N' : Sh Y}

theorem FiniteCoh.of_injective (h : N'.FiniteCoh K)
    (f : ∀ n, M.H n →ₗ[K] N'.H n) (hf : ∀ n, Injective (f n)) : M.FiniteCoh K where
  finite n := have := h.finite n; Module.Finite.of_injective (f n) (hf n)
  bounded := by
    obtain ⟨d,hd⟩ := h.bounded
    exact ⟨d,fun n hn ↦ have := hd n hn; (hf n).subsingleton⟩

theorem FiniteCoh.of_equiv (h : M.FiniteCoh K) (e : ∀ n, M.H n ≃ₗ[K] N'.H n) :
    N'.FiniteCoh K :=
  h.of_injective (fun n ↦ (e n).symm) (fun n ↦ (e n).symm.injective)

theorem euler_congr (e : ∀ n, M.H n ≃ₗ[K] N'.H n) :
    M.euler K = N'.euler K :=
  finsum_congr fun n ↦ by rw [(e n).finrank_eq]

variable (K) in
theorem euler_eq_sum (d : ℕ) (h : ∀ n > d, Subsingleton (M.H n)) :
    M.euler K = ∑ n ∈ Finset.range (d+1), (-1)^n * (finrank K (M.H n) : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra! hdn
  have := h n hdn
  exact hn (by dsimp only; rw [Module.finrank_zero_of_subsingleton]; simp)

variable (K) in
theorem euler_pure (q : ℕ) (h : ∀ n, n ≠ q → Subsingleton (M.H n)) :
    M.euler K = (-1)^q * (finrank K (M.H q) : ℤ) :=
  finsum_eq_single _ q (fun n hn ↦ by
    have := h n hn
    rw [Module.finrank_zero_of_subsingleton]
    simp)

variable (K) in
theorem Acyclic.euler (h : M.Acyclic) : M.euler K = (finrank K M.Γ : ℤ) := by
  rw [euler_pure K 0 (by rintro (_|n) hn; exact (hn rfl).elim; exact h n), pow_zero, one_mul]
  rfl

theorem Acyclic.finiteCoh (h : M.Acyclic) (hf : Module.Finite K M.Γ) : M.FiniteCoh K where
  finite
    | 0 => hf
    | n+1 => have := h n; inferInstance
  bounded := ⟨0,fun n hn ↦ by cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n => exact h n⟩

variable (K) in
theorem Map.Bijective.euler {φ : Arrow M N} (h : φ.Bijective) :
    M.euler K = N.euler K :=
  euler_congr (fun n ↦ (h.HEquiv n).restrictScalars K)

@[implicit_reducible]
def Map.bH (A : Type) [CommRing A] [Over A X] (φ : Arrow M N) (n : ℕ) :
    M.H n →ₗ[A] N.H n := (φ.LH n).restrictScalars A

@[simp] theorem Map.bH_apply (A : Type) [CommRing A] [Over A X] (φ : Arrow M N)
    {n} (x : M.H n) : φ.bH A n x = φ.H n x := rfl

namespace SES

variable {f : Arrow M N} {g : Arrow N P} (s : SES f g)

@[implicit_reducible]
def bδ (A : Type) [CommRing A] [Over A X] (n : ℕ) :
    P.H n →ₗ[A] M.H (n+1) := (s.δ n).restrictScalars A

@[simp] theorem bδ_apply (A : Type) [CommRing A] [Over A X] {n} (x : P.H n) :
    s.bδ A n x = s.δ n x := rfl

include s

theorem van₁ {n} (hP : Subsingleton (P.H n)) (hN : Subsingleton (N.H (n+1))) :
    Subsingleton (M.H (n+1)) :=
  Exact.subsingleton (s.exact₁ n) hP hN

theorem van₂ {n} (hM : Subsingleton (M.H n)) (hP : Subsingleton (P.H n)) :
    Subsingleton (N.H n) :=
  Exact.subsingleton (s.exact₂ n) hM hP

theorem van₃ {n} (hN : Subsingleton (N.H n)) (hM : Subsingleton (M.H (n+1))) :
    Subsingleton (P.H n) :=
  Exact.subsingleton (s.exact₃ n) hN hM

theorem acyclic₂ (hM : M.Acyclic) (hP : P.Acyclic) : N.Acyclic :=
  fun n ↦ s.van₂ (hM n) (hP n)

theorem acyclic₃ (hM : M.Acyclic) (hN : N.Acyclic) : P.Acyclic :=
  fun n ↦ s.van₃ (hN n) (hM _)

theorem bijective_δ {n} (hN : Subsingleton (N.H n)) (hN' : Subsingleton (N.H (n+1))) :
    Bijective (s.δ n) :=
  ⟨Exact.injective (s.exact₃ n) hN, Exact.surjective (s.exact₁ n) hN'⟩

theorem shift (h : N.Acyclic) (n) : Bijective (s.δ (n+1)) :=
  s.bijective_δ (h _) (h _)

theorem finiteCoh₁ (hN : N.FiniteCoh K) (hP : P.FiniteCoh K) : M.FiniteCoh K where
  finite
    | 0 => have := hN.finite 0; Module.Finite.of_injective (f.bH K 0) s.injective
    | n+1 => Exact.finite (s.bδ K n) (f.bH K _) (s.exact₁ n) (hP.finite _) (hN.finite _)
  bounded := by
    obtain ⟨d,hd⟩ := hN.bounded
    obtain ⟨e,he⟩ := hP.bounded
    refine ⟨max d e + 1, ?_⟩
    rintro (_|n) hn
    · omega
    · exact s.van₁ (he _ (by omega)) (hd _ (by omega))

theorem finiteCoh₂ (hM : M.FiniteCoh K) (hP : P.FiniteCoh K) : N.FiniteCoh K where
  finite n := Exact.finite (f.bH K n) (g.bH K n) (s.exact₂ n) (hM.finite _) (hP.finite _)
  bounded := by
    obtain ⟨d,hd⟩ := hM.bounded
    obtain ⟨e,he⟩ := hP.bounded
    exact ⟨max d e, fun n hn ↦ s.van₂ (hd _ (by omega)) (he _ (by omega))⟩

theorem finiteCoh₃ (hM : M.FiniteCoh K) (hN : N.FiniteCoh K) : P.FiniteCoh K where
  finite n := Exact.finite (g.bH K n) (s.bδ K n) (s.exact₃ n) (hN.finite _) (hM.finite _)
  bounded := by
    obtain ⟨d,hd⟩ := hM.bounded
    obtain ⟨e,he⟩ := hN.bounded
    exact ⟨max d e, fun n hn ↦ s.van₃ (he _ (by omega)) (hd _ (by omega))⟩

theorem euler (hM : M.FiniteCoh K) (hP : P.FiniteCoh K) :
    N.euler K = M.euler K + P.euler K := by
  have hN := s.finiteCoh₂ hM hP
  obtain ⟨d,hd⟩ := hM.bounded
  obtain ⟨e,he⟩ := hP.bounded
  let m := max d e
  have hd' : ∀ n > m, Subsingleton (M.H n) := fun n hn ↦ hd _ (by unfold m at hn; omega)
  have he' : ∀ n > m, Subsingleton (P.H n) := fun n hn ↦ he _ (by unfold m at hn; omega)
  let b (n) := (-1 : ℤ)^n * (finrank K (f.bH K n).ker : ℤ)
  have b₀ : b 0 = 0 := by
    have hi : (f.bH K 0).ker = ⊥ := LinearMap.ker_eq_bot.mpr s.injective
    dsimp only [b]; rw [hi, finrank_bot]; simp
  have b₁ : b (m+1) = 0 := by
    have := hd' (m+1) (by omega)
    dsimp only [b]; rw [Module.finrank_zero_of_subsingleton]; simp
  rw [euler_eq_sum K m (fun n hn ↦ s.van₂ (hd' n hn) (he' n hn)),
    euler_eq_sum K m hd', euler_eq_sum K m he', ← sub_eq_zero,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((Finset.sum_range_sub b (m+1)).trans (by rw [b₀,b₁,sub_self]))
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  have := hM.finite n
  have := hN.finite n
  have := hP.finite n
  have h₁ : Exact (s.bδ K n) (f.bH K (n+1)) := s.exact₁ n
  have h₂ : Exact (f.bH K n) (g.bH K n) := s.exact₂ n
  have h₃ : Exact (g.bH K n) (s.bδ K n) := s.exact₃ n
  dsimp only [b]
  rw [← (f.bH K n).finrank_range_add_finrank_ker,
    ← (g.bH K n).finrank_range_add_finrank_ker,
    ← (s.bδ K n).finrank_range_add_finrank_ker,
    h₁.linearMap_ker_eq, h₂.linearMap_ker_eq, h₃.linearMap_ker_eq, pow_succ]
  push_cast
  ring

end SES
end Sh
end OAI.NumberTheory.BSD.AG
