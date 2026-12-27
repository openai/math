module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo.Two

/-!
# Frobenius equations

A relation in the endomorphism ring of a one-dimensional
abelian variety over a finite field of order `q`, and its
effect on a nonzero vector, enough to pin down the trace
in any two-dimensional realization with determinant `q`.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale

open Module Polynomial

variable (q : ℕ) (a : ℤ)

def Law {R : Type*} [Ring R] (F : R) : Prop :=
  F^2 - (a : R) * F + q = 0

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def Echo (F : M → M) : Prop :=
  ∃ x, x ≠ 0 ∧ F (F x) - a • F x + q • x = 0

variable {q a}

lemma Law.map {R S : Type*} [Ring R] [Ring S] {F : R}
    (h : Law q a F) (f : R →+* S) :
    Law q a (f F) := by
  simpa [Law] using congrArg f h

variable {k : Type*} [Field k] [Module k M] {F : End k M}

lemma Law.echo (h : Law q a F) [Nontrivial M] {G : N → N}
    {A : Type*} [FunLike A M N] [AddMonoidHomClass A M N]
    (f : A) (hi : Function.Injective f) (hf : ∀ y, G (f y) = f (F y)) :
    Echo q a G := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  refine ⟨f x, (map_ne_zero_iff f hi).mpr hx, ?_⟩
  rw [hf, hf, ← map_zsmul, ← map_nsmul, ← map_sub, ← map_add]
  simpa [sq] using congrArg f (LinearMap.congr_fun h x)

variable [Module.Finite k M]

lemma ch_two (hd : finrank k M = 2) (F : End k M) :
    F^2 - (LinearMap.trace k M F) • F + (LinearMap.det F) • 1 = 0 := by
  have h := LinearMap.aeval_self_charpoly F
  rw [GaleTwo.charpoly_two _ hd, map_add, map_sub, map_pow, map_mul,
      aeval_X, aeval_C, aeval_C, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one] at h
  exact h

lemma Echo.trace (hd : finrank k M = 2) (he : LinearMap.det F = q)
    (hi : Function.Injective F) (h : Echo q a F) :
    LinearMap.trace k M F = (a : k) := by
  obtain ⟨x,hx,h⟩ := h
  apply smul_left_injective k (show F x ≠ 0 from (map_ne_zero_iff F hi).mpr hx)
  have r := LinearMap.congr_fun (ch_two hd F) x
  rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      sq, End.mul_apply, he, End.one_apply, Nat.cast_smul_eq_nsmul] at r
  dsimp only
  rw [Int.cast_smul_eq_zsmul]
  exact sub_right_inj.mp (add_right_cancel (r.trans h.symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale
