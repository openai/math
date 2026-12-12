module

public import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exponential-minus-one factorization at nilpotents

Compare Mathlib.Nilpotent.Exp, OAI.NumberTheory.Transcendence.Groups.Structure.NilExp.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence
open Matrix

open NormedSpace

lemma exp_factor {n : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ} (h : IsNilpotent N) :
    ∃ U : Matrix n n ℂ, IsUnit U ∧ Commute N U ∧ exp N - 1 = N * U := by
  obtain ⟨k,hk⟩ := h
  let Y := ∑ j ∈ Finset.range k, ((j+1+1).factorial : ℂ)⁻¹ • N ^ j
  have c : Commute N Y :=
    Commute.sum_right _ _ _ (fun _ _ => ((Commute.refl N).pow_right _).smul_right _)
  have t : IsNilpotent (N * Y) := ⟨k,by rw [c.mul_pow,hk,zero_mul]⟩
  refine ⟨1 + N * Y,t.isUnit_one_add,(Commute.one_right _).add_right
    ((Commute.refl N).mul_right c),?_⟩
  rw [OAI.NumberTheory.Transcendence.Grid.exp_of_pow_zero ℂ
      (show N^(k+2)=0 by rw [pow_add,hk,zero_mul]),
    Finset.sum_range_succ', Finset.sum_range_succ',add_comm (∑ _ ∈ _,_) _]
  simp [mul_add,Y,Finset.mul_sum,pow_succ']

variable {n : Type} [DecidableEq n] [Fintype n] {N : Matrix n n ℂ}

lemma exp_fixed_iff (h : IsNilpotent N) {m : Type} (L : Matrix m n ℂ) :
    L * exp N = L ↔ L * N = 0 := by
  obtain ⟨U,⟨u,rfl⟩,_,e⟩ := exp_factor h
  rw [← sub_eq_zero,← L.mul_one,Matrix.mul_assoc, one_mul,
    ← Matrix.mul_sub,e,← Matrix.mul_assoc]
  constructor
  · intro eq
    have h := congrArg (fun x => x * u⁻¹.val) eq
    simpa [Matrix.mul_assoc] using h
  · intro eq; rw [Matrix.mul_one] at eq
    rw [eq,Matrix.zero_mul]

lemma exp_mulVec_pow_iff (h : IsNilpotent N) (k : ℕ) (x : n → ℂ) :
    (exp N - 1)^k *ᵥ x = 0 ↔ N^k *ᵥ x = 0 := by
  obtain ⟨U,u,c,e⟩ := exp_factor h
  rw [e,c.eq,c.symm.mul_pow,← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr (u.pow k)).eq_iff' (mulVec_zero _)

lemma exp_image_iff (h : IsNilpotent N) (x : n → ℂ) :
    (∃ y, (exp N - 1) *ᵥ y = x) ↔ ∃ y, N *ᵥ y = x := by
  obtain ⟨U,u,_,e⟩ := exp_factor h
  rw [e]
  simp_rw [← mulVec_mulVec]
  symm
  exact (mulVec_surjective_iff_isUnit.mpr u).exists
