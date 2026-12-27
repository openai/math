module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray

local notation "Ω" => AlgebraicClosure ℚ

variable {I : Type*}


/-- The simultaneous bounded-house and common-denominator condition. -/
def IsBounded (x : I → Ω) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ i (σ : Ω →ₐ[ℚ] ℂ), ‖σ (x i)‖ ≤ C) ∧
  (∃ d : ℤ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d : Ω) * x i))

open IntermediateField in
lemma IsBounded.const (z : Ω) : IsBounded (I := I) (fun _ => z) := by
  let : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  have hz : IsAlgebraic ℚ z := Algebra.IsAlgebraic.isAlgebraic z
  constructor
  · let := adjoin.finiteDimensional hz.isIntegral
    let f := fun σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ => ‖σ (AdjoinSimple.gen ℚ z)‖
    obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
    exact ⟨max 0 C, le_max_left _ _, fun i σ =>
      le_trans (hC (Set.mem_range_self (σ.comp ℚ⟮z⟯.val))) (le_max_right _ _)⟩
  · obtain ⟨d, hd, hd'⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).mpr hz).exists_integral_multiple
    exact ⟨d, hd, fun _ => by simpa [zsmul_eq_mul] using hd'⟩


lemma IsBounded.add {x y : I → Ω} (hx : IsBounded x) (hy : IsBounded y) :
    IsBounded (x + y) := by
  rcases hx with ⟨⟨C,hC,hx⟩,d,hd,id⟩
  rcases hy with ⟨⟨D,hD,hy⟩,e,he,ie⟩
  refine ⟨⟨C+D,add_nonneg hC hD, fun i σ => ?_⟩, d*e, mul_ne_zero hd he, fun i => ?_⟩
  · rw [Pi.add_apply, map_add]
    exact (norm_add_le ..).trans (add_le_add (hx i σ) (hy i σ))
  · rw [Pi.add_apply, Int.cast_mul, mul_add, mul_assoc _ _ (y i), mul_comm (d:Ω) (e:Ω), mul_assoc]
    exact ((isIntegral_intCast (R := ℤ) e).mul (id i)).add ((isIntegral_intCast (R := ℤ) d).mul (ie i))

lemma IsBounded.mul {x y : I → Ω} (hx : IsBounded x) (hy : IsBounded y) :
    IsBounded (x * y) := by
  rcases hx with ⟨⟨C,hC,hx⟩,d,hd,id⟩
  rcases hy with ⟨⟨D,hD,hy⟩,e,he,ie⟩
  refine ⟨⟨C*D,mul_nonneg hC hD, fun i σ => ?_⟩, d*e, mul_ne_zero hd he, fun i => ?_⟩
  · rw [Pi.mul_apply, map_mul, norm_mul]
    exact mul_le_mul (hx i σ) (hy i σ) (norm_nonneg _) hC
  · rw [Pi.mul_apply, Int.cast_mul, mul_mul_mul_comm]
    exact (id i).mul (ie i)


/-- Algebra of bounded arrays. -/
def B (I : Type*) : Subalgebra Ω (I → Ω) where
  carrier := {x | IsBounded x}
  add_mem' := IsBounded.add
  mul_mem' := IsBounded.mul
  algebraMap_mem' := IsBounded.const

lemma mem_B {x : I → Ω} : x ∈ B I ↔ IsBounded x := .rfl

/-- Datum used in the bounded lifting step. In each absolute value and at each index
some coordinate has absolute value bounded uniformly from below by a positive number,
which can be 1 at almost all places (packaged here in a nonzero integer d). -/
def Away {J : Type} (x : J → I → Ω) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ i (σ : Ω →ₐ[ℚ] ℂ), ∃ j, c ≤ ‖σ (x j i)‖) ∧
  (∃ d : ℤ, d ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] i (σ : Ω →ₐ[ℚ] PadicComplex p),
    ∃ j, ‖(d : PadicComplex p)‖ ≤ ‖σ (x j i)‖)

/-- Lemmas about the bounded array algebra. -/
structure Facts : Prop where
  integral_iff (x : Ω) : IsIntegral ℤ x ↔
    ∀ (p : ℕ) [Fact p.Prime] (σ : Ω →ₐ[ℚ] PadicComplex p), ‖σ x‖ ≤ 1
  bezout {I J : Type} [Fintype J] (x : J → B I) (h : Away (fun j => (x j).1)) :
    ∃ y : J → B I, ∑ j, x j * y j = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray
