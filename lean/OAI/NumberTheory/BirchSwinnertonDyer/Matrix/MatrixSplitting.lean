module
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Split short exact sequences of matrices -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.Matrix
open _root_.Matrix
variable {m n k R S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- Short exact sequence of matrices with a splitting. -/
structure Splitting [Ring R] (i : Matrix n m R) (p : Matrix k n R) where
  r : Matrix m n R
  s : Matrix n k R
  zero : p * i = 0
  ri : r * i = 1
  ps : p * s = 1
  id : i * r + s * p = 1

namespace Splitting

attribute [simp] ri ps id

section Ring
variable [Ring R] [Ring S] {i : Matrix n m R} {p : Matrix k n R} (e : Splitting i p)

@[simp] theorem rs : e.r * e.s = 0 := by
  have h : i * (e.r * e.s) = 0 := by
    apply add_right_cancel (b := e.s)
    conv_lhs =>
      rhs
      rw [← Matrix.mul_one e.s, ← e.ps]
    rw [← Matrix.mul_assoc e.s, ← Matrix.mul_assoc i, ← Matrix.add_mul, e.id,
      Matrix.one_mul, zero_add]
  rw [← Matrix.one_mul (e.r * e.s), ← e.ri, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- Extend scalars. -/
@[simps] def map (f : R →+* S) : Splitting (i.map f) (p.map f) where
  r := e.r.map f
  s := e.s.map f
  zero := by rw [← Matrix.map_mul, e.zero, Matrix.map_zero f (map_zero f)]
  ri := by rw [← Matrix.map_mul, e.ri, Matrix.map_one f (map_zero f) (map_one f)]
  ps := by rw [← Matrix.map_mul, e.ps, Matrix.map_one f (map_zero f) (map_one f)]
  id := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add f (map_add f), e.id,
      Matrix.map_one f (map_zero f) (map_one f)]

@[simp] theorem block_left : fromRows e.r p * fromCols i e.s = 1 := by
  rw [fromRows_mul_fromCols, e.ri, e.rs, e.zero, e.ps, fromBlocks_one]

@[simp] theorem block_right : fromCols i e.s * fromRows e.r p = 1 := by
  rw [fromCols_mul_fromRows, e.id]

variable (m k R) in
/-- Split direct sum. -/
@[simps] def standard :
    Splitting (fromRows (1 : Matrix m m R) (0 : Matrix k m R))
      (fromCols 0 (1 : Matrix k k R)) where
  r := fromCols 1 0
  s := fromRows 0 1
  zero := by simp [fromCols_mul_fromRows]
  ri := by simp [fromCols_mul_fromRows]
  ps := by simp [fromCols_mul_fromRows]
  id := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
    simp [fromBlocks_one]

include e

theorem injective : Function.Injective i.mulVec := by
  intro x y h
  simpa only [mulVec_mulVec, e.ri, one_mulVec] using congrArg e.r.mulVec h

theorem surjective : Function.Surjective p.mulVec := by
  intro y
  exact ⟨e.s *ᵥ y, by simp⟩

theorem exact_iff (y : n → R) : p *ᵥ y = 0 ↔ y ∈ Set.range i.mulVec := by
  constructor
  · intro h
    refine ⟨e.r *ᵥ y, ?_⟩
    calc
      i *ᵥ (e.r *ᵥ y) = (i * e.r + e.s * p) *ᵥ y := by
        simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, add_zero]
      _ = y := by simp
  · rintro ⟨x,rfl⟩
    simp [e.zero]

end Ring

section CommRing
open scoped Kronecker
variable [CommRing R] {i : Matrix n m R} {p : Matrix k n R} (e : Splitting i p)
  (l : Type*) [Fintype l] [DecidableEq l]

/-- Dual sequence. -/
@[simps] def transpose : Splitting pᵀ iᵀ where
  r := e.sᵀ
  s := e.rᵀ
  zero := by rw [← transpose_mul, e.zero, transpose_zero]
  ri := by rw [← transpose_mul, e.ps, transpose_one]
  ps := by rw [← transpose_mul, e.ri, transpose_one]
  id := by
    rw [add_comm, ← transpose_mul, ← transpose_mul, ← transpose_add, e.id, transpose_one]

/-- Tensor the sequence with a free module. -/
@[simps] def kroneckerOne :
    Splitting (i ⊗ₖ (1 : Matrix l l R)) (p ⊗ₖ (1 : Matrix l l R)) where
  r := e.r ⊗ₖ 1
  s := e.s ⊗ₖ 1
  zero := by rw [← mul_kronecker_mul, e.zero, zero_kronecker]
  ri := by rw [← mul_kronecker_mul, e.ri, Matrix.mul_one, one_kronecker_one]
  ps := by rw [← mul_kronecker_mul, e.ps, Matrix.mul_one, one_kronecker_one]
  id := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← add_kronecker, e.id,
      Matrix.mul_one, one_kronecker_one]

/-- Tensor a free module with the sequence. -/
@[simps] def oneKronecker :
    Splitting ((1 : Matrix l l R) ⊗ₖ i) ((1 : Matrix l l R) ⊗ₖ p) where
  r := 1 ⊗ₖ e.r
  s := 1 ⊗ₖ e.s
  zero := by rw [← mul_kronecker_mul, e.zero, kronecker_zero]
  ri := by rw [← mul_kronecker_mul, e.ri, Matrix.mul_one, one_kronecker_one]
  ps := by rw [← mul_kronecker_mul, e.ps, Matrix.mul_one, one_kronecker_one]
  id := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, e.id,
      Matrix.mul_one, one_kronecker_one]

end CommRing

theorem exists_of_exact [Ring R] {i : Matrix n m R} {p : Matrix k n R}
    (hi : Function.Injective i.mulVec) (hex : ∀ y, p *ᵥ y = 0 ↔ y ∈ Set.range i.mulVec)
    (hp : Function.Surjective p.mulVec) : Nonempty (Splitting i p) := by
  have zero : p * i = 0 := by
    ext a b
    have h := (hex _).mpr ⟨Pi.single b 1, rfl⟩
    rw [mulVec_mulVec, mulVec_single_one] at h
    exact congrFun h a
  obtain ⟨s,ps⟩ : ∃ s : Matrix n k R, p * s = 1 := by
    choose x hx using fun b => hp ((1 : Matrix k k R).col b)
    exact ⟨Matrix.of fun a b => x b a, Matrix.ext fun a b => congrFun (hx b) a⟩
  obtain ⟨r,ir⟩ : ∃ r : Matrix m n R, i * r = 1 - s * p := by
    choose x hx using fun b => (hex ((1 - s * p).col b)).mp (by
      rw [← mulVec_single_one, mulVec_mulVec, Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc, ps, Matrix.one_mul, sub_self, zero_mulVec])
    exact ⟨Matrix.of fun a b => x b a, Matrix.ext fun a b => congrFun (hx b) a⟩
  have ri : r * i = 1 := by
    ext a b
    have h : (r * i).col b = (1 : Matrix m m R).col b := hi (by
      rw [← mulVec_single_one, ← mulVec_single_one, mulVec_mulVec, mulVec_mulVec,
        ← Matrix.mul_assoc, ir, Matrix.sub_mul, Matrix.mul_assoc, zero]
      simp)
    exact congrFun h a
  exact ⟨r, s, zero, ri, ps, by rw [ir, sub_add_cancel]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.Matrix.Splitting
