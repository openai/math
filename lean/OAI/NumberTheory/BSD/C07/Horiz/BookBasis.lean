module

public import OAI.NumberTheory.BSD.C07.Horiz.Book

/-!
# Basis columns of a book

Dual bases relative to a section space `S`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Book

open Lit

/-- Combination of columns. -/
def write (B : Book) (D : ℕ+) : (B.space.idx D → Kalg) →ₗ[Kalg] MarkVal where
  toFun x := ∑ i, x i • B.vec D i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

/-- The two maps at this index restrict to mutually inverse maps
between coefficient tuples and `S`. -/
structure IsBasis (B : Book) (D : ℕ+) (S : Submodule Kalg MarkVal) : Prop where
  mem (i) : B.vec D i ∈ S
  read_write (x) : B.read D (B.write D x) = x
  write_read {v} (hv : v ∈ S) : B.write D (B.read D v) = v

end OAI.NumberTheory.BSD.Horiz.Book
