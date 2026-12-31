module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.Row.RowDim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import Mathlib.Algebra.Group.PUnit

/-!
# Rows for bundles

Rows for local metric systems: all bundles of positive rank.
For `A : Row R.B`, use `A.bdl : R.Bundle`, and `X.row h` conversely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections

variable {R : Arith}

instance : Rows R.B where
  Grade := Unit
  Active _ X := 0 < R.rank (R.gen X)
  active_one := by
    change 0 < R.rank (tUnit R.G)
    rw [R.rank_unit]
    exact zero_lt_one
  active_mul {g h X Y} hx hy :=
    (R.rank_tensor (R.gen X) (R.gen Y)).symm ▸ mul_pos hx hy
  active_sum {g X Y} hx hy :=
    (R.rank_bip (R.gen X) (R.gen Y)).symm ▸ add_pos hx hy
  dim _ X := R.rank (R.gen X)
  dim_pos := id
  dim_one := R.rank_unit
  dim_mul _ _ := R.rank_tensor ..
  dim_sum _ _ := R.rank_bip ..
  dim_iso _ _ e := R.rank_iso (R.gen.iso e)

@[instance_reducible] def Row.bdl (A : Row R.B) : R.Bundle := A.obj

@[instance_reducible] def ArithmeticIntersections.Arith.Bundle.row (X : R.Bundle) (h : 0 < X.rank) :
    Row R.B := ⟨X.inB, (), h⟩

namespace Row

variable {A B : Row R.B}

theorem bdl_same (A B : Row R.B) : A.Same B := rfl

@[simp] theorem rank_bdl (A : Row R.B) : A.bdl.rank = A.dim := rfl
theorem rank_pos_bdl (A : Row R.B) : 0 < A.bdl.rank := A.dim_pos
@[simp] theorem row_bdl (A : Row R.B) (h) : A.bdl.row h = A := rfl
@[simp] theorem bdl_row (X : R.Bundle) (h) : (X.row h).bdl = X := rfl
theorem bdl_mul (A B : Row R.B) : (A * B).bdl = A.bdl.tensor B.bdl := rfl
theorem bdl_one : (1 : Row R.B).bdl = R.unit := rfl
theorem bdl_sum (h : A.Same B) : h.sum.bdl = A.bdl.bip B.bdl := rfl

def Iso.bdlGen (e : A.Iso B) : IsoA A.bdl.gen B.bdl.gen := R.gen.iso e.toIsoA

def Iso.bdlObj (e : A.Iso B) : IsoA A.bdl.obj B.bdl.obj := R.obj.iso e.toIsoA

def isoOfBdlObj (e : IsoA A.bdl.obj B.bdl.obj) : A.Iso B := ⟨Arith.isoObj e, rfl⟩

end Row
end OAI.NumberTheory.Langlands

