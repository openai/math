module

public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.RowFun.RowFun

/-! # Row functors to bundles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

variable {R S : Arith} {D : Ac} [Tensor D] [Rows D]

/-- Constructor for row functors to bundles, given rank compatibility. -/
@[instance_reducible] def TFun.toBundleR (F : TFun D R.B)
    (h : ∀ A : Row D, R.rank (R.gen (F A.obj)) = A.dim) :
    RowFun D R.B where
  toTFun := F
  grade := 1
  active A := A.dim_pos.trans_eq (h A).symm
  dim := h

@[instance_reducible] def ArithmeticIntersections.Arith.Map.bundleR (m : Arith.Map R S) :
    RowFun R.B S.B :=
  m.bundleT.toBundleR fun A => m.rank_eq A.bdl.gen

@[simp] theorem ArithmeticIntersections.Arith.Map.bundleR_toTFun (m : Arith.Map R S) :
    m.bundleR.toTFun = m.bundleT := rfl

theorem RowFun.grade_unique_bdl (F G : RowFun D R.B) :
    F.grade = G.grade :=
  MonoidHom.ext (fun _ => rfl)

theorem ArithmeticIntersections.Arith.Map.bdl_bundleR_row (m : Arith.Map R S) (A : Row R.B) :
    (m.bundleR.row A).bdl = m.bundle A.bdl := rfl

end OAI.NumberTheory.Langlands
