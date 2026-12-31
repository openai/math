module

public import OAI.NumberTheory.Langlands.Mover
public import OAI.NumberTheory.Langlands.TensorScalar

/-!
# Scalars under moves

Naturality and invertibility of spectator comparisons already imply
intertwining of the scalar actions; we don't need unital coherence.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.Valid

open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W]

private theorem wire_unit (F : TFun W R.B) (a : Mor (tUnit W) (tUnit W)) :
    tScalar (show Mor (tUnit R.C) (tUnit R.C) from F.mapUnit a) (R.obj (F (tUnit W))) =
      R.obj.map (F.map a) := by
  have h := F.map_tScalar a (tUnit W)
  rw [tScalar_unit] at h
  exact h.symm

variable {m : AddMap R S} {F : TFun W R.B} {G : TFun W S.B} {M : m.Mover F G}

theorem scalar (h : M.Valid) (a : Mor (tUnit W) (tUnit W)) (X : R.C) :
    m.c.map (tScalar (C := R.C) (F.mapUnit a) X) = tScalar (C := S.C) (G.mapUnit a) (m.c X) := by
  let P := tUnit W
  have mid : m.c.map (tScalar (C := R.C) (F.mapUnit a) (X ⊗ₒ R.obj (F P))) =
      tScalar (C := S.C) (G.mapUnit a) (m.c (X ⊗ₒ R.obj (F P))) := by
    apply (h.iso X P).cancel_right.mp
    erw [tScalar_nat _ (M.app ..), tScalar_tensor_right, tScalar_tensor_right,
      wire_unit, wire_unit, h.natural, m.c.map_aid]
  let e : IsoA X (X ⊗ₒ R.obj (F P)) :=
    (tRUnit X).symm.trans ((IsoA.refl X).tensor (R.obj.iso F.unit))
  apply (m.c.map_isIso e.hom_isIso).cancel_right.mp
  erw [← m.c.map_seq, tScalar_nat _ e.hom, m.c.map_seq, mid, tScalar_nat _ (m.c.map e.hom)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.Valid
