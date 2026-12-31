module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.TFun.DenseWire
import OAI.NumberTheory.Langlands.TransformationBasic

/-! Extend exact tensor maps from a dense arithmetic by preserving rank. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

public theorem extend_dense [HasWireExtensions.{0}] [R.Trimmed] [R.IsDense] [LengthComplete S.G]
    (F : TFun R.C S.C) (exactC : F.Exact)
    (bundle : ∀ X [IsBundle X], IsBundle (F X))
    (rank : ∀ X, S.rk (F X) = R.rk X)
    (deg : ∀ X, S.deg (F X) = R.deg X) :
    ∃ i : Map R S, i.cT = F := by
  obtain ⟨e⟩ := TFun.emb_of_dense (F := R.ηT) (G := F.seq S.ηT)
    R.exact (exactC.seq S.exact) R.dense_range_sub rank
  obtain ⟨G,g,scale,-⟩ := HasWireExtensions.exists_wire_extension
    (Trimmed.subquotDense R) e
  exact ⟨{
    c := F.toAF
    g := G.toAF
    tc := F.monoidal
    tg := G.monoidal
    fiber := g.symm.toAI
    exactC := exactC
    exactG := scale.exact
    isBundle := bundle _
    rank_eq := scale.len_eq
    deg_eq := deg
    fiber_mul X Y := by
      rw [← Mor.seq_assoc]
      exact g.symm.mul X Y
    fiber_unit := by
      rw [← Mor.seq_assoc]
      exact g.symm.unit
  }, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
