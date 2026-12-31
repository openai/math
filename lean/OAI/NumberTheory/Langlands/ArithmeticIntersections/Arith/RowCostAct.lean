module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-! # Row cost across integral isomorphisms -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} [Coherent R]

namespace Bundle

variable (A B : R.Bundle)

theorem lovasz_iso (e : IsoA A.obj B.obj) (F : Score A.Cut) :
    B.degree.lovasz ((A.mapIso B e).score F) = A.degree.lovasz F := by
  apply congrArg (eIntegral _)
  have ht : B.d ⊤ = A.d ⊤ := by
    have h := A.d_map_iso B e ⊤
    change B.d ((A.mapIso B e).rankHom ⊤) = _ at h
    rwa [map_top] at h
  funext t
  change B.d ((A.map B e.hom).push (F.ge t)) -
    (if t ≤ 0 then B.d ⊤ else 0) = _
  rw [A.d_map_iso B, ht]
  rfl

theorem equiv_cost (e : IsoA A.obj B.obj) (F : Score2 A.Cut) :
    B.degree.cost ((A.mapIso B e).rankHom.mapScore2 F) = A.degree.cost F :=
  congrArg Neg.neg (A.lovasz_iso B e F)

end Bundle

theorem rowCost_act (R : Arith) [Coherent R] {A B : Row R.B} (e : A.Iso B) (x : R.generic A) :
    R.rowCost (R.generic.act e x) = R.rowCost x := by
  rw [rowCost, rowCost, ← e.dim_eq]
  exact congrArg _ (A.bdl.equiv_cost B.bdl e.bdlObj (A.toScore x))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
