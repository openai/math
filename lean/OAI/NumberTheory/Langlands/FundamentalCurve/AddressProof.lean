module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.DepthLaw.AddressMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SheetTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.Sb.Wall
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Sheet tensor product and proof of address theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

private def scalar {C : Ac} [Abel C] [Tensor C] [TensorRightExact C]
    (A B : Sb (tUnit C)) :
    IsoA (A ⊔ B).quot (A.quot ⊗ₒ B.quot) := by
  let e := tRUnit (tUnit C)
  have h : e.hom.push (A.wall B) = A ⊔ B := by
    rw [Sb.wall, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor]
    dsimp only [e]
    rw [Sb.runit_push_tensor, ← tLUnit_tUnit, Sb.lunit_push_tensor]
  refine IsoA.trans ?_ (A.wallQuot B)
  refine (e.hom_epic.seq (A ⊔ B).proj_epic).iso (A.wall B).proj_epic ?_
  rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, ← h, e.hom_monic.pull_push]

namespace Lines

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} (L : Lines G R)

public def sheetInf (p q) : IsoA (L.sheet (p ⊓ q)) (L.sheet p ⊗ₒ L.sheet q) := by
  rw [sheet, R.unit.shadow_lub (L.negative_le p) (L.negative_le q) (L.negative_inf p q)]
  exact scalar _ _

public theorem address_of_trace [T2Space G] [SecondCountableTopology G]
    [SlopeTensor R] (U) (hU) : L.Address U hU :=
  (L.depthLaw L.sheetInf U hU).address

end Lines
end OAI.NumberTheory.Langlands.FundamentalCurve
