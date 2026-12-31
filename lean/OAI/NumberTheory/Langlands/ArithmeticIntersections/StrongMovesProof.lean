module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMoves
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SolarMap
import OAI.NumberTheory.Langlands.CostPassMap

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith

public theorem Arith.Map.Strong.rowCost_generic {R S : Arith} [Coherent R] [Coherent S]
    {m : Map R S} (h : m.Strong) {A : Row R.B} (x : R.generic A) :
    S.rowCost (m.generic x) = R.rowCost x := by
  unfold rowCost Degree.cost
  rw [m.generic_toScore]
  have hh := RankHom.lovasz_mapScore (D := A.bdl.degree)
    (E := (m.bundle A.bdl).degree) (m.genericScale.rankHom _)
    (h.d A.bdl) (A.toScore x).toScore
  rw [m.bundleR.row_dim]
  exact congrArg (fun z : EReal => _ * -z) hh

public theorem strongMoves : StrongMoves where
  spec _ _ _ h _ x := (Map.loc_solar _ h _ _ x).symm
  cost hs _ _ x := hs.rowCost_generic x
