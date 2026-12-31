module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Pavilion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSolarGrouping.SolarRestrictionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law

/-! # Chamber comparison package -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Arith

attribute [local instance]
  haveGroupingKit HaveSolarGrouping.proved EvalRank.proved
  Digit.api Rack.natTransferWorks Rack.transferAPI

public theorem show_pavilion [HaveSun] {B : Base} [Full B.R] [B.Regular]
    {p : Nat.Primes} [IsAlgClosed (C p)] {n : Marking B} (j : n.JointAt p)
    (adm : (Study.line (C p)).Admissible) : Pavilion p n := by
  let := HaveGroupingKit.grouping B.R
  let := HaveSolarGrouping.groups B.R
  exact pavilionOf j adm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
