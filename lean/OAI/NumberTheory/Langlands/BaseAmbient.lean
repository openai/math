module

public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI

/-! Getting ambient structure. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

instance [HaveTiltTrick] (B : Base) [B.Valid] : Ambient B.R :=
  HaveTiltTrick.ambient (fun n => B.prime (Infinite.natEmbedding _ n))
    (fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e)))

end OAI.NumberTheory.Langlands.Base

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- For assuming the grouping theorems on every arithmetic. -/
class HaveGroupingKit : Prop where
  grouping (R : Arith) : R.GroupingKit

attribute [instance 40] HaveGroupingKit.grouping

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
