module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced

/-! Product-subgradient for a single price in the multisite setting. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

class RawXPG : Prop where
  price {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] {p : Price S F} :
    Isometry r.far → p.MetricLaw .trivial → (r.ofPrice p).HasPG

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
