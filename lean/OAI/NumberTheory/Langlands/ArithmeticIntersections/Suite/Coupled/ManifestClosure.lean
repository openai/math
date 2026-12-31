module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Manifest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Freight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed
set_option autoImplicit false

variable [HaveSun] {E P : Base} [E.Valid] [P.Valid] {T : PlaceTower}
  {r : Reversal E.R P.R} {x : Raw E T}

public theorem Coupled.manifest (hx : Coupled r x) : Manifest r x := by
  have := haveGroupingKit
  have := hx.emitter.ambient
  have := hx.emitter.regular
  have := hx.primal.full
  have := hx.primal.regular
  have := Finish.dualSpindleAPI
  have hc := (Spindle.assembly hx.raw.spindle E.palGood).1
  refine ⟨E.palGood, P.palGood, hc, hx.good.laws, fun F => ?_⟩
  exact Boarding.freight hc P.P E.palGood trivial (P.palGood.good trivial)
    (fun _ => hx.dual.place _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
