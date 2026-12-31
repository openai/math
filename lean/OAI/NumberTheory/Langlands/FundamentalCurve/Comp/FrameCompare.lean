module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Returns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedAPI.Seed
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Cruise
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Broadcast
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping

/-! Frame toric comparison stitching. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Toric

open ArithmeticIntersections Arith
attribute [local instance]
  HaveCanSpec.proved haveGroupingKit twistAPI PNT.discBound

local instance venue (B : Base) [B.Valid] : Venue B where
  full := inferInstance
  good _ := inferInstance
  excess := inferInstance
  weight := B.weight_prime
  cop := B.coprime_prime

local instance : SectorTwist where
  const {R u ι} _ {v} g t := by
    let := Fintype.ofFinite ι
    rw [Arith.manyTwist_apply,g.twist t]

public theorem FrameCompare.proved : FrameCompare := by
  constructor
  intro B _ _ H D law loc g G _ _ L Y s d pulse
  exact Bobbin.Pod.cruise law loc g d pulse

public theorem frameBack [AxesAPI] [SeedAPI] : FrameBack := by
  constructor
  intro B _ _ _ r G _ _ L Y s d pulse
  exact SeedAPI.back r s.ray s.split d.ray
    (fun p => d.away p rfl)
    (broadcast (axes r) (fun _ => AxesAPI.law r) (AxesAPI.local_law r) d pulse)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
