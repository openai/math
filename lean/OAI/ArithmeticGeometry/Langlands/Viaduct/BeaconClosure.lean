module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Conclusions
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.ArithmeticGeometry.Langlands.Viaduct.Launch
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.CarrierKit.Closure
import OAI.ArithmeticGeometry.Langlands.Viaduct.MixedKit.ChassisClosure
import OAI.ArithmeticGeometry.Langlands.Viaduct.FiberKit.LoomClosure
import OAI.ArithmeticGeometry.Langlands.Viaduct.OptKit.OptClose
import OAI.ArithmeticGeometry.Langlands.Viaduct.TierClose

/-!
# Arithmetic comparison and projection theorems
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open FundamentalCurve

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

theorem stageConclusion (T : Tower B) [T.Valid] : StageConclusion T := by
  have := TowerAPI.proved
  exact Launch.stage T

variable {T : Tower B} [T.Valid] {c : Camera}

theorem twiceConclusion (E : Exhibit T c) : TwiceConclusion E := by
  have := tierKit
  have := MixedKit.proved
  have := Carrier.CarrierKit.proved
  exact Launch.twice E

theorem bridgeConclusion (E : Exhibit T c) : BridgeConclusion E := by
  have := tierKit
  have := MixedKit.proved
  have := Carrier.CarrierKit.proved
  have := OptKit.proved
  have := FiberKit.proved
  exact Launch.bridge E

end OAI.ArithmeticGeometry.Langlands.Viaduct
