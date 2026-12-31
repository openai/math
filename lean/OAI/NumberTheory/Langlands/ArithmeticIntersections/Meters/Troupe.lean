module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PressAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Festival
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.Digit.RowAPI
public import OAI.ArithmeticGeometry.Langlands.BranchAPI

/-!
# Joint activation of Festival and its supplements
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands


open Arith Measurements

class Troupe [VerticalSystem] : Prop where
  wp : WP.Results
  rank : EvalRank
  prime : OC.HavePrimeAct
  prices : Directed.OrdinaryPricesAPI
  group : ∀ R : Arith, [Full R] → R.GroupingKit
  presses : HasPresses
  avail : LabelCat.Available.{0,0,0}
  recovery : RecoveryAPI.{0}
  node : Node.Settlement
  box : BoxBranchAPI
  geometry : Digit.API
  catalyst : Digit.CatalystAPI
  row : Digit.RowAPI
  cue : CueAPI
  lights : LightsAPI
  glow : ReadingGlow
  play : Festival

namespace Troupe
attribute [scoped instance]
  wp rank prime prices group presses recovery node box geometry catalyst row cue lights glow play
end Troupe

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
