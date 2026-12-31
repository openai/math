module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Alarm
import OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.BlochKato.TP.IDClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePinReverse.PinReverse
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveContactGuard.Guard

/-!
# Raw sharpness by native peeling and guards
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve

public theorem alarmAPI : AlarmAPI := by
  intro _ _ B _ T _ R e
  have := HaveContactGuard.proved
  have := HavePinReverse.proved
  have := guardDescentDone
  have := Arith.PrefixKit.proved B.R
  have := Arith.TotalOnKit.proved B.R
  exact AlarmProof.assemble e

end OAI.NumberTheory.Langlands.BlochKato.TP
