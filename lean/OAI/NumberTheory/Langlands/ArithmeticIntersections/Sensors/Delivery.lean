module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Application
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Headline
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.SimultaneousClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-!
# Sensor theorem deliveries

Activation through closure.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

theorem application : Application := by
  exact haveQuery.application Arith.haveSun

theorem headline : Headline := by
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  exact havePicard.headline

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
