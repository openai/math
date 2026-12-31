module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.LiftWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Link
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIsoClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaClosure

/-! # Lifting in an extension with retractions -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet

public theorem LiftWireAPI.proved : LiftWireAPI := by
  exact @liftWireAPI_of stabilization flatIso refinableTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
