module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Range
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Full

/-!
# Small subsystems (closure)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure

open Filter Restrict

variable [ReflectionAPI]

public theorem restriction : Principle := by
  intro R _ _
  filter_upwards [maps R, fullness, trimming]
  rintro _ ⟨S, m, i, e⟩ f t
  obtain ⟨s, w⟩ := f m i e
  exact ⟨S, w, t m i e, m, s, i, e⟩

public theorem hullAPI : HullAPI := Arith.hullAPI restriction

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure
