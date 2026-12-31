module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGood

/-! Closure of canonical specialization. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem HaveCanSpec.proved : HaveCanSpec := by
  exact ⟨fun v => v.canSpec_good⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
