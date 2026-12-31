module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Gas
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
import OAI.NumberTheory.Langlands.Bose.Scalar.Pressure

/-!
# Cap-model bridge for pressure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Gas

theorem bridge [Tensor.SheetAPI] : Bridge where
  eq g c a h f := by
    rw [model, ← Bose.Scalar.cost_pressure_option c.ordinary_law, sheet]
    congr 2
    · funext i; cases i <;> rfl
    · simp only [A, neg_mul]
    · funext i k
      cases i <;> simp [b, bonus, leg, sub_eq_add_neg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Gas
