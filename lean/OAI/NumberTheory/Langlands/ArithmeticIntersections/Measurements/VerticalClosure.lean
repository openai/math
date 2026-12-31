module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ResidentClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem exists_verticalSystem :
    ∃ s : VerticalSystem, @VerticalSystem.Law s ∧ @VerticalSystem.TestableAPI s ∧
      (@TestAPI s → @Mask.API s) := by
  let := Vertical.engine
  obtain ⟨s,h,g,m,_⟩ := exists_residentSystem
  exact ⟨s,h,g,m⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
