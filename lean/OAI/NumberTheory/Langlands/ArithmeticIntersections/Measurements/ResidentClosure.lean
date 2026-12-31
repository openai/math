module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Calibrate

/-!
# Vertical system existence (with residence)

To close absolutely, use `Vertical.engine` (`Vertical.EngineClosure`).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem exists_residentSystem [Vertical.Engine] :
    ∃ s : VerticalSystem, @VerticalSystem.Law s ∧ @VerticalSystem.TestableAPI s ∧
      (@TestAPI s → @Mask.API s) ∧ @Vertical.ResidentAPI s ∧ @Vertical.VenueAPI _ s := by
  obtain ⟨s,h,g,r,v⟩ := Vertical.build_script
  exact ⟨s.system,h,g,Mask.api s,r,v⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
