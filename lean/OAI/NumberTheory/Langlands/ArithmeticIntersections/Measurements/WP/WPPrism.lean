module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.WPJoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Prism

/-!
# Sensor comparison and readings on one script
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP

open Vertical

theorem joint : ∃ e : Engine, ∃ s : Script, @Joint e s.system := by
  obtain ⟨e,h⟩ := Exposure.available
  exact ⟨e,joint_of⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP
