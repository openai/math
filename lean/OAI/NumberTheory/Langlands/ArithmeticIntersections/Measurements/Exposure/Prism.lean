module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Together
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.W.WClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.UniformClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure

/-!
# Joint local reading closure
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical

theorem available : ∃ _ : Engine, UniformAtlasAPI := by
  have := W.profile
  have := engine
  exact ⟨engine,uniformAtlasAPI⟩

theorem prism :
    ∃ e : Engine, ∃ s : Script, @Results e s.system ∧ @CommonTheorem s.system ∧
      @VerticalSystem.TestableAPI s.system := by
  obtain ⟨e,h⟩ := available
  exact ⟨e,together⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
