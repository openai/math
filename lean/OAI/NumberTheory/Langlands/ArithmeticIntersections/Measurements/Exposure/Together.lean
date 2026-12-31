module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Results.ScopeTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.CommonTheorem.Community
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Shared
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.ScopeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stitch

/-!
# Simultaneous pricing: tying closure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical

theorem together [Engine] [UniformAtlasAPI] :
    ∃ s : Script, @Results _ s.system ∧ @CommonTheorem s.system ∧
      @VerticalSystem.TestableAPI s.system := by
  obtain ⟨s,law,t,res,ven⟩ := build_script
  let := s.system
  have h := results
  have := h.digits
  have := h.tests
  exact ⟨s,h,common_theorem s,t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
