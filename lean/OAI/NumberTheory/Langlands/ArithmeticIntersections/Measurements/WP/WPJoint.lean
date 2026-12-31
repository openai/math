module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.TestNet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Together
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WPOrigin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Calibrate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.ViaPrinter

/-!
# Joint closure W and P
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP

open Vertical

structure Joint [Engine] [VerticalSystem] : Prop where
  w : Exposure.Results
  common : Exposure.CommonTheorem
  wp : Results
  mask : Mask.API
  net : PF.Charts.TestNet

theorem joint_of [Engine] [UniformAtlasAPI] : ∃ s : Script, @Joint _ s.system := by
  obtain ⟨s,w,c,t⟩ := Exposure.together
  let := s.system
  have := w.digits
  have := w.law
  have := w.tests
  have h := WPOrigin.assemble (Mask.api s)
  exact ⟨s,w,c,h.1,h.2.2,PF.Charts.testNet_of_script s⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP
