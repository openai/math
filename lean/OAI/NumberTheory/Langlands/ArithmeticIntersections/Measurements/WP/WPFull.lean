module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.TestNet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.WPPrism

/-!
# W and P with measurability enhancement
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP

theorem full : ∃ s : VerticalSystem, @Results s ∧ @TestAPI s ∧ @Mask.API s ∧
    @PF.Charts.TestNet s := by
  obtain ⟨e,s,h⟩ := joint
  let := s.system
  exact ⟨s.system,h.wp,h.w.tests,h.mask,h.net⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP
