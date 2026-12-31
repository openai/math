module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Activate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.Run.Standalone

/-!
# W: activation, activated price and box price
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem prices [VerticalSystem] [DigitLaws] [SaveAPI] [RectangleSave] :
    Activation ∧ Pricing ∧ RunPricing := by
  have : Activation := residueActivation
  have full : RunPricing := ⟨Game.Run.runLaws⟩
  exact ⟨this, ⟨fun _ _ _ =>
    { integrable h hv := (h.run hv).integrable hv
      price h hv := (h.run hv).price hv
      increment h _ _ _ _ h' hv := (h.run hv).increment (h'.run hv) hv
      between h _ _ _ _ h' hv _ _ _ hi hg hj hd :=
        (h.run hv).between (h'.run hv) hv hi hg hj hd }⟩, full⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
