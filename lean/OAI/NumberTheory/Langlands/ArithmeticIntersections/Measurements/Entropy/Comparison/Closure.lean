module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Theorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Straits.Channel

/-!
# Finite-temperature comparison: closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open Meters

set_option autoImplicit false

theorem exists_schedule : ∃ S : Story.Schedule,
    ∀ [VerticalSystem] [WP.Results], Theorem S := by
  let := Observer.standard
  obtain ⟨⟨F,g⟩,k⟩ := Horiz.horizontal
  refine ⟨Straits.schedule F, ?_⟩
  intro _ _
  exact of_packet (Straits.packetBound g.ridgeLaw k)

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
