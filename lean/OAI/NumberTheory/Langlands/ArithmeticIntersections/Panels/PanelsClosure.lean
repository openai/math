module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych.Closure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

/-- Closure of KRIN shortcut to single-pulse inequality used for classical RH.
-/
public theorem pulse_bound :
    ∃ u > (0 : ℝ), ∃ C : ℝ, ∀ x, C ≤ (pulseK ∅ 1 1 (1/2) u x).re := by
  exact ⟨u, u_pos, pulse_bound_of_lyre Measurements.Entropy.Diptych.lyre_exists⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels
