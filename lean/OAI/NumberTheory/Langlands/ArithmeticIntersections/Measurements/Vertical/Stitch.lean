module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.RawTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.TrialTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ReserveTheorem

/-!
Stitches internal layers: build the engine, then get the vertical system script.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

/-- Build engine from the component APIs, the catalyst addendum given the
core raw law, and assembly. -/
theorem build_engine [Parts] (add : Addendum) [Assembly.Theorem] : Engine := by
  refine {exactAdd := exactAddAPI, raw := ⟨?_⟩, assembly := inferInstance}
  intro _ _ _ _ _ _ _ _ _ _ D
  let := coreLaw D
  let := add D (coreLaw D)
  let : SplitLaw D := World.splitLaw
  exact World.law D

/-- A compatible script. -/
theorem build_script [Engine] :
    ∃ s : Script, @VerticalSystem.Law s.system ∧ @VerticalSystem.TestableAPI s.system ∧
      @ResidentAPI s.system ∧ @VenueAPI _ s.system := by
  let := funding
  let := captureAPI
  exact exists_script

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
