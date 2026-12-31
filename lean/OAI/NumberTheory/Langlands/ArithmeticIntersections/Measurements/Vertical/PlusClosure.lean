module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Component

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Bose Oscillator Literal

/-- The CoreLaw addendum to the assembly input: raw addition (also conditional)
and raw copy sufficiency. -/
theorem rawPlusLaw [NuAPI] [SlabAPI] [StripAPI] [IncrementAPI]
    [GateAPI] [Process] [Helpers] : Addendum := by
  intro p _ N L Ω Ls κ _ _ _ D core
  let := Catalyst.component_add
  exact Catalyst.plusLaw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
