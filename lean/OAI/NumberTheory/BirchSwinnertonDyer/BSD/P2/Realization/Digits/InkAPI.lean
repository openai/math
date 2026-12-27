module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Hub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell.Watermark

/-!
# Standardness by digit expansion
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable {R : Realization}

/-- Recovery from small normalized gaps at prime powers tending to infinity. -/
theorem standard_of_shadows {f : Word R}
    (h : Shadows (fun _ _ A => (Paint R _).Good A) f) :
    Standard f := by
  exact Inkwell.descent f h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
