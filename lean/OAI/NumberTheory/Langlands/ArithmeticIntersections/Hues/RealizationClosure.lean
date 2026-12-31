module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.RealizationTheory
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.RealizationMain
import OAI.NumberTheory.Langlands.Digit.Closure

/-!
# Explicit input criteria for :T:Jensen / H1.6 / H1.7.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

theorem theory (p : ℕ) [Fact p.Prime] : Theory p :=
  haveI := Digit.api
  theory_of p
