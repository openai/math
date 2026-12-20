module

public import OAI.NumberTheory.BSD.C05.Var.Call.Canvas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Variation.Canvas
open Paints

/-- Call on a literal interval and at a PSD test. -/
def call {P : Paint} (C : Canvas P) (A B : C.Cut) (X : P.Swatch) (s : ℝ) : ℝ :=
  sSup ((fun U => X ⬝ₘ (C.d U - C.d A) - s * (C.r 0 U - C.r 0 A)) '' Set.Icc A B)

end OAI.NumberTheory.BSD.C05.Variation.Canvas
