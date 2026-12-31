module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# Constant wires

A constant system over an additive category of wires `C` in an arithmetic `R` means a
symmetric monoidal functor `F : TFun C R.B` to bundles. We sometimes work with just
an additive functor `F : AF C R.B`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {C : Ac}

/-- The bundle at a wire in a constant system. Handy to get bundle methods on `F X`. -/
abbrev bundle (F : AF C R.B) (X : C) : R.Bundle := F X

end OAI.NumberTheory.Langlands.AF
