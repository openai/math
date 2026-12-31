module

public import OAI.NumberTheory.Langlands.PicZero

/-!
# Sensor parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

/-- Parameter group: horizontal coordinate (real), compact coordinate. -/
abbrev Z (F : Type) [Field F] [NumberField F] := ℝ × Additive (PicZero F)

/-- A uniformizer shift. -/
def Δ {F : Type} [Field F] [NumberField F] (w : FinPlace F) : Z F :=
  (Real.log w.q, Additive.ofMul (PicZero.prime w))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
