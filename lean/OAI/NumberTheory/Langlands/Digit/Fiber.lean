module

public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs
public import OAI.NumberTheory.Langlands.Digit.Loc
public import OAI.NumberTheory.Langlands.Digit.Geometry
public import OAI.NumberTheory.Langlands.Digit.PPower
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Geometry of a fiber
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (M : Type) [AddCommGroup M] [Module (AinfC p) M]

/-- Length change per unit depth. -/
def slope : ℝ :=
  boxGap p (std p M) (qshift 1 (std p M)) / logP p

/-- Geometry of a fiber. The theory applies when
`[Module.Finite (AinfC p) M] [PPower p M]`. -/
@[instance_reducible]
def fiber : Geometry (Raw p M) where
  valid := IsLat
  std := std p M
  delta := shift
  gap := boxGap p
  mass := slope p M

end OAI.NumberTheory.Langlands.Digit
