module

public import OAI.Geometry.Langlands.EF.DSLCore
public import Mathlib.Data.ZMod.Basic

/-! Bits for the additive lane alphabet. -/

@[expose] public section
namespace OAI.Geometry.Langlands.EF

instance : Bits (ZMod 2) where
  pos := Unit
  bits := {
    toFun z _ := decide (z = 1)
    invFun x := if x () then 1 else 0
    left_inv := by decide
    right_inv := by
      intro x
      funext u
      cases u
      change decide ((if x () then 1 else 0 : ZMod 2) = 1) = x ()
      cases x () <;> decide
  }

@[simp] lemma width_zmodTwo : width (ZMod 2) = 1 := by
  change Nat.card Unit = 1
  simp

end OAI.Geometry.Langlands.EF
