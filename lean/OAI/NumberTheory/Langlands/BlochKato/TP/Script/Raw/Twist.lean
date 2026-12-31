module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Twisting a raw model by an ancillary object
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Tensor C] {P : Type}

@[instance_reducible] def Raw.twist (a : Raw C P) (Z : C) : Raw C P where
  Y := Z ⊗ₒ a.Y
  w p := (tLeft Z).sub (a.w p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
