module

public import OAI.NumberTheory.Langlands.Cloud.CloudLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs

/-!
# Looking through the cloud window

The broad lamp has a shade at the smaller width. Its broadening is
fully faithful; we only need the raw shade axioms here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
  {d e : {x : ℝ // 0 < x}} (h : d ≤ e)

@[instance_reducible]
def shade : (A.lamp d e).Shade (A.armor.lamp d) where
  incl := A.broaden h
  reduce := A.reduce h

theorem shade_sound : (A.shade h).Sound where
  wide := A.lamp_good h
  narrow := A.armor.lamp_good d
  zero _ := rfl
  exact := A.broaden_exact h
  length X := (A.broaden_len h X).trans (one_mul _).symm
  kills := A.broaden_kill h
  epic := A.reduce_epic h
  ker := A.ker_reduce_lamp h
  natural := A.reduce_natural h

end OAI.NumberTheory.Langlands.Cloud
