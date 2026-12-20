module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Whiskering
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open OAI.NumberTheory.HeckeWeil.AR

/-- Presentation of pure tensor on the generators by wires. -/
class Whiskering.Available : Prop where
  hasExtension {C : Sheet} [C.Length] [C.Ranked]
    {t : Whiskering C} {w : Wires C} :
    t.Laws w → t.RankTest len → t.HasExtension w

end OAI.NumberTheory.BSD.RADCOM.Builder
