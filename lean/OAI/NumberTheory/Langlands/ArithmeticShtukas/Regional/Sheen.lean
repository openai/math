module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Spin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.SlotPrice

/-!
# Residual lids spun

Prop prerequisite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]

def Sheen (g : Config F) : Prop :=
  ∀ {p} (l : g.setup.Scope p), (g.slotNest l).Shines (g.lids p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
