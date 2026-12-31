module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Rule
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Rules
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.PacketProof

/-!
# Slot rule closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications Almanac

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B}

theorem slotRule (shine : Shine o) : SlotRule o := by
  apply slotRule_of_packet shine
  exact Anchor.packetTheorem

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
