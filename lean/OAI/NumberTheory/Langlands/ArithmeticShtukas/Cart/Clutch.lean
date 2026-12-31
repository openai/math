module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-! # Permissions for horizontal motion -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

variable {D ι : Type} [AddCommGroup D] {I : Type} {M : Machine I}
variable {P : Playbill M D ι}

lemma Clutch.all (h : P.Setup) : Clutch P (.all M D) := by
  intro _ _ _ _ _ _ _ v
  exact ⟨fun _ _ live => ⟨(v.loaded h).marked .., live⟩,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

abbrev Allow.lease (s : Station I) (o : Office M D) : Allow M D :=
  (o.lease s).pass false

lemma Clutch.lease [Serre.Available.{0}] [SwitchgearAPI]
    {o : Office M D} (h : P.Sent o) (ext : P.Exterior) {L n} (prod : P.Production L n) :
    Clutch P (.lease P.edict.st o) := by
  intro _ _ _ _ _ _ _ v
  have x := SwitchgearAPI.leased h ext prod v.calibrated.toRuns v.toPlaced
  exact ⟨fun _ _ live => ⟨(v.loaded prod.toSetup).marked .., live⟩, x.nav, x.stroke⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
