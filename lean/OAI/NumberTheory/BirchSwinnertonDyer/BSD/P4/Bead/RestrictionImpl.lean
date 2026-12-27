module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit

/-!
# Base restriction at the hub
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 Log _root_.CategoryTheory CategoryTheory SharedCat LegTwist

@[expose] public noncomputable section

variable (C : Context) (s : Spec) (τ : ℕ)

abbrev restrictionDesk : (hub C).unitBox.sec ⟶ (box C s 1 τ).sec :=
  (Γmap (tray C s 1 τ).π).app (base (hub C).ref)

abbrev RestrictionImpl.restrictionVP : vunit (Hub C) ⟶ (family C s).word 1 τ 0 :=
  ((hub C).unitRep (.clear _)).send (boxRep C s 1 τ) (restrictionDesk C s τ)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
