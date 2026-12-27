module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochAura
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Aura
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochAura

/-! # The epoch phase operation accessor -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

theorem phase_eq (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    phase e hs = Make.phaseImpl e hs := by
  exact (Make.phaseSeal e hs).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
