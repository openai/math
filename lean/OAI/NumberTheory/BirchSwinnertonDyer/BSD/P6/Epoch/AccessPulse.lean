module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse

/-! # Stellar pro-action of covered rays accessor -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

theorem pulse_eq (e : Epoch) {s : Finset ℝ} (R : Motion.Ray e.R.W.arch)
    (h : e.Covers R.G s) (q : ℝ) (A : Short s) :
    pulse e R h q A = Make.pulseCore e R h q A := by
  exact (Make.pulseSeal e R h q A).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
