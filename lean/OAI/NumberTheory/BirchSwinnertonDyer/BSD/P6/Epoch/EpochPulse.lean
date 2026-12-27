module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Y
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Pulse

/-!
# Stellar pro-action of covered rays

Implemented in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Pulse`; see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessPulse` for the accessor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

noncomputable def pulse (e : Epoch) {s : Finset ℝ} (R : Motion.Ray e.R.W.arch)
    (h : e.Covers R.G s) (q : ℝ) (A : Short s) :
    R.Beam (e.region s) ((Bgt.orb_plasma.good e q A).y h.zone) := by
  exact (Make.pulseSeal e R h q A).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
