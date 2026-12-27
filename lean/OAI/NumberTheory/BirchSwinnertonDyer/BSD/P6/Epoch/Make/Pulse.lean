module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Y
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tint

/-! # Stellar pro-action of covered rays implementation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

namespace Make

noncomputable def pulseCore (e : Epoch) {s : Finset ℝ} (R : Motion.Ray e.R.W.arch)
    (h : e.Covers R.G s) (q : ℝ) (A : Short s) :
    R.Beam (e.region s) ((Bgt.orb_plasma.good e q A).y h.zone) :=
  (⟨q,A⟩ : e.Portrait R h).image

/-- Kernel seal, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessPulse`. -/
noncomputable opaque pulseSeal (e : Epoch) {s : Finset ℝ} (R : Motion.Ray e.R.W.arch)
    (h : e.Covers R.G s) (q : ℝ) (A : Short s) :
    {x : R.Beam (e.region s) ((Bgt.orb_plasma.good e q A).y h.zone) // x = Make.pulseCore e R h q A} :=
  ⟨_, rfl⟩

end Make
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
