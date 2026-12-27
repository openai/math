module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open BSD.P4
variable (R : Realization)

/-- Integral support, interpreted in test-axis names. -/
abbrev live : Log.Support ℝ R.A := R.palette.live

lemma live_apply (s : Set ℝ) : R.live s = R.palette (physical s) := rfl

lemma live_inter (s t : Set ℝ) : R.live (s ∩ t) = R.live s ⊓ R.live t := by
  rw [live_apply, live_apply, live_apply, physical_inter]
  exact R.Asupport_inter _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
