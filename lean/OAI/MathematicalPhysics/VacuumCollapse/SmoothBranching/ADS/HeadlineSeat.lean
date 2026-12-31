module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastSeq
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast

/-!
# Requests for visible collapse

Requests of “Bulk and both radiation fields”, including high prescribed order
and choice of program as in “Visible collapse at fixed charges”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

/-- Request. -/
structure Quest where
  K : ℕ
  fw : Firmware
  script : Script

/-- Requests considered. Set of firmwares fixed ahead of the
prescriptions, at each order. -/
structure Wanted (fw : ℕ → Firmware → Prop) (Q : Quest) : Prop where
  order : 100 ≤ Q.K
  firmware : fw Q.K Q.fw
  allows : Q.fw.Allows Q.script
  fastA : FastSeq Q.script.a
  fastB : FastSeq Q.script.b

/-- Experiment for a visible collapse request. Besides a regular experiment,
we specify a final cut of the seed in static calibration, a signal (target
in stress-news comparisons) extending across the cut, domain B of this signal,
and a bound for the incoming null rays experiment. -/
structure Seat where
  exp : Tangent.Experiment
  cut : sph 2 → ℝ
  B : Set cyl
  signal : cyl → Mat 3 3
  bound : ℝ

theorem wanted_nonempty (fw : ℕ → Firmware → Prop) (K : ℕ) (h : 100 ≤ K)
    (f : Firmware) (hf : fw K f) (valid : f.Valid) :
    ∃ Q, Q.K = K ∧ Wanted fw Q := by
  obtain ⟨s, a, b, c⟩ := valid.exists_script
  exact ⟨⟨K, f, s⟩, rfl, h, hf, a, b, c⟩

/-- Menu fixed before diagonalizing. -/
class StarMenu where
  fw : ℕ → Firmware → Prop
  seat : Quest → Seat
  dials : Quest → Obs.Dials
  skyRank : ℕ → ℕ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
