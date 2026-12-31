module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTrial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled

/-!
# Reference and station certificates
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Set Cyl

/-- Chosen certificate for the fixed reference. -/
def refCert [Epoch] : Side → X 4 → ℝ := /-impl-/
  fun s => Classical.epsilon fun f => ∃ c,
    Cert (preM-10:ℕ) s (flatStation.G s) univ (flatStation.H s) f c ∧ Periodic f flatStation.L

/-- Certificate for the station at actual frequency, converging
with high derivatives to `refCert`. -/
def cert [Epoch] [Cur] : Side → X 4 → ℝ := /-impl-/
  fun s => adapt (station.H s) (refCert s)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
