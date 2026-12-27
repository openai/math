module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Adaptive
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.API

/-!
# Recovery by probing
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe

open FP

theorem recover (D : Disk) :
    ∃ g : ℕ × List (List ℤ) → Forecast, F g ∧ ∀ T, Accurate T D (g ∘ T.entry) := by
  exact Pade.via_scan scanResult D

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
