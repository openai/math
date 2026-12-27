module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.Licence

/-!
# Fixed-window analytic recurrence: strict estimates, operator action and splittings
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

theorem analytic_ready (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Ready (analytic B S hs) := by
  unfold analytic; rw [analyticAdd_eq]; exact (shortFleet B S hs).ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
