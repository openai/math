module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.OrdinaryImpl

/-! Existence of ordinary broadcasts -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3

noncomputable def hub (R : Realization) [R.World] (p : Nat.Primes) : WindowHub.{1} p :=
  (Jump.View.thesis p (R.TestCat 2)).choose

variable (R : Realization) [R.World] (p : Nat.Primes)

lemma servesHub : Jump.View.Serves (R.TestCat 2) (R.hub p) :=
  (Jump.View.thesis p (R.TestCat 2)).choose_spec

lemma windowProof : R.WindowProof p (R.hub p) := by
  exact R.windowProof_of_serves p (R.servesHub p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
