module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Multitude


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {S : Drapery.{u,v,w,h} R}

theorem Dawn.exists_yard (X : Dawn S.toHorizon) (C : Catalog R M n)
    (_fits : X.Fits (S := S)) : Nonempty (X.Yard C) := by
  exact X.multitude C _fits

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
