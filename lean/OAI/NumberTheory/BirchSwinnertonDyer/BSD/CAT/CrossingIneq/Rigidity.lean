module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.RigidityCore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

theorem CrossingIneq.cat0 {X : Type*} [MetricSpace X] [Busemann X]
    (h : CrossingIneq X) : CAT0 X := by
  exact h.cat0_core

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
