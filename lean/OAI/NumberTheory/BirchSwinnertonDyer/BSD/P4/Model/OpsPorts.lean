module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsGauge


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model

open P2 Log

variable {R : Realization} [R.World] (M : Model R)
variable {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I)

theorem ports : (M.station b B).Ports :=
  M.ports_of_cwFull fun _ j _ _ _ => M.cw_full' j

attribute [instance] ports

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
