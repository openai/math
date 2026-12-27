module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Delivery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Returns


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model

open P2 Log

variable {R : Realization} [R.World] (M : Model R) [M.Full]
variable {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I)

theorem transport : (M.station b B).Transport :=
  Haul.delivery M b B

attribute [instance] transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
