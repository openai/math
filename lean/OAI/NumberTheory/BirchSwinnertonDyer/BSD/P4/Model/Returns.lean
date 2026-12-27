module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model

open P2 Log

variable {R : Realization} [R.World] (M : Model R) [M.Full]
variable {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I)

theorem returns : (M.station b B).Returns :=
  M.returns_impl b B

attribute [instance] returns

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
