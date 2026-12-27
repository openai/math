module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Envelope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Warp

/-!
# Transfer theorems
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
open P2 P4
variable (R : Realization) [R.World] (T : Primary)

public theorem Square.post : Square.Post R T := by
  exact Square.post_impl R T

public theorem Pulse.post : Pulse.Post R T := by
  exact Pulse.post_impl R T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
