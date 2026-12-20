module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleService
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LiftProbe
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LiftInternal

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

public theorem middleServiceProof : MiddleService where
  proveMiddle S _ := {
    center_proj := Lift.center_proj S
    loss_aug := Lift.loss_aug S
    center_three := Lift.center_three S
    center_internal := Lift.center_internal S
  }

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
