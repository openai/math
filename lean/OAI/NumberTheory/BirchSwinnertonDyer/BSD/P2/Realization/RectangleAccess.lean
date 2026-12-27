module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameCompare
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem frameBoxFast_eq (R : Realization) [R.World] :
    R.frameBoxFast = R.frameBox := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
