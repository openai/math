module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Register

/-!
# The regulator image
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

/-- The regulator image. -/
public noncomputable def reg (E : EC ℚ) (m : ℕ) :
    Submodule ℚ ((Cord.unit meshQ).Ext (E.qp.cordOne.twist m)) := by
  exact register E m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
