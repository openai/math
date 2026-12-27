module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Backyard

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

/-!
# Backlot

The image of K-classes on the punctured elliptic curve by
taking the edge of the Chern character component of weight m.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common Plate

/-- K-image for an elliptic curve, using the punctured curve and weight m. -/
public noncomputable def backlot (E : EC ℚ) (m : ℕ) :
    Submodule ℚ ((Cord.unit meshQ).Ext (E.qp.cordOne.twist m)) := by
  exact Waterline.backyard E m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
