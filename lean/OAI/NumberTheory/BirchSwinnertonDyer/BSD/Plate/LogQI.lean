module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HolLog.LogMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.HolQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSResonance

/-!
# Holomorphic logarithmic comparison theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open scoped BSD.Common.Analytic

theorem HolDR.toSmooth_qi (X) : (toSmooth.app X).QI := by
  exact Sheaf.Map.QI.RΓ (X.holSmooth_qi _)

/-- Holomorphic logarithmic comparison. -/
theorem HolLog.toSm_qi (K) : (toSm.app K).QI := by
  exact via_toSm K

theorem HolLog.restrict_qi (K) : (restrict.app K).QI :=
  (HolDR.toSmooth_qi K.U).comp_left_iff.mp (toSm_qi K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
