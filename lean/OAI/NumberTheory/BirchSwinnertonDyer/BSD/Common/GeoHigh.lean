module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Effective

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open P4

namespace OneMotive

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

lemma cof_low : M.cof.IsLow := by
  exact Coeff.isLow_iff.mpr ⟨M.cof_effective, Y, a, M, inferInstance, ⟨.refl _⟩⟩

lemma low_primary : M.primary.Low := M.cof_low

@[simp] lemma height_primary : M.primary.height = 1 := M.low_primary.height

end OneMotive

namespace GS

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

lemma cof_low : Y.cof.IsLow := Y.emptyMotive.cof_low

lemma low_primary : Y.primary.Low := Y.cof_low

@[simp] lemma height_primary : Y.primary.height = 1 := Y.low_primary.height

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
