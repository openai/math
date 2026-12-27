module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Effective

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open P4

namespace OneMotive

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

theorem cof_primary : M.cof.IsPrimary := by
  exact Coeff.IsLow.isPrimary <|
    Coeff.isLow_iff.mpr ⟨M.cof_effective, Y, a, M, inferInstance, ⟨.refl _⟩⟩

@[instance_reducible]
def primary : Primary := ⟨M.cof, M.cof_primary⟩

end OneMotive

namespace GS

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

theorem cof_primary : Y.cof.IsPrimary :=
  Y.emptyMotive.cof_primary

abbrev primary : Primary :=
  Y.emptyMotive.primary

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
