module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Supported
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder


variable (E : EC ℚ)

theorem bsd : Finite E.Sha ∧ 0 < E.B ∧ analyticOrderAt E.entireL 1 = E.rank ∧
    iteratedDeriv E.rank E.entireL 1 / E.rank.factorial = E.B :=
  ⟨inferInstance,E.B_pos,(bsd_two E).coefficients⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
