module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FieldImpl

/-!
Representability of restriction of scalars for finite-type group schemes
over any field extension of finite degree.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  (X : GS L) [X.FiniteType]

theorem hasRes_field : HasRes K X := by
  exact hasRes_field_impl K X

theorem res_field_finiteType [HasRes K X] : (X.res K).FiniteType := by
  exact res_field_finiteType_impl K X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
