module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SplitAV

/-!
# Weil restriction: basic definitions for abelian varieties

For finite extensions of perfect fields.
See `WeilRes.lean` for the adjunction API.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable (K : Type) [Field K] [PerfectField K]
variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

namespace GS

-- Keep the perfectness parameter for a uniform instance API;
-- `GS.hasRes_field` in `GS/Field.lean` holds over any field.
theorem hasRes_of_ft (K : Type) [Field K] [PerfectField K]
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (X : GS L) [X.FiniteType] : HasRes K X := by
  exact hasRes_field K X

attribute [instance] hasRes_of_ft

theorem res_finiteType (X : GS L) [X.FiniteType] : (X.res K).FiniteType := by
  exact res_finiteType_impl K X

theorem res_isAV (X : GS L) [X.IsAV] : (X.res K).IsAV := by
  exact res_isAV_impl K X

attribute [instance] res_finiteType res_isAV

end GS

namespace AV

@[expose, instance_reducible]
def res (A : AV L) : AV K where
  toGS := A.toGS.res K
  isAV := GS.res_isAV K A.toGS

abbrev resEval (A : AV L) :
    ((A.res K).bc (algebraMap K L)).Hom A :=
  A.toGS.resEval K

abbrev resMap {A B : AV L} :
    A.Hom B →+ (A.res K).Hom (B.res K) :=
  GS.resMap K

abbrev resPts (A : AV L) : (A.res K).pts K ≃+ A.pts L :=
  A.toGS.resPts K

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
