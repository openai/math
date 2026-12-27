module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BImpl.BImpl

/-!
# Arithmetic constant comparator (API)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

variable {K : Type} [Field K] [NumberField K]

theorem Arithmetic.B_eq [Places K] (A : AV K) (X : Arithmetic A.spec) :
    X.B = A.B := by
  exact BImpl.B_eq A X

theorem Points.IsAV.nonempty_arithmetic {A : Points K} (h : A.IsAV) :
    Nonempty (Arithmetic A) := by
  exact BImpl.data h.av

theorem footing [Places K] (A : AV K) [Finite A.Sha] :
    Footing A.spec := by
  exact BImpl.footing A

omit [NumberField K] in
theorem rank_eq (A : AV K) : A.spec.rank = A.rank := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
