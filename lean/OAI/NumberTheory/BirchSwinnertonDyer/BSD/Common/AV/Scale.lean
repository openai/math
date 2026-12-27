module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ScaleImpl.ScaleImpl

/-!
# The period over a totally real extension
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open NumberField

theorem period_bc_totallyReal (A : AV ℚ) (L : Type) [Field L] [NumberField L] [Places L]
    [IsTotallyReal L] (h : A.GoodRam L) :
    Real.sqrt |(discr L : ℝ)| ^ A.dim * (A.bc (algebraMap ℚ L)).period =
      A.period ^ Module.finrank ℚ L := by
  exact ScaleImpl.main L A h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
