module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh

/-!
# Sample coefficients as primaries
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open P4

variable (Y : SampleSeed)

theorem low : Y.coeff.IsLow := by
  cases Y with
  | tate => exact Coeff.isLow_tate
  | ell E => exact E.toGS.cof_low
  | rose => exact Coeff.isLow_tate.gauss

@[expose, instance_reducible]
def primary [on : HighOn] (n : ℕ) : Primary :=
  ⟨Y.obj n, Y.low.shift n on⟩

lemma primary_obj [HighOn] (n : ℕ) : (Y.primary n).obj = Y.obj n := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
