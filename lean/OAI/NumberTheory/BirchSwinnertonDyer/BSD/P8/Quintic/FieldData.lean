module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticData

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

def fieldData : BSDSpec.Quintic.FieldData H where
  rot := rot
  b := B ℚ 0
  gen := rfl
  root := by
    change beta 0 = _
    rw [beta_zero, ξ_exp]
  step := (orbit.push 1 0).trans (Subtype.ext (beta_step 0))
  add i j := (orbit.mul i j).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
