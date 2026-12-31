module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Tile
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Solve

/-! # Admissibility of the wide axis for the jump solver -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField

variable [Scale]

instance : EmissionCurve.Shoal.Admits wideAxis where
  full := rfl
  cap := ⟨Real.exp (-Ex.K), Real.exp_le_exp.mpr (by norm_num [Ex.K]),
    Real.exp_le_one_iff.mpr (by norm_num [Ex.K]), rfl⟩

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
