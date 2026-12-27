module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves

/-!
# Three points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common WeierstrassCurve.Affine

def P : E.pts ℚ := Cubic.aff (W 1) (.id ℚ) 0 0 (by
  norm_num [equation_iff, W, model])

def Q : E.pts ℚ := Cubic.aff (W 1) (.id ℚ) 1 0 (by
  norm_num [equation_iff, W, model])

def R : F1.pts ℚ := Cubic.aff (W (-4)) (.id ℚ) 13 33 (by
  norm_num [equation_iff, W, model])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
