module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Integer

/-! # Area-preserving cylindrical coordinates for Paper II -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField

variable [Scale]

def area (x : AsymptoticVector3) : 𝓡 := (x 0 ^ 2 + x 1 ^ 2) / 2

/-- Axial, angular and area coordinates. -/
def polar (z θ Y : 𝓡) : AsymptoticVector3 :=
  ![csqrt (2 * Y) * ccos θ, csqrt (2 * Y) * csin θ, z]

/-- Cylindrical components of a vector: axial, angular and relative radial rates. -/
def polarVec (x : AsymptoticVector3) (X A W : 𝓡) : AsymptoticVector3 :=
  ![W * x 0 - A * x 1, W * x 1 + A * x 0, X]

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
