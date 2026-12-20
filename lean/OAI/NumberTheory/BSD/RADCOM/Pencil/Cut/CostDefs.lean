module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

/-! Pointwise costs of generic cuts, used in width calculations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Degree of the bundle under the cut. -/
abbrev cutDeg (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.deg (F.obj u) (X u)

/-- Degree of the quotient by the cut (cost). -/
abbrev qdeg (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : ℝ :=
  W.qdeg (F.obj u) (X u)

end OAI.NumberTheory.BSD.RADCOM.Pen
