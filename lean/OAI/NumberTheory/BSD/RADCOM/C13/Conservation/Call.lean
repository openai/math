module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs

/-!
# Interval calls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

variable {T : Tower} {W : Coh}

/-- The bundle between saturated cuts. -/
def intervalObj (V : W.C.Ob) (l h : W.G.Cut) : W.C.Ob :=
  V.cell (W.sat V l) (W.sat V h)

/-- Call of the interval bundle. We signal a shift u, i.e. strike -u. -/
def iCall (V : W.C.Ob) (l h : W.G.Cut) (u : ℝ) : ℝ :=
  (W.slope (intervalObj V l h)).call (-u)

variable (F : Pen T W.C)

/-- Call as a function on widths, for the interval between L and H. -/
def call (L H : HMat ℕ → W.G.Cut) (u : ℝ) (b : HMat ℕ) : ℝ :=
  iCall (F.obj b) (L b) (H b) u

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
