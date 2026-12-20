module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Block

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- Repeat each coordinate of a column n times, normalized. -/
def repMat (D : Type) [Finite D] (n : ℕ) : QMat (D × Fin n) D :=
  (Real.sqrt n)⁻¹ • QMat.select Prod.fst

def repDiag (a : ℕ) {D : Type} [Finite D] (n : ℕ) (C : HMat D) :
    HMat (D × Fin n) :=
  (a : ℝ)⁻¹ • 1 + (C - 1).push (repMat D n)

end OAI.NumberTheory.BSD.RADCOM.C10
