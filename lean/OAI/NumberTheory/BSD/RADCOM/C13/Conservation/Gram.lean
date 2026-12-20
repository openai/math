module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs

/-!
# Rank Gram of a flat cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet
variable {T : Tower} {C : Sheet}

/-- Gram form of a flat cut, with rank as invariant. -/
def cutGram [C.Reg] [C.Tensor] [C.Length]
    (F : Pen T C) (Y : Tests T C) (X : HMat ℕ → C.Cut) : HMat ℕ → HMat ℕ :=
  (F.sub X).gram Y Ob.rk

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
