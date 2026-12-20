module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-! # Eliminating finitely many axes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type}

/-- Eliminate coordinates in s by Schur complement. On matrices with
positive definite s-block, the form of the result is obtained by minimizing
over the eliminated coordinates. -/
def elimOn (A : HMat ι) (s : Finset ι) : HMat ι :=
  (A.restr s).schur (QMat.select (Subtype.val : s → ι) * A.mat) A

end OAI.NumberTheory.BSD.RADCOM.HMat
