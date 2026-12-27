module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.EulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters

/-!
# Completion normalization

`Y` and `xi` are defined over ℚ. For general `A` over a number field,
we use `Y (A.coind ℚ)` and `xi (A.coind ℚ)`. The latter is the
*cleared* completion, with `(s * (s-1))^a` included.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common

/-- The completing factor (on the right). -/
def Y (A : ArtinRep ℚ) := arch A.dPlus A.dMinus A.logConductor

/-- The cleared completed function (on the right). -/
def raw (A : ArtinRep ℚ) (s : ℂ) :=
  (s * (s-1)) ^ A.invDim * Y A s * A.euler.L s

/-- The cleared completed function (continuation). -/
def xi (A : ArtinRep ℚ) : MFunc :=
  MFunc.continuation (raw A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
