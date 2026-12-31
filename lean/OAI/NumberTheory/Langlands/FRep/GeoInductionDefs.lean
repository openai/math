module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
public import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Induction of Galois representations

Defined with a finite-index hypothesis; automatic instance for number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k K L : Type} [Field k] [Field K] [Field L]

/-- Induction along the restriction homomorphism of Galois groups. -/
abbrev galInd (X : FRep k (AbsGal L)) (f : ClosureHom K L)
    [f.galMap.toMonoidHom.range.FiniteIndex] : FRep k (AbsGal K) :=
  X.ind f.galMap.toMonoidHom

end OAI.NumberTheory.Langlands.FRep
