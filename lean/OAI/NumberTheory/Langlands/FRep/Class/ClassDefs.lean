module

public import OAI.NumberTheory.Langlands.FRep.ClassDefs
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs

/-!
# Induction of classes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {H G : Type*} [Group H] [Group G]

/-- Induction on isomorphism classes. -/
def Class.ind (x : Class k H) (f : H →* G) [f.range.FiniteIndex] : Class k G :=
  (x.out.ind f).cl

end OAI.NumberTheory.Langlands.FRep
