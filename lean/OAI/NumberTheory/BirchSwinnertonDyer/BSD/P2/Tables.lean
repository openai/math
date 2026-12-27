module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Jets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Desk


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open H Gauss Clone

variable {ι : Type} {P : ι → Pencil}

/-- A marked cut in a table. -/
inductive Table.Marked {X : Type*} (s : Table P X) : X → Prop
  | cut {Q : Pole} (hq : 0 ≤ Q) : Table.Marked s (s.cut Q)
  | jet (i x a) : Table.Marked s (s.jet i x a)

/-- Clones for all tables **at one desk**, across all widths. -/
def Tape.Jets.Clones {A : Arith} {T : Tape A} (J : T.Jets P) : Prop :=
  ∃ d : Desk (TensorCat.of A.G),
    ∀ w, d.Covers (A.η.obj (T.obj w)) (J.table w).Marked

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
