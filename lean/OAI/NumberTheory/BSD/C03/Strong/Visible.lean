module

public import OAI.NumberTheory.BSD.C03.Core

/-!
The cuts retained in trimming.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} (B : A.Bundle)

/-- Rank approximability by rational cuts. -/
def Visible (X : B.Cut) : Prop := X ∈ closure {X | B.Good X}

theorem closed_visible : IsClosed {X | B.Visible X} := isClosed_closure

theorem visible [A.Dense] (X : B.Cut) : B.Visible X :=
  Dense.dense B X

variable {B} {X : B.Cut}

theorem Good.visible (h : B.Good X) : B.Visible X := subset_closure h

theorem Visible.extend (h : B.Visible X) {p : B.Cut → Prop}
    (hcl : IsClosed {Y | p Y}) (hp : ∀ Y, B.Good Y → p Y) : p X :=
  closure_minimal (fun Y => hp Y) hcl h

end Bundle
end OAI.NumberTheory.BSD.AC
