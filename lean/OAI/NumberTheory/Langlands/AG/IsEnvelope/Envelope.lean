module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs

/-!
# Excisive envelopes

An abstraction for the envelope of a branch. We only need lifting of a
closed branch with clopen graph, not uniqueness or a specific construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k]
variable {X Y Z : Space k}

/-- An excisive envelope. -/
structure IsEnvelope (f : Z ⟶ X) (i : Z ⟶ Y) (p : Y ⟶ X) : Prop where
  branch : Branch f
  w : i ≫ p = f
  closedImm : ClosedImm i
  diagonal : OpenImm (Space.diagonal p)
  lift {J T : Space k} {a : J ⟶ Z} {j : J ⟶ T} {b : T ⟶ X}
    (e : a ≫ f = j ≫ b) (hj : ClosedImm j) (ho : OpenImm (pb.lift a j e)) :
    ∃ c : T ⟶ Y, c ≫ p = b ∧ IsPullback a j i c

end OAI.NumberTheory.Langlands.AG
