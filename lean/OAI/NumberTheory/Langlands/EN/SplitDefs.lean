module

public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Split projection

Metric projection onto the split locus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- A split state. -/
def IsSplit (x : State G (A.prod B)) : Prop :=
  ∃ a b, x = a ⊗ₑ b

/-- Split projection as a pair of states (on the two registers). -/
def split (x : State G (A.prod B)) : State G A × State G B :=
  Classical.epsilon fun p => ∀ a b, dist x (p.1 ⊗ₑ p.2) ≤ dist x (a ⊗ₑ b)

/-- Split projection, recombined. -/
def splitProj (x : State G (A.prod B)) : State G (A.prod B) :=
  (split x).1 ⊗ₑ (split x).2

/-- Projection respects grouped products (conclusion (i) of
`Wflag:lem:EN1-projection`). -/
class Split (G : Geo K) : Prop where
  grouped {A B C D : Lab K} (x : State G (A.prod B)) (y : State G (C.prod D)) :
    split (push (.shuffle A B C D) (x ⊗ₑ y)) =
      ((split x).1 ⊗ₑ (split y).1, (split x).2 ⊗ₑ (split y).2)

end OAI.NumberTheory.Langlands.EN
