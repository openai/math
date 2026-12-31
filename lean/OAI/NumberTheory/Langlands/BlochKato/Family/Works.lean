module

public import OAI.NumberTheory.Langlands.BlochKato.Family
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Good augmented degrees
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN

variable {K : LabelKit} {G : Geo K}

/-- Projection improvement, for any pair of split reference lists. -/
def Family.Projects (f : Family G) (T : Test G) : Prop :=
  ∀ {A B} (z : T.Refs A) (w : T.Refs B),
    let F := f.aug T (T.tens z w)
    ∀ x ∈ F.dom, splitProj x ∈ F.dom ∧ F x ≤ F (splitProj x)

/-- Conditions for R3. -/
structure Family.Works (f : Family G) (T : Test G) : Prop where
  law : f.Law
  adds : f.Adds
  testLaw : T.Law
  testAdds : T.Adds
  admits : f.Admits T
  projects : f.Projects T

end OAI.NumberTheory.Langlands.BlochKato
