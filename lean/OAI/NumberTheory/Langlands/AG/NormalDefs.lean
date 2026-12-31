module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

/-- Normal, with the convention of requiring **cover by domains** (étale).
Thus slightly stronger than stalkwise normal in general; also includes the
existence of étale maps covering the space. Does not require any finiteness
condition or sheaf condition. -/
def NormalP {k : Type} [CommRing k] (X : Space k) : Prop :=
  ∀ x : X.Pt, ∃ (A : CommAlgCat.{0} k) (f : Spec A ⟶ X),
    IsDomain A ∧ IsIntegrallyClosed A ∧ Etale f ∧ x ∈ Set.range (ptMap f)

end OAI.NumberTheory.Langlands.AG
