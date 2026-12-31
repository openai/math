module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Valuative criteria: definitions

We state these testing properties with the canonical fraction field, and
will provide API with other choices as well.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Fraction ring as a `k`-algebra. -/
abbrev fracAlg (A : CommAlgCat.{0} k) : CommAlgCat.{0} k :=
  CommAlgCat.of k (FractionRing A)

/-- Map to the fraction ring. -/
abbrev toFrac (A : CommAlgCat.{0} k) : A ⟶ fracAlg A :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))

/-- Every valuative lifting problem has a solution. -/
def ValuativeExistence (f : X ⟶ Y) : Prop :=
  ∀ {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]
    (x : X (fracAlg V)) (y : Y V),
    f.app x = Y.map (toFrac V) y →
    ∃ z : X V, X.map (toFrac V) z = x ∧ f.app z = y

/-- Every valuative lifting problem has at most one solution. -/
def ValuativeUniqueness (f : X ⟶ Y) : Prop :=
  ∀ {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]
    (x z : X V),
    X.map (toFrac V) x = X.map (toFrac V) z →
    f.app x = f.app z →
    x = z

end OAI.NumberTheory.Langlands.AG
