module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Approximation of morphisms -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L X Y : Space k}

/-- A map has the approximation property with respect to a limiting
system if all lifts through that map over a stage are already induced
at some stage, with uniqueness after passing further up. -/
structure Approx (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i)
    (f : X ⟶ Y) : Prop where
  lift {i : ι} (x : L ⟶ X) (y : s.obj i ⟶ Y) (e : x ≫ f = π i ≫ y) :
    ∃ (j : ι) (a : i ≤ j) (x' : s.obj j ⟶ X), π j ≫ x' = x ∧ x' ≫ f = s.map a ≫ y
  uniq {i : ι} (x x' : s.obj i ⟶ X) (e : x ≫ f = x' ≫ f)
      (h : π i ≫ x = π i ≫ x') :
    ∃ (j : ι) (a : i ≤ j), s.map a ≫ x = s.map a ≫ x'

/-- The approximation property for directed systems of affines. -/
def AffineApprox (f : X ⟶ Y) : Prop :=
  ∀ {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {s : InvSystem k ι}
    {L : Space k} {π : (i : ι) → L ⟶ s.obj i},
    s.IsLimit π → (∀ i, IsAffine (s.obj i)) → s.Approx π f

end OAI.NumberTheory.Langlands.AG.InvSystem
