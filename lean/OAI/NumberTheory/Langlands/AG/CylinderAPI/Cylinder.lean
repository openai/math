module

public import OAI.NumberTheory.Langlands.AG.Acyclic
public import OAI.NumberTheory.Langlands.AG.Space.Lift

/-! # Affine acyclicity tests -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space


variable (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)]

class CylinderAPI : Prop where
  basis (X : Space k) [Good X] :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (f : Spec A ⟶ X),
      Good (Spec A) ∧ BAcyclic f
  cylinder (A : CommAlgCat.{0} k) [PerfectRing A p] :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p)
      (f : A ⟶ B) (s t : B ⟶ A) (x : B),
      BAcyclic (Spec.map f) ∧ f ≫ s = 𝟙 A ∧ f ≫ t = 𝟙 A ∧ s x = 0 ∧ t x = 1

end OAI.NumberTheory.Langlands.AG
