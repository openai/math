module

public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.Equiv

/-!
# A reduced ordinary model for a branch

After pullback, branches agree up to perfect equivalence,
with a common classifier.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

def Branch.Grounded (p : ℕ) (k : Type) [Field k] [Fact p.Prime] [CharP k p]
    [PerfectRing k p] : Prop :=
  ∀ (X Z E : Space k), QP X →
    ∀ (i : Z ⟶ E) (q : E ⟶ X.perfection p), IsClassifier (i ≫ q) i q →
    ∃ (W D : Space k) (j : W ⟶ D) (r : D ⟶ X),
      QP W ∧ Reduced W ∧ IsClassifier (j ≫ r) j r ∧
      ∃ (g : E ⟶ D), IsPullback g q r (perfection.proj p X) ∧
      ∃ (U : Space k) (a : U ⟶ W) (b : U ⟶ E),
        IsPullback a b j g ∧ IsClassifier (b ≫ q) b q ∧
        Set.range (ptMap b) = Set.range (ptMap i) ∧
        PerfectEquiv p (pb.fst i b) ∧ PerfectEquiv p (pb.snd i b)

end OAI.NumberTheory.Langlands.AG
