module

public import OAI.NumberTheory.Langlands.AG.Op.Composition

/-! Pasting composition formulas. -/

public section
open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
    {X Y Z D A : C} {i : Y ⟶ X} {j : Z ⟶ Y} {k : Z ⟶ X} {u : D ⟶ Z}

lemma pad
    {a : A ⟶ X} {b : Z ⟶ A}
    {p : Op i} {q : Op j} {r : Op a} {s : Op b}
    {ej : j ≫ i = k} {eb : b ≫ a = k}
    (e : p.thenAs q ej = r.thenAs s eb)
    (hi : BRep i) (hj : BRep j) (ha : BRep a) (hb : BRep b)
    (hu : BRep u) (t : Op u)
    {j' : D ⟶ Y} {b' : D ⟶ A} {k' : D ⟶ X}
    (uj : u ≫ j = j') (ub : u ≫ b = b')
    (ej' : j' ≫ i = k') (eb' : b' ≫ a = k') :
    p.thenAs (q.thenAs t uj) ej' = r.thenAs (s.thenAs t ub) eb' := by
  have g : u ≫ k = k' := by rw [← ej, ← Category.assoc, uj, ej']
  rw [← assoc _ _ _ hi hj hu ej g, ← assoc _ _ _ ha hb hu eb g,e]


lemma slide
    {j' : D ⟶ A} {v : A ⟶ Y} {i' : A ⟶ X} {b : D ⟶ Y} {k' : D ⟶ X}
    (p : Op i) (q : Op j) (t : Op v)
    (hi : BRep i) (hj : BRep j) (hv : BRep v)
    (s : IsPullback u j' j v)
    (vi : v ≫ i = i') (uj : u ≫ j = b)
    (e : b ≫ i = k') (e' : j' ≫ i' = k') :
    (p.thenAs t vi).thenAs (q.base s) e' =
      p.thenAs (q.thenAs (t.base s.flip) uj) e := by
  rw [assoc _ _ _ hi hv (hj.base s) _ _ (s.w.symm.trans uj) e, interchange _ _ hj hv s uj]

end OAI.NumberTheory.Langlands.AG.Op

