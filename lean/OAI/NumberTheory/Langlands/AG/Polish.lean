module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Space

/-!
# Carrying a relative cycle to perfection

We need this operation for flat projections like weighted projective bundles.
It will evaluate relative to any perfect base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y : Space k}

/-- Perfect the source of a map. -/
def polish (f : Y ⟶ X) : Y.perfection p ⟶ X :=
  perfection.proj p Y ≫ f

variable [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Orient by flat pullback then inverse push along perfection.
Only used for BFlat maps of suitable spaces. -/
def polishOp (f : Y ⟶ X) : Op (polish p f) := by
  classical
  exact if h : BEquiv (perfection.proj p Y)
    then (flatOp f).thenAs h.op rfl else 0

lemma polishOp_eq (f : Y ⟶ X) (h : BEquiv (perfection.proj p Y)) :
    polishOp p f = (flatOp f).thenAs h.op rfl :=
  dite_eq_left h

end OAI.NumberTheory.Langlands.AG
