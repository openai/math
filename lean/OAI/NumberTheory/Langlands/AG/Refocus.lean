module

public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.Bank
public import OAI.NumberTheory.Langlands.AG.EO.Profile

/-!
# Reading EO globally on branches via the single sheet palette
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open palette

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Any palette-supported operation reconstructs a unique branch operation,
also after evaluating EO on profiles. -/
structure Refocus : Prop where
  branch {X Z : Space k} {f : Z ⟶ X} (hf : Branch f) :
      Colorable f ∧ Nonempty (Wrap f)
  equivalence {X Z : Space k} {f : Z ⟶ X} (w : Wrap f) :
      range (ptMap w.mark) = cap f Unit ∧
      Function.Bijective w.focus ∧
      ∀ x n, (w.focus x).HasDegree n ↔ x.HasDegree n
  natural {Y X Z X' Z' : Space k} {G : GD Y} {s : Set Y.Pt} (y : EO G s)
      {f : Z ⟶ X} {f' : Z' ⟶ X'} {a b}
      (cf : Colorable f) (sq : IsPullback a f' f b)
      (w : Wrap f) (w' : Wrap f')
      {P : EO.Profile G (palette f Unit)} {P' : EO.Profile G (palette f' Unit)}
      {h : P.Cut s (cap f Unit)} {h' : P'.Cut s (cap f' Unit)} :
      P'.Over P (bank cf sq Unit) →
      ∀ α, P.act h y = w.focus α → P'.act h' y = w'.focus (α.base sq)

end OAI.NumberTheory.Langlands.AG
