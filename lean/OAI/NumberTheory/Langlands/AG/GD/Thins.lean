module

public import OAI.NumberTheory.Langlands.AG.EQC.Spans
public import OAI.NumberTheory.Langlands.AG.GD.Trim
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.Bund

/-!
# Extension of generation from invariant closed support
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X : Space k}

def GD.Thins (G : GD X) (s : Set X.Pt) : Prop :=
  ∀ (M : EQC G) (_ : M.val.IsFinite) (n : ℕ),
    ((EQC.pull (G.restrictMap (X.red s).ι)).obj M).Spans n →
      ∃ I : QIdeal X, G.KeepsIdeal I ∧ I.FG ∧ I.vanishing = s ∧
        ((EQC.pull (G.restrictMap I.zeros.ι)).obj M).Spans n

end OAI.NumberTheory.Langlands.AG
