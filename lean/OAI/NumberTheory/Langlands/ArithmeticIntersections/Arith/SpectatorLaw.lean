module

public import OAI.ArithmeticGeometry.Langlands.DenomCat.Tri
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# Involution lemma for bundle spectators

Interface to eventual systems in Paper 1.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

/-- Any braid-compatible involution on P u is realized by writing
P as D u. -/
def SwapLaw (R : Arith) : Prop :=
  ∀ {u : R.B}, Bundle.Neutral u → 0 < Bundle.rank u →
    ∀ {P : R.B} (s : Mor (P ⊗ₒ u) (P ⊗ₒ u)), Swap s →
      ∃ (D : R.B) (e : IsoA (D ⊗ₒ u) P), Realizes s e

/-- Slide criterion for integral maps, rank-one case. -/
def SlideLaw (R : Arith) : Prop :=
  ∀ {u : R.B}, Bundle.Neutral u → Bundle.rank u = 1 →
    ∀ {P Q : R.B} (f : Mor (P ⊗ₒ u) (Q ⊗ₒ u)), Slide f →
      ∃ g : Mor P Q, g ▷ₐ u = f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
