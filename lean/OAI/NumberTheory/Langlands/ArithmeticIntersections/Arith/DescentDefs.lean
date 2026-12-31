module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Balanced descent properties

Addresses the exact cylinder-cut descent part of Paper 1 `amb:descent`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Interchange the last two (spectator) positions. -/
def spectatorSwap {C : Ac} [Tensor C] (P X Y : C) :
    IsoA ((P ⊗ₒ X) ⊗ₒ Y) ((P ⊗ₒ Y) ⊗ₒ X) :=
  (tAssoc P X Y).trans
    (((IsoA.refl P).tensor (tBraid X Y)).trans (tAssoc P Y X).symm)

variable {R : Arith}

/-- The cut is unchanged when lifted along either of the two replica embeddings. -/
def ReplicaCut {P H : R.G} (U : Sb (P ⊗ₒ H)) : Prop :=
  (spectatorSwap P H H).hom.push ((tRight H).sub U) = (tRight H).sub U

/-- Cuts descend through a nonzero neutral spectator. -/
def DescendsCuts (R : Arith) : Prop :=
  ∀ (P : R.G) (A : R.Bundle), A.Neutral → 0 < A.rank →
    ∀ U : Sb (P ⊗ₒ A.gen), ReplicaCut U → ∃ V, (tRight A.gen).sub V = U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
