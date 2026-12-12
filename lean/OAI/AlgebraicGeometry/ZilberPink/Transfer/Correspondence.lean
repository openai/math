module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile

/-!
# Transfer from the exists_legendre variety

It's convenient to work with exists_legendre Shimura varieties. Suppose we've
covered S by correspondences Q between S and tiles (charts of exists_legendre
varieties). We need these properties:

* When projecting an irreducible W in Q to S, defect can only decrease,
  where the amplitude on Q is that on the tile (dimension of the special
  closure of the projection onto the tile).
* Closed irreducible Z in S can be lifted to some Q, attaining equality.

This allows formally lifting optima. To use it, we apply our results within
the enlarged tiles — with extra free variables and amplitude from the tile.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

variable {S : Type} [Var S]
variable (special : Set S → Prop)

structure Bridge where
  T : Tile
  spec : T.Spec
  Q : Set (S × T.Pow 1)
  lc : ZLC Q
  sub : Q ⊆ Prod.snd ⁻¹' T.base 1
  le {W : Set (S × T.Pow 1)} : ZI W → W ⊆ Q →
    (defect special (Prod.fst '' W) : ℤ) ≤ T.a (Prod.snd '' W) - (dimZ W : ℤ)

def Transfer (P : Bridge special → Prop) : Prop :=
  ∃ L : Finset (Bridge special), (∀ b ∈ L, P b) ∧
    ∀ Z : Set S, ZI Z → ZC Z →
      ∃ b ∈ L, ∃ W : Set (S × b.T.Pow 1), ZI W ∧ W ⊆ b.Q ∧ zcl (Prod.fst '' W) = Z ∧
        (b.T.a (Prod.snd '' W) : ℤ) - dimZ W ≤ defect special Z

end OAI.AlgebraicGeometry.ZilberPink
