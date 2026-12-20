module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Synthetic tensor walls for vertical packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {C : Sheet}
local notation "D" => WallDom.rat

/-- The functor "multiply on the right, realize, evaluate at slot". -/
abbrev finallyAt [C.Tensor] (F : C.Map (W.R P)) (Y : C.Ob) (j : SlotV) : C.Map W.G :=
  (W.gv P j).comp (F.comp Y.tensorRight)

/-- Right-block cuts given by images of natural endomorphisms. -/
def Reads [C.Tensor]
    (b : Blocks) (Y : TensorWalls C) (F : C.Map (W.R P)) (z : C.Ob → PacketRF W P E) : Prop :=
  ∀ ⦃D' v⦄, (D b.r).Valid D' → PacketRow b.r v →
    ∀ B w g u,
    let H := finallyAt F (Y.X b.r D') (.slot B w)
    ∃ η : H.Trans H,
      ∀ ⦃A⦄, (D b.l).Valid A → ∀ S,
        (η.app (S * Y.X b.l A)).im = (z S).cut (A + D') B w v g u

/-- Compatibility of synthetic category realization with vertical packets. -/
structure Supplied [C.Tensor] [C.Length] (b : Blocks) (q : PacketRF W P E)
    (Y : TensorWalls C) (F : C.Map (W.R P)) (z : C.Ob → PacketRF W P E) : Prop where
  std : Y.IsStd b.pool false
  strict {A B} : (D b.l).Valid A → (D b.r).Valid B →
    Y.mul b.l b.r A B = (Y.X b.s (A + B)).id
  triangle : Y.Triangle b.pool
  basic (S) : (z S).Basic b.s S.rk
  price (S) {r : PRTest E} : r.Valid b.s → (z S).price b.s r = S.rk * q.price b.s r
  ob (S) {A} : (D b.s).Valid A → F.ob (S * Y.X b.s A) = (z S).X A
  wall (S) {p A} : (D b.s).Step p → (D b.s).Valid A →
    F.arr (S.id * Y.d b.s p A) = (z S).d p A
  reads : Reads b Y F z

def HasSupply (D₀ : ℕ → ℕ) (b : Blocks) (q : PacketRF W P E) : Prop :=
  ∃ (C : Sheet) (_ : C.Ab) (_ : C.Length) (_ : C.Ranked)
    (_ : C.Tensor) (_ : C.Rectangle) (_ : C.ProductLength) (_ : C.Biexact)
    (_ : C.Linear KB) (_ : C.Compatible KB)
    (Y : TensorWalls C) (F : C.Map (W.R P))
    (_ : F.Total) (_ : F.PP) (_ : F.LengthPreserving) (_ : F.Linear KB), ∃ z,
    Sep.CatSep D₀ C ∧ Supplied b q Y F z

class Supplier : Prop where
  supply
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {D₀ : ℕ → ℕ}
    (b : Blocks) :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Sep.CatSep D₀ W.N →
    ∃ M, ∀ (d : State W P E), d.Valid 1 →
      Optimization.Extreme (attainable W P E M) (d.cash M) →
      HasSupply D₀ b (d.window b.s)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
