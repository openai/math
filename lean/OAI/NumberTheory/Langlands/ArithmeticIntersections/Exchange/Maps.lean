module

public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Exchange maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {B X Y : C}

/-- Keep an existing battery arrow, adding a passive spectator. -/
def carry (f : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) (S : C) :
    Mor ((B ⊗ₒ S) ⊗ₒ X) ((B ⊗ₒ S) ⊗ₒ Y) :=
  (tSwapRight B S X).hom ≫ₐ f ▷ₐ S ≫ₐ (tSwapRight B Y S).hom

/-- Exchange at a fresh battery position, changing a second summand to a first. -/
def fresh (B X Y : C) :
    Mor ((B ⊗ₒ bip X Y) ⊗ₒ X) ((B ⊗ₒ bip X Y) ⊗ₒ Y) :=
  (B ◁ₐ bip.snd) ▷ₐ X ≫ₐ (tSwapRight B Y X).hom ≫ₐ (B ◁ₐ bip.inl) ▷ₐ Y

def grow (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) :
    Mor ((B ⊗ₒ bip X Y) ⊗ₒ X) ((B ⊗ₒ bip X Y) ⊗ₒ Y) :=
  carry e _ + fresh B X Y

/-- Exchange battery with n positions. -/
def acc (X Y : C) : ℕ → C
  | 0 => tUnit C
  | n+1 => acc X Y n ⊗ₒ bip X Y

/-- Sum of exchanges at n battery positions. -/
def exchange (X Y : C) : (n : ℕ) → Mor (acc X Y n ⊗ₒ X) (acc X Y n ⊗ₒ Y)
  | 0 => 0
  | n+1 => grow (exchange X Y n)

/-- Test an exchange arrow by restriction along i. -/
def run (i : Mor Y X) (e : Mor (B ⊗ₒ X) (B ⊗ₒ Y)) : Mor (B ⊗ₒ Y) (B ⊗ₒ Y) :=
  B ◁ₐ i ≫ₐ e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange
