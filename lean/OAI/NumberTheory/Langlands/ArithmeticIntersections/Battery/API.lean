module

public import OAI.NumberTheory.Langlands.Active.ActiveSpectate
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Battery theorem: interface

Supplying SP §5.10.3 for P1 split input.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

open scoped Ac

/-- Active arrows with spectator (battery) `B`. -/
abbrev H {C : Ac} [Tensor C] (B X Y : C) := Mor (B ⊗ₒ X) (B ⊗ₒ Y)

/-- Two arrows with spectator commute when applied on separate factors using the
same spectator. -/
abbrev Comm {C : Ac} [Tensor C] {B X X' Y Y' : C} (f : H B X X') (g : H B Y Y') :=
  (Active.spectate B).Commute f g

class Law : Prop where
  /-- Promote a pair of commuting arrows with spectator to an extension. -/
  pair {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    (X Y Z : C) (hxz : len C X = len C Z)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (B : C) (f : H B X Y) (g : H B Y Z), Comm f f ∧ Comm f g ∧ Comm g g ∧
        (len C X - ε) * len C B < (len C).rk (f ≫ₐ g)) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)),
      F.toAF.Exact ∧ (∀ A, len D (F A) = len C A) ∧ (f ≫ₐ g).IsIso
  /-- Promote a single arrow with spectator, tested after precomposition with an old
  arrow, which is carried through to the extension. -/
  arrow {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {X Y : C} (i : Mor X Y) (Z : C) (hxz : len C X = len C Z)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (B : C) (g : H B Y Z), Comm g g ∧
        (len C X - ε) * len C B < (len C).rk (B ◁ₐ i ≫ₐ g)) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (g : Mor (F Y) (F Z)),
      F.toAF.Exact ∧ (∀ A, len D (F A) = len C A) ∧ (F.map i ≫ₐ g).IsIso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
