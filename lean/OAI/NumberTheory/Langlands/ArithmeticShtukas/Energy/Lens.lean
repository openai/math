module

public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.CompleteDef

/-! JP energy: compare cones against zero-arrow cones, charging a band of fees on top of mass. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open CategoryTheory

structure Lens where
  lo : ℝ
  hi : ℝ
  ε : ℝ
  left : -3 / 4 ≤ lo
  right : hi ≤ -1 / 4
  lt : lo < hi
  pos : 0 < ε
  small : ε ≤ 1 / 32

namespace Lens

variable (ω : Lens)

abbrev a := ω.lo + 1
abbrev b := ω.hi + 1

variable {C : TriCat.{0}} (P : Price C) (v : C → ℝ) {X Y : C}

def bad (X : C) : ℝ := P.mass X + ω.ε * P.bandHigh v ω.a ω.b X

def E (z : X ⟶ Y) : ℝ := ω.bad P v (C.coneObj z) - ω.bad P v (C.coneObj (0 : X ⟶ Y))

theorem zero : ω.E P v (0 : X ⟶ Y) = 0 := sub_self _

def strip (X : C) : ℝ := P.mass (P.piece ω.a (ω.b + 2 * ω.ε) X)

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
