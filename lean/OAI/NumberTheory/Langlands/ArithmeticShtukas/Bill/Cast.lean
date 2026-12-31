module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial

/-!
# Cast of slots for a colored stage

A plain pin slot O (with all prices), a color slot C, and a stage H
(mapping left to C and right to O per pin index). The active category
of O is a dial, for accounting in sweep steps. Prices on C and H
will only be used at heights ≥1. Plain stage objects are a specified
class for raw access.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay

abbrev Index := Equiv.Perm ℕ

structure Base extends Dial where
  Coef : TriCat.{0}
  Q : Price Coef
  Γ : ℚ → toDial.C.Obj ⥤ Coef

@[instance_reducible]
def Base.slot (b : Base) : RatSlot where
  Act := b.C.triCat
  P := b.price
  Coef := b.Coef
  Q := b.Q
  Γ := b.Γ

structure Cast where
  base : Base
  C : RatSlot
  act : TriCat.{0}
  price : ℍ → Price act
  left : act ⥤ C.Act
  right : Index → act ⥤ base.slot.Act
  fiber : Index → C.Coef ⥤ base.slot.Coef
  plain : act → Prop
  shift : Index → C.Act ⥤ C.Act

variable (X : Cast)

abbrev Cast.O := X.base.slot

@[instance_reducible]
def Cast.H : RatSlot where
  Act := X.act
  P := X.price
  Coef := X.C.Coef
  Q := X.C.Q
  Γ x := X.left ⋙ X.C.Γ x


/-- Finite approximation by arrows of arbitrarily small cone mass. -/
def Netted {D : TriCat.{0}} (P : Price D) (s : Set D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t ⊆ s, t.Finite ∧ ∀ v ∈ s, ∃ v₀ ∈ t, ∃ u, D.ext v₀ v u ∧ P.mass u ≤ ε

def Cast.portable : Carry X.H :=
  fun s => (∀ v ∈ s, X.plain v) ∧ Netted (X.H.P I) s

def Sensor {D : TriCat.{0}} (P : Price D) (f : D → ℝ) : Prop :=
  IsCharge f ∧ ∃ c : ℝ, ∀ v, |f v| ≤ c * P.mass v

/-- Readings can be approximated, including for representatives at
a given phase (slight width loss). -/
def Reflects {D E : TriCat.{0}} (P : Price D) (Q : Price E) (f : D ⥤ E) : Prop :=
  ∀ g, Sensor Q g → ∀ ⦃p q v⦄, Q.Icc p q v → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ w, P.Icc (p-ε) (q+ε) w ∧
      |P.mass w - Q.mass v| ≤ ε ∧ |g (f.obj w) - g v| ≤ ε

def Divisible {D : TriCat.{0}} (P : Price D) : Prop :=
  ∀ g, Sensor P g → ∀ ⦃p q v⦄, P.Icc p q v → ∀ ⦃c : ℝ⦄, 0 < c →
    ∃ w, P.Icc p q w ∧ P.mass w = c * P.mass v ∧ g w = c * g v

structure Cast.Bright : Prop where
  left (z : ℍ) : 1 ≤ z.im → (X.H.P z).Display (X.C.P z) X.left
  right i (z : ℍ) : 1 ≤ z.im → (X.H.P z).Display (X.O.P z) (X.right i)
  fiber i : X.H.Q.Display X.O.Q (X.fiber i)
  shift i : (X.C.P I).Display (X.C.P I) (X.shift i)
  coals (c : ℝ) : Netted X.H.Q (Coals X.H c)
  scale : Divisible (X.C.P I)
  reflect : Reflects (X.H.P I) (X.C.P I) X.left

structure Cast.Light (G : Grid) : Prop where
  color : LensLaw G X.C
  stage : LensLaw G X.H

