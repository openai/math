module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
Incidence cube for the presentation of paths by a relative pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bits

open CategoryTheory

variable {d : ℕ}

abbrev Slot (d : ℕ) := Fin (d+1) → Bool

def deg (v : Slot d) : ℤ :=
  1 - ∑ l, if v l then 1 else 0

def Edge (v w : Slot d) : Prop :=
  (∀ l, v l ≤ w l) ∧ deg v = deg w + 1

def Tuple {A : Type} (v : Slot d) (a z : A) (p : Fin (d+2) → A) : Prop :=
  p 0 = z ∧ p (Fin.last (d+1)) = a ∧ ∀ l, v l = false → p l.castSucc = p l.succ

universe u v

open Classical in
def inc {C : Type u} [Category.{v} C] (D : Dia C) (i j : D.I) : ℤ :=
  (D.δ i).run (fun b => if b.1 = j then 1 else 0)

/-- Signed cube, without objects. -/
structure Cube (d : ℕ) {C : Type u} [Category.{v} C] (D : Dia C) where
  bit : D.I ≃ Slot d
  degree (i) : D.deg i = deg (bit i)
  signed (i j) : Edge (bit i) (bit j) → inc D i j = 1 ∨ inc D i j = -1
  zero (i j) : ¬ Edge (bit i) (bit j) → inc D i j = 0

variable {k : Type} [Field k] {X : QP k}

/-- Incidence cube of face intersections. -/
structure Cech (d : ℕ) (D : Dia (QP k)) (a z : QP.trivial k ⟶ X)
    extends Cube d D where
  coord (i : D.I) (l : Fin (d+2)) : D.X i ⟶ X
  tuple (i) {R : Type} [CommRing R] (f : k →+* R) (y : (D.X i).space.pt f) :
    Tuple (bit i) (a.hom.app f ()) (z.hom.app f ()) (fun l => (coord i l).hom.app f y)
  fill (i) {R : Type} [CommRing R] (f : k →+* R) (p : Fin (d+2) → X.space.pt f) :
    Tuple (bit i) (a.hom.app f ()) (z.hom.app f ()) p →
    ∃! y, ∀ l, (coord i l).hom.app f y = p l
  compat (i) : (D.δ i).All fun b => ∀ l, b.2 ≫ coord b.1 l = coord i l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bits
