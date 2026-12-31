module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment

/-!
# Natural transformations of arithmetic maps

A natural transformation at the generic level lifts uniquely to the coherent
level if it is integral on a spanning family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

/-- The square of natural transformations commutes with generic fiber comparison. -/
def AddMap.Square (m n : AddMap R S) (c : AT m.c n.c) (g : AT m.g n.g) : Prop :=
  ∀ X, S.η.map (c.app X) ≫ₐ (n.fiber.app X).hom = (m.fiber.app X).hom ≫ₐ g.app (R.η X)

/-- Integrality at a form. -/
def AddMap.IntOn (m n : AddMap R S) (g : AT m.g n.g) (X : R.G) (L : Form X) : Prop :=
  (m.form L).Integral (n.form L) (g.app X)

/-- Integrality propagation and unique lifting. -/
class SquareAPI : Prop where
  interval {R S : Arith} {m n : AddMap R S} {g : AT m.g n.g}
    {X Y : R.G} {L : Form X} {M : Form Y} :
    m.IntOn n g X L → L.Interval M → m.IntOn n g Y M
  lift {R S : Arith} (m n : AddMap R S) (g : AT m.g n.g) :
    (∀ X L, m.IntOn n g X L) → ∃ c, m.Square n c g
  unique {R S : Arith} {m n : AddMap R S} {g} {c d} :
    m.Square n c g → m.Square n d g → c = d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
