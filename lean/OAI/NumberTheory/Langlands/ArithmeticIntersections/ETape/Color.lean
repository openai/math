module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Quote
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Field colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Coloring slots by a finite Galois group.
We use the right-action convention (color = inverse embedding). -/
structure Color (t : ETape P L) (F : GField) where
  cell (B : Box L) (w : ℝ) (s : Set F.G) : (t.S B w).Cut

variable {t : ETape P L} {F K : GField}

namespace Color

open MeasureTheory.Langlands

variable (c : t.Color F)

/-- Generic rules including `toric:fieldcost`. -/
structure Valid : Prop where
  union (B w s s') :
    c.cell B w (s ∪ s') = c.cell B w s ⊔ c.cell B w s'
  rank (B w s) :
    R.rank (c.cell B w s).obj = (t.S B w).rank * (haarProb F.G).real s
  rational (B w s) : (t.S B w).Rational (c.cell B w s)
  res {B C} (w s) : C ≤ B →
    (t.resG B C w).push (c.cell C w s) ≤ c.cell B w s
  rad (p B) {u w} (s) : u ≤ w →
    (t.radSG p B u w).push (c.cell B w s) ≤ c.cell B u s
  price (B w s) :
    -((t.S B w).d (c.cell B w s)).toReal ≤ B.quote F s t.mult w

def Refines (d : t.Color K) (c : t.Color F) (h : F ≤ K) : Prop :=
  ∀ B w s, d.cell B w (GField.res h ⁻¹' s) = c.cell B w s

end Color
end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
