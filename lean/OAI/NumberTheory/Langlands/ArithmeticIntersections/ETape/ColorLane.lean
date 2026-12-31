module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color

/-!
# Cells as lanes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

namespace ETape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

@[instance_reducible] def lane (t : ETape P L) (B : Box L) :
    Lane (fun w => (t.T w).obj) where
  X w := (t.S B w).obj
  ev := t.ev B
  rad p := t.radS p B

namespace Color

variable {t : ETape P L} {F : GField} (c : t.Color F)

abbrev sat (B : Box L) (w : ℝ) (s : Set F.G) : Sb (t.S B w).obj :=
  (t.S B w).sat (c.cell B w s)

open Classical in
@[instance_reducible] def lane (B : Box L) (s : Set F.G) :
    Lane (fun w => (t.T w).obj) where
  X w := (c.sat B w s).obj
  ev w := (c.sat B w s).incl ≫ₐ t.ev B w
  rad p u w :=
    if h : ∃ f, f ≫ₐ (c.sat B u s).incl = (c.sat B w s).incl ≫ₐ t.radS p B u w
    then h.choose
    else 0

end Color
end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
