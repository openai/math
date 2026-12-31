module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelRat

/-!
# Directed prices with Euclidean widths

Intermediate outcome towards the high-dimensional lower bound.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Classical

structure Price.Alpine {C : Ac.{0}} [Tensor C] [QLinear C] [Abel C] [Measured C]
    {E : Type} [NormedAddCommGroup E] (p : Price C E) : Prop where
  law : p.Law (fun _ => True)
  cheap (q : ℚ) : q ≠ 0 → p.scalar (q • aid (tUnit C)) = 0
  width (x y : E) (s t : ℝ) :
    p.width {(x, s), (y, t)} = √(‖x-y‖ ^ 2 + (s-t) ^ 2)
  size {X Y : C} (f : Mor X Y) (c d : ℝ≥0) : p.size c d f ≤ 0
  warm (X : C) (hx : 0 < len C X) (s t : ℝ) (h : s ≤ t) (c d : ℝ≥0) :
    ⊥ < p.cost (.leaf X s c) (.leaf X t d) (aid X)

def Mountain (C : Ac.{0}) [Tensor C] [QLinear C] [Abel C] [Measured C]
    (E : Type) [NormedAddCommGroup E] : Prop :=
  ∃ p : Price C E, p.Alpine

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
