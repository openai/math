module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dye
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN Lab

variable {K L : LabelKit} {G : Geo L}

def Slice.two (t : Time) : Slice :=
  .plus t.half t.half t (add_halves _)

def Time.dyadic (t : Time) : ℕ → Time
  | 0 => t
  | n+1 => (dyadic t n).half

namespace Grid

def ladder (R : Grid K L) (A : Lab K) (t : Time) : Ladder L where
  lab n := R.part (t.dyadic n) A
  join n := R.combine (.two (t.dyadic n)) A

variable {R : Grid K L} {A} {x : ∀ t, State G (R.part t A)}

theorem Consistent.two (hx : R.Consistent x) (t : Time) :
    push (R.combine (.two t) A) (x t.half ⊗ₑ x t.half) = x t :=
  Slice.tests_plus hx t.half t.half t (add_halves _)

theorem Consistent.square (hx : R.Consistent x) (t : Time) :
    (R.ladder A t).Square (fun n => x (t.dyadic n)) :=
  fun n => hx.two (t.dyadic n)

end Grid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
