module

public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Splicing rates for physical entropy geometries
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit}

/-- Binary splicing of rates in entropy geometry.

The intended use is with the same label at three rates: the register on
the sum rate agrees with the product register at the two rates, giving a
product map on states with all the properties here.
-/
structure Splice (G H J : Geo K) where
  join {A : Lab K} : State G A → State H A → State J A
  dist_join {A} (x x' : State G A) (y y') :
    dist (join x y) (join x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  join_zero (A) : join (A := A) 0 0 = 0
  join_push {A B} (e : Lab.Gate A B) (x y) :
    join (push e x) (push e y) = push e (join x y)
  join_tens {A B} (x : State G A) (x' : State G B) (y y') :
    join (x ⊗ₑ x') (y ⊗ₑ y') = join x y ⊗ₑ join x' y'
  join_warm {A} (t : ℝ) (x : State G A) (y) :
    join (warm x t) (warm y t) = warm (join x y) t
  split_join {A B : Lab K} (x : State G (A.prod B)) (y) :
    split (join x y) =
      (join (split x).1 (split y).1, join (split x).2 (split y).2)

end OAI.NumberTheory.Langlands.EN
