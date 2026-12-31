module

public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs
public import OAI.NumberTheory.Langlands.RayDefs

/-!
# Installing temperature via an anchor line

We'll restrict to states parallel to the given compass direction;
this gives a new entropy geometry, with temperature measured in that
direction. (The input geometry typically has trivial temperature.)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}

/-- Candidate anchor lines on an entropy geometry. -/
structure Compass (G : Geo K) where
  line (A : Lab K) : ℝ → State G A
  zero (A) : line A 0 = 0
  isLine (A) : IsGeoLine (line A)
  push_line {A B} (e : Gate A B) (t) : push e (line A t) = line B t
  tens_line (A B) (t) : line A t ⊗ₑ line B t = line (A.prod B) t
  control {A B : Lab K} (e : Gate (A.prod B) (A.prod B))
      (he : ∀ a b, (e (a,b)).1 = a) (s t : ℝ) (h : t ≤ s) :
    push e (line A s ⊗ₑ line B t) = line A s ⊗ₑ line B t

namespace Compass

variable {G H : Geo K} (C : Compass G)

abbrev Parallel {A} (x : State G A) : Prop := GeoParallel (C.line A) x

def map (R : Solar G H) (h : ∀ A, IsGeoLine (fun t => R (C.line A t))) : Compass H where
  line A t := R (C.line A t)
  zero A := dist_eq_zero.mp (by rw [R.norm, C.zero, dist_self])
  isLine := h
  push_line e t := by rw [← R.map_push, C.push_line]
  tens_line A B t := by rw [← R.map_tens, C.tens_line]
  control e he s t h := by rw [← R.map_tens, ← R.map_push, C.control e he s t h]

end Compass

end OAI.NumberTheory.Langlands.EN
