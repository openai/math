module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# The path Čech diagram

The Boolean lattice describes **cuts** between consecutive coordinates: a false bit
imposes equality; all-true thus gives the whole d-fold product, the other slots give the
faces and intersections.

Preservation of all coordinates means the *total* integer between adjacent slots describes
the actual differential (no matter any repetition of a map in its presentation). We specify
Čech signs up to overall sign at each slot: each incidence number is a unit, and products
around the two ways on a square are opposite by the square-zero law, so compared with
ordinary signs the ratios integrate to a change of basis by signs on the slots. This follows
by integrating along paths from the all-false slot, unique up to reordering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open AlgebraicGeometry

set_option autoImplicit false

namespace PathDiagram

abbrev Slot (d : ℕ) := Fin (d+1) → Bool

variable {d : ℕ}

def degree (v : Slot d) : ℤ := 1 - ∑ k, if v k then 1 else 0

def Adj (v w : Slot d) : Prop :=
  (∀ k, v k ≤ w k) ∧ degree v = degree w + 1

open Classical in
def entry (D : Diagram) (i j : D.I) : ℤ :=
  ∑ e, if D.dst i e = j then D.c i e else 0

/-- Coordinate locus for a slot, with fixed first and last coordinates. -/
def Face {T : Type} (z a : T) (v : Slot d) : Set (Fin (d+2) → T) :=
  {t | t 0 = z ∧ t (Fin.last _) = a ∧ ∀ k, v k = false → t k.castSucc = t k.succ}

structure Witness (d : ℕ) (D : Diagram) where
  X : Space ℚ
  curve : ∃ m : X.Model, IsAffineHom m.obj.hom ∧
    SmoothOfRelativeDimension 1 m.obj.hom ∧ GeometricallyConnected m.obj.hom
  a : (Space.point ℚ).Hom X
  z : (Space.point ℚ).Hom X
  apart : a ≠ z

  slot : D.I ≃ Slot d
  grade (i) : D.deg i = degree (slot i)
  incidence (i j) : Adj (slot i) (slot j) → entry D i j = 1 ∨ entry D i j = -1
  vanishing (i j) : ¬ Adj (slot i) (slot j) → entry D i j = 0
  square (i k) : ∑ j, entry D i j * entry D j k = 0

  coord (i : D.I) : Fin (d+2) → (D.X i).Hom X
  tuples (i : D.I) {S : Type} [CommRing S] (f : ℚ →+* S) :
    Set.BijOn (fun x k => (coord i k).app f x)
      Set.univ (Face (z.app f ()) (a.app f ()) (slot i))
  compat (i : D.I) (e : D.E i) (k : Fin (d+2)) :
    (coord _ k).comp (D.arrow i e) = coord i k

end PathDiagram

/-- Path Čech diagram of depth d for distinct rational points of a smooth geometrically
connected affine curve over ℚ; the full product is in degree -d. -/
def PathDiagram (d : ℕ) (D : Diagram) : Prop :=
  Nonempty (PathDiagram.Witness d D)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
