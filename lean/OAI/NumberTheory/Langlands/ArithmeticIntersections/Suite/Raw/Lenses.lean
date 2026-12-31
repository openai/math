module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Panorama
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Delivery

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw

open Arith Mixed Reel
set_option autoImplicit false

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {x y : Raw B T}

theorem View.physical (h : View x y) : y.physical = x.physical := by
  induction h with
  | here => rfl
  | zoom _ _ _ _ ih => exact ih

theorem View.archive (h : View x y) : y.archive = x.archive := by
  induction h with
  | here => rfl
  | zoom _ _ _ _ ih => exact ih

/-- For `BladePrinciple`. -/
theorem Panorama.blade (p : x.Panorama) (h : View x y) :
    Marking.Joint (y.flow.marking T ⊔ x.physical.marking) :=
  p.joint.mono (sup_le (y.flow_le.trans h.inside)
    (x.physical_le.trans (View.inside .here)))

/-- For `BoundaryPrinciple`. -/
theorem Panorama.boundary (p : x.Panorama) (h : View x y) :
    Marking.Joint (y.flow.marking T ⊔ x.archive.marking) :=
  p.joint.mono (sup_le (y.flow_le.trans h.inside)
    (x.archive_le.trans (View.inside .here)))

theorem Panorama.delivered [SlopeTensor B.R]
    (px : x.Panorama) (h : Delivery) (p : Nat.Primes) :
    Delivered x.wide p x.archive :=
  (h.2.2.2.2.2 B p _ (px.joint p) (px.sound p)).2 _ (px.valid .here).archive
    ((x.archive_le.trans (View.inside .here)) p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
