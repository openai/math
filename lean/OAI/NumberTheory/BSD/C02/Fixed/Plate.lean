module

public import OAI.NumberTheory.BSD.C02.Fixed.Store
public import OAI.NumberTheory.BSD.C02.Contact.Volume

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.T

/-- Transverse axis of the wider space of sites. Will embed the pricing
plane (`Arena2`) into `Site`, mapping `vert h` to `cloud 1 (wvert h)`.
The contact construction uses a price on this wider space. -/
def wvert (h : ℝ) : Transcendence.Tensor.Plane :=
  EuclideanSpace.single 0 h

@[simp] theorem norm_wvert (h : ℝ) : ‖wvert h‖ = |h| := by simp [wvert]

variable {D : Catalog Arena2}

abbrev Rack.Same (R : Rack D) (h : ℝ) := ∀ i, D.site (R.kind i) = vert h

theorem Rack.Same.mul {R T : Rack D} {h : ℝ}
    (r : R.Same h) (t : T.Same h) : (R*T).Same h := by
  rintro (i|i)
  · exact r i
  · exact t i

namespace Store

variable {s : Sep.Schedule} (z : Store s)

theorem same_single (e : s.Leg) : (z.single e).Same (z.height e) := fun _ => rfl

/-- On passing to the common arithmetic samples, length plus additive
layout offset dominates ordinary volume. Equality on just *one* comparison
tensor per kind (chosen, as part of the store, before the samples/prices). -/
structure Plate
    (p : Price Site (.cold ℚ)) (off : Rack z.cat → ℝ)
    (v : ∀ R : Rack z.cat, ∀ {A : Slot}, CT A R.slot → ℝ) : Prop where
  add (R T) : off (R*T) = off R + off T
  dom (R) (h : ℝ) (hs : R.Same h) {A : Slot} (x : CT A R.slot) :
    x.volume (wvert h) p ≤ v R x + off R
  touch (e : s.Leg) :
    v (z.single e) (z.P e) + off (z.single e) ≤ (z.P e).volume (wvert (z.height e)) p

end Store
end OAI.NumberTheory.BSD.C02
