module

public import Mathlib.Algebra.Algebra.TransferInstance

/-!
# Opaquely transporting rings

Unification failures (e.g. attempts to synthesize a commutative ring
instance via `Subring.toCommRing`) can be expensive when a ring is
constructed on top of complicated types such as a subring of an
endomorphism ring.

One mitigation is to make a fresh wrapper type (a structure), give an
equivalence, and then equip it with a `Ring` instance via
`OpaqueTransfer.ring`. After this, we have an equivalence of rings
whose underlying equivalence of types is definally the given one,
but the operations on the new type are not exposed.

Example: OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpaqueTransfer

variable {X Y : Type*}

@[instance_reducible] def ring (e : X ≃ Y) [Ring Y] : Ring X := e.ring

section Ring

variable [Ring Y]

theorem map_mul (e : X ≃ Y) (x x' : X) :
    letI := ring e
    e (x * x') = e x * e x' :=
  letI := ring e
  e.ringEquiv.map_mul ..

theorem map_add (e : X ≃ Y) (x x' : X) :
    letI := ring e
    e (x + x') = e x + e x' :=
  letI := ring e
  e.ringEquiv.map_add ..

@[expose] def ringEquiv (e : X ≃ Y) :
    letI := ring e
    X ≃+* Y :=
  letI := ring e
  { e with
    map_mul' := map_mul e
    map_add' := map_add e }

end Ring

section Algebra

variable (R : Type*) [CommSemiring R] [Ring Y] [Algebra R Y]

@[instance_reducible] def algebra (e : X ≃ Y) :
    letI := ring e
    Algebra R X := e.algebra R

theorem commutes (e : X ≃ Y) (r : R) :
    letI := ring e
    letI := algebra R e
    e (algebraMap R X r) = algebraMap R Y r :=
  letI := ring e
  letI := algebra R e
  (e.algEquiv R).commutes r

@[expose] def algEquiv (e : X ≃ Y) :
    letI := ring e
    letI := algebra R e
    X ≃ₐ[R] Y :=
  letI := ring e
  letI := algebra R e
  { ringEquiv e with
    commutes' := commutes R e }

end Algebra
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpaqueTransfer
