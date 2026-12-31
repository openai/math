module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console

/-!
# Transport strictly the console
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Arith

/-- Crosswind identification on gates. -/
def cross {U V : UFrame ℕ} (h : U = V) {X Y : Stock U} (j : GA X Y) : @GA (Stock V) X Y := by
  cases h; exact j

/-- Move the register assignment strictly along a change
of ultrafilter by equality. Object and tensor isos unchanged. -/
@[instance_reducible] def overhead {R : Arith} {U V : UFrame ℕ}
    (r : Regs (Stock U) R) (h : U = V) :
    Regs (Stock V) R where
  obj := r.obj
  map j := r.map (cross h.symm j)
  mul := r.mul
  unit := r.unit
  neutral := r.neutral
  dim := r.dim
  map_id := by cases h; exact r.map_id
  map_seq := by cases h; exact r.map_seq
  mul_nat := by cases h; exact r.mul_nat
  assoc := by cases h; exact r.assoc
  braid := by cases h; exact r.braid
  lunit := by cases h; exact r.lunit
  runit := by cases h; exact r.runit

@[instance_reducible] def Console.overhead {U V : UFrame ℕ} {B : Base} [HaveSys]
    (c : Console U B) (h : U = V) : Console V B where
  rig := Meters.overhead c.rig h
  f := c.f
  shows := c.shows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
