module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScalePlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-! Transport of an arithmetic base. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith
open scoped Ac

/-- Degree scaling (with places scaled in the weight-preserving way). -/
@[instance_reducible]
def scale (B : Base) (c : {x : ℝ // 0 < x}) : Base where
  R := B.R.scale c
  place F v := (B.place F v).scale c
  scalar := B.scalar

/-- Push designations along a map of arithmetics. -/
@[instance_reducible]
def push (B : Base) {S : Arith} (m : Map B.R S) : Base where
  R := S
  place F v := m.place (B.place F v)
  scalar x := m.tc.unit.hom ≫ₐ m.c.map (B.scalar x) ≫ₐ m.tc.unit.inv

/-- Map preserves designations. -/
structure Preserves (B B' : Base) (m : Map B.R B'.R) : Prop where
  place (F v) : m.place (B.place F v) = B'.place F v
  scalar (x) : m.tc.unit.hom ≫ₐ m.c.map (B.scalar x) ≫ₐ m.tc.unit.inv = B'.scalar x

theorem preserves_push (B : Base) {S : Arith} (m : Map B.R S) :
    B.Preserves (B.push m) m :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

variable {I : Type}

/-- Passage preserving designations. -/
structure Relay (U : UFrame I) (A : I → Base) (B : Base) where
  p : Passage U (fun i => (A i).R) B.R
  place (F v) : PlaceBridge p (fun i => (A i).place F v) (B.place F v)
  scalar (x) : p.unit.mor p.unit (fun i => (A i).scalar x) = B.scalar x

def Relay.prime {U : UFrame I} {A B} (r : Relay U A B) (q : Nat.Primes) :
    PlaceBridge r.p (fun i => (A i).prime q) (B.prime q) :=
  r.place ⊥ (.finite (botPrime q))

/-- Designation-preserving passage back to one base. -/
abbrev Home (B : Base) (U : UFrame I) :=
  Relay U (fun _ => B) B

end OAI.NumberTheory.Langlands.Base
