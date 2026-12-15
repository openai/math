module

public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.Degree.Power

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel

open Cone ProbeCalculus Profile

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Inner laboratory series. -/
abbrev series : Series (U B) := ⟨fun _ => L.lab⟩

/-- Leg of weighted power queries, for a state in arena coordinates. -/
@[expose] def powerLeg (S : Shape) {X : Type} [Finite X] (u : B)
    (x : S.D → X → B) : Leg L.lab X :=
  letI := Fintype.ofFinite S.D
  ∑ d, Leg.power L.lab (fun z => u ^ S.w d * x d z)

/-- Chosen power leg for the query device. -/
@[expose] def queryLeg (S : Shape) (s : ℝ) (i : ι B) :
    Leg L.lab (S.X (L.R i)) :=
  L.powerLeg S (L.lab.scl s) (fun d x => L.lift i (S.coord x d))

/-- The device also includes the tap at floor `a`. -/
@[expose] def queryBody (S : Shape) (a c : Plane) (s : ℝ) (i : ι B) :
    Body L.lab (S.X (L.R i)) :=
  Body.tap L.lab a id + (L.queryLeg S s i).atSite c

/-- Query from `a` to `c`. Use with `0 ≤ s`. -/
def query (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    Probe L.series I (fun i => S.X (L.R i)) :=
  Probe.ofBody L.series I (L.queryBody S a c s)

theorem query_def (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    L.query I S a c s = Probe.ofBody L.series I (L.queryBody S a c s) := by rw [query]

/-- Scalar query. -/
abbrev ask (I : Sector) (a c : Plane) (s : ℝ) : Probe L.series I L.R :=
  L.query I .id a c s

/-- Scalar capacity along a vertical line (for positive score). -/
@[expose] def pot (I : Sector) (h s : ℝ) : ℝ :=
  Asymptotic.st ((L.ask I 0 (up h) s).cap 0)

end OAI.NumberTheory.Beal.LocalModel
