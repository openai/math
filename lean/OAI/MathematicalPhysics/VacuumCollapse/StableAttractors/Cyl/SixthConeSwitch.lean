module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow

/-!
# Following a null ray from inside through the switch (V B)

Here and in cone code, the variable `u` usually denotes the initial (vertex)
time, and `t` the endpoint time; in overlap each of the two time coordinates
is **future increasing**. The whole interior history through its exit and
the whole exterior history from its birth are used; this includes an overlap
segment, avoiding an arbitrary switch cut. Momentum and direction use the
spatial covector conventions of `Ray`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set

/-- Phase of the null ray transformed from side `s` to the other chart.
Use at overlap points. -/
def crossPhase (g : Pair) (s : Side) (t : ℝ) (z : Phase 3) : Phase 3 :=
  let x := event t z
  let y := cross s x
  let q := cov (g s x) 0 z.2
  (X.tail y, X.tail ((jac (cross s.other) y).tp.mv q))

/-- Time when an inner segment hits an overlap radius. -/
def rimTime (g : Pair) (R u : ℝ) (z : Phase 3) : ℝ :=
  sInf {t | u ≤ t ∧ Segment (g .inner) u t z (tube 1) ∧
    len (flow (g .inner) 0 u t z).1 = R}

abbrev endTime (g : Pair) (u : ℝ) (z : Phase 3) := rimTime g 1 u z

/-- Starts before the overlap, runs to the end of the inner chart. -/
structure Exits (g : Pair) (u : ℝ) (z : Phase 3) : Prop where
  start : len z.1 < 0.5
  lt : u < endTime g u z
  seg : Segment (g .inner) u (endTime g u z) z (tube 1)
  rim : len (flow (g .inner) 0 u (endTime g u z) z).1 = 1

/-- First exterior time. -/
def birth (g : Pair) (u : ℝ) (z : Phase 3) : ℝ :=
  0.5 - rimTime g 0.5 u z

/-- Phase at first exterior time. -/
def newborn (g : Pair) (u : ℝ) (z : Phase 3) : Phase 3 :=
  let t := rimTime g 0.5 u z
  crossPhase g .inner t (flow (g .inner) 0 u t z)

/-- Endpoint phase at time `t` in side `s` (for a ray exiting from `u,z`). -/
def through (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Phase 3 :=
  match s with
  | .inner => flow (g .inner) 0 u t z
  | .outer => flow (g .outer) 0 (birth g u z) t (newborn g u z)

/-- Endpoint direction (unit-normalized momentum). -/
def dthrough (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Phase 3 :=
  dir (through g s u t z)

/-- Domain condition for `through`, assuming `Exits g u z`. -/
def Window (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Prop :=
  match s with
  | .inner => t ≤ endTime g u z
  | .outer => birth g u z ≤ t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
