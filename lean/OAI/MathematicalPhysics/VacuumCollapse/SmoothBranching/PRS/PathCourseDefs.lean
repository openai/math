module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSchedule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathCourseRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs

/-!
# Course geometry

Geometry used to plan laser paths (PRS IV). A course has a gentle arena in
each chamber. We ask cone tests on the central axes, extended to tests along
the away branch (nonfocusing, including at the tail label). For the final layout we
also ask north-south behavior in each chamber, in order to preclude contacts
of unbounded age via pole avoidance. We call it a bare course if we omit this.

We use shrinking time here. North-south is specified toward the past. The parameter
`n` caps the gentle rate by 1/(n+1); this is so we get very long windows when
we form packets. `p` is the number of ticks in the period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Geometry Stab.Port Cyl
open scoped Topology Matrix

namespace Flight

def cap (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

variable (g : Fabric) (b : Bool)

/-- The unique arena sheet, when there is one. -/
def sheet : Sheet :=
  Classical.epsilon fun h => ∃ P ξ, h.Arena (shrink b g) P radius ξ

structure Poles (p : ℕ) (q r : ℝ → V 3) : Prop where
  ns : (sheet g b).NS (shrink b g) (-1) q r
  q_period : Function.Periodic q (Cyl.shift p)
  r_period : Function.Periodic r (Cyl.shift p)

def src : ℝ → V 3 :=
  Classical.epsilon fun q => ∃ p : ℕ, 0 < p ∧ ∃ r, Poles g b p q r
def sink : ℝ → V 3 :=
  Classical.epsilon fun r => ∃ p : ℕ, 0 < p ∧ ∃ q, Poles g b p q r

/-- Read the past label of the away branch in a fixed time slice. -/
def awayLabel (u : Sky) (t : ℝ) : V 3 :=
  (sheet g (!b)).labelAt (shrink (!b) g) (seat g b u).t (seat g b u).phase t

def awayLens (z : V 4) (v : V 3) (t : ℝ) : Prop :=
  ∀ w : V 3, v ⬝ᵥ w = 0 →
    fderiv ℝ (fun p => sp (away g b (z,p) t).1) v w = 0 → w = 0

def awayRank (z : V 4) (v : V 3) : Prop :=
  ∀ w : V 3, v ⬝ᵥ w = 0 →
    fderiv ℝ (fun p => awayLabel g b (z,p) (z 0)) v w = 0 → w = 0

/-- Vertical line with home and away nonfocusing tests. -/
structure Track (x : V 3) : Prop where
  rail : (sheet g b).Rail (shrink b g) radius x
  lens : ∀ s v, rad v = 1 → ∀ t ≤ (seat g b (tx s x, v)).t, awayLens g b (tx s x) v t
  rank : ∀ s v, rad v = 1 → awayRank g b (tx s x) v

end Flight
open Flight

namespace Course

/-- Pair of arenas, with no central cone tests yet. -/
structure Basic (n p : ℕ) (g : Fabric) : Prop where
  pos : 0 < p
  echo : Echo p g
  cd : IsCd 5 g
  base (b) : Cyl.Base (face b g)
  arena (b) : ∃ ξ < cap n, (sheet g b).Arena (shrink b g) (Cyl.shift p) radius ξ
  small (b s x) : (sheet g b).r s x < 0.11

structure Bare (n p : ℕ) (g : Fabric) : Prop extends Basic n p g where
  track (b) : Track g b 0

end Course

structure Course (n p : ℕ) (g : Fabric) : Prop extends Course.Bare n p g where
  poles (b) : Poles g b p (src g b) (sink g b)

/-- Raw metric path. Regularity and duration increase along the path. -/
structure Road where
  schedule : Schedule
  raw : ℕ → unitInterval → Fabric

namespace Road

abbrev pitch (a : Road) := a.schedule.ticks

structure Good (k : ℕ) (a : Road) : Prop where
  join (n) : a.raw n 1 = a.raw (n+1) 0
  mem (n t) : (cdGauge (k+n)).mem (a.raw n t)
  cont (n t) : (cdGauge (k+n)).Tendsto (a.raw n) (𝓝 t) (a.raw n t)
  course (n t) : Course (k+n) (a.pitch n) (a.raw n t)

def reschedule (a : Road) (S : Schedule) : Road :=
  ⟨S, a.raw⟩

@[simp] theorem reschedule_raw (a : Road) (S : Schedule) : (a.reschedule S).raw = a.raw := rfl
@[simp] theorem reschedule_schedule (a : Road) (S : Schedule) :
    (a.reschedule S).schedule = S := rfl

end Road

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
