module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair

/-!
# Trench: slow series invariant at the wedge tip

[V] K4, K2 near the source.
For the logbook (regular w.r.t. the diamond foci, possibly singular
at the source), maintain:

* wedge-smoothness estimates on the metric, and slot and profile bounds;
* velocity equation and high-order cusp remainder, as Taylor relations.
  For this purpose both cusp and velocity field are computed from plot
  jets of a *source-regular* background read from below the strip.

These are per-tick conditions, also used for a provisional field.
No auxiliary witnesses (e.g., choice of regular part) needed in
the series data. To analyze the cusp we'll also enforce alignment
nonlinearly on plots themselves via velocity retraction (ESlow),
preserving the Taylor coefficients through the solved ticks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil Aug Tail Set
open Source (Config Slots Profile)

variable {c : Config}

/-- Product view of a logbook entry. -/
abbrev Chord (c : Config) := TenF × (ℝ → Slots c) × Profile

namespace Chord

variable (x : Chord c)

abbrev metric := x.1
abbrev slots := x.2.1
abbrev profile := x.2.2

structure Periodic (x : Chord c) (j : Job c) : Prop where
  metric : Cyl.Periodic x.metric j.root.L
  slots : Function.Periodic x.slots j.root.L

structure Late (x : Chord c) : Prop where
  metric (y : Pt) (hy : y 0 ≤ 0) : x.metric y = 0
  slots (t : ℝ) (ht : t ≤ 0) : x.slots t = 0
  profile : x.profile = 0

/-- Play with given aligned tensor metric pushed to the lab. -/
def play (j : Job c) : Play c :=
  let ψ := Source.unchart (fun t => (x.slots t).pose)
  { j.base with
    path := (pullTen ψ x.metric, x.slots)
    feed := (j.root.v, x.profile, 0) }

/-- Alignment/voice error. Read on a regular metric. -/
def error (j : Job c) (t : ℝ) : Slots c :=
  deriv x.slots t - (x.play j).velocity t

/-- Pulled cusp. Read on a regular metric. -/
def cusp (j : Job c) : TenF := fun y =>
  let p := x.play j
  pack (Mat.pull (unpack (p.cusp y)) (jac p.phi y))

/-- Replace the metric by its canonical regular part (from the core,
hence not seeing the tail near the source). -/
def under (j : Job c) : Chord c := (regPart j.D x.metric, x.2)

/-- Linear bounds on a logbook entry. -/
structure Tame (j : Job c) (G : Gauge) (I : Set ℝ) (x : ℋ (Chord c)) : Prop where
  support : Ev (tsupport x.profile ⊆ j.box)
  profile : ∀ y : ℋ (X 3), G.Sym ⊤ x.profile y 1 1
  slots : ∀ t : ℋ ℝ, Ev (t ∈ I) → G.Sym ⊤ x.slots t 1 1
  metric : WSmooth G j.D I 1 (Source.m j.root.v) x.metric

end Chord

/-- Base play data, in pulled-back representation. -/
def Job.chord (j : Job c) : Chord c :=
  (j.base.pull, j.base.slots, j.base.profile)

namespace Logbook

variable (b : Logbook c) (j : Job c) (z : Tick)

def chord (z : Tick) : Chord c := (b.metric z, b.slots z, b.profile z)

/-- Regular plot through a tick. Its truncation varies with the tick,
so we don't require a global bound on tick support. -/
def under (p : ℝ × ℝ) : Chord c :=
  ∑ t ∈ Finset.Iic z, t.mono p • (b.chord t).under j

/-- Taylor coefficient of the slot ODE residual. -/
def error (t : ℝ) : Slots c := plotCoeff z fun p => (b.under j z p).error j t

/-- Taylor coefficient of the pulled cusp. -/
def cusp : TenF := fun y => plotCoeff z fun p => (b.under j z p).cusp j y

end Logbook

/-- Near-ray invariant at a tick. Apply through a lower set of ticks,
with zero-degree chord given by `j.chord`. -/
structure Trench (j : Job c) (G : Gauge) (I : Set ℝ) (b : ℋ (Logbook c)) (z : Tick) : Prop where
  tame : Chord.Tame j G I (b.chord z)
  error : Ev (EqOn (b.error j z) 0 I)
  tail : WSmooth G j.D I 1 (Tail.order c) (b.metric z - b.cusp j z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
