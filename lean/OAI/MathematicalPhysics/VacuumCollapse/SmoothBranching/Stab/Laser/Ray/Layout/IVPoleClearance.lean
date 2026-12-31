module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Clearance on passive paths (Hp1)

For each passive port of the layout we use its central ray as a
separate **passive** experiment, outside all active rays. Clearance
is recorded up through a finite positive duration, a little past
the horizon crossing. It reaches into the cusp: in the far past,
even points whose comoving coordinate is close to the limiting one
have clearance.

The duration uses both the planned wedge and the rim used for
extension: when that tightened mold fits the geometry, clearance
must also fit within its cap.

This allows passive send/read experiments with probes supported on
the outgoing crossing arc and readings on the entire incoming ray.
Everything here refers to *base* geometry. Stability for the actual
sky readings is established later.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray.Layout

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Stabilization.Branching.Stab.Port.Control Ultra Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Base] [Layout] [Plan] [Fill.Rim]
variable (e : Cal.Env)

def spot (i : Pole.Passive e.n) : Sky :=
  (extra e i).spot (Base.show0 e).site.i 0

set_option quotPrecheck false in
local notation "s" => Base.show0 e

/-- Clear, smooth and inside even the inner wedge. -/
structure OpenSeat (x : V 4) : Prop where
  zone : x ∈ (Plan.mold e).D (s).view (-2) (-2)
  inner : (Fill.rim e).Built (s).ref → x ∈ (Fill.rim e).D (s).view (-2) (-2)
  lanes : x ∉ closure (fleet e).lanes
  collision : x ∉ closure (fleet e).collision
  red : x ∉ source (s).site.shell
  radius : rad (sp x) < 0.11
  good : Reduced.Good ((s).u.uncurry x)
  decode : (s).site.i x = Reduced.decode ((s).u.uncurry x)
  smooth : ContDiffAt ℝ ∞ (s).u.uncurry x
  metric : ContDiffAt ℝ ∞ (s).site.i x

def seatLabel (i : Pole.Passive e.n) : Bichar.Phase :=
  Frame.label (s).site.i (s).rates (s).ref.s (spot e i).t (spot e i).phase

/-- Clearance at one passive node. -/
structure Clearance (i : Pole.Passive e.n) (T : ℝ) : Prop where
  node : (extra e i).Good (s).site.i
  pos : 0 < T
  ne : (spot e i).2 ≠ 0
  gap : (s).site.shell.sheet.gap (spot e i).1 < 0
  exit : 0 < (s).site.shell.sheet.gap ((spot e i).atTime (s).site.i ((spot e i).t + T)).1
  lives (t : ℝ) (ht : t ≤ (spot e i).t + T) : Lives (s).site.i (spot e i).t (spot e i).phase t
  seat (t : ℝ) (ht : t ≤ (spot e i).t + T) :
    ∀ᶠ x in 𝓝 ((spot e i).atTime (s).site.i t).1, OpenSeat e x
  no_hit : ∀ᶠ z : Sky in 𝓝 (spot e i), ∀ t ≤ z.t,
    (z.atTime (s).site.i t).1 ∉ closure (fleet e).collision
  label : Frame.Label (s).site.i (s).rates (s).ref.s (spot e i).t (spot e i).phase (seatLabel e i)
  angle : sp (seatLabel e i).1 ≠ 0
  deep (t : Hy ℝ) (l : Hy Bichar.Phase)
    (ht : Near Filter.atBot t) (hl : Near (𝓝 (seatLabel e i)) l) :
    Ev (OpenSeat e (tx t (Frame.ofComoving (s).rates (s).ref.s t l).1))

/-- Duration of the chosen trip. -/
def duration (i : Pole.Passive e.n) : ℝ :=
  Classical.epsilon (Clearance e i)

class ClearanceAPI [Requested] : Prop where
  clearance {e : Cal.Env} (he : Requested.valid e) (i : Pole.Passive e.n) :
    Clearance e i (duration e i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout
