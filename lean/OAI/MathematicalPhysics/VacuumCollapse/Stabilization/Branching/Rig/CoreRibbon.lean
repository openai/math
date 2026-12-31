module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.RigMCoreLeg
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Secondary ray properties used for interacting cones

Common cone encounters are used to compare labels, in addition to the local
chart estimates on one cone. We do not need global label coordinates on
everywhere-overlapping regions (cf. Xj2). Instead:

* We know which rays give the optical chart points (`OnCone`). These rays
  have the flow estimates `Arc`.
* For emitters close together, a common encounter on the same half
  precludes chronology between emission events. This gives a sign for
  relative labels; there is also a sign with opposite halves.

This works across strong/weak placements; for the latter all ray comparisons
here are on the comparison background.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench SmoothBranching.Rig.Pulse Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace ConePatch

/-- Emission event. -/
def emit (c : ConePatch) (h : Half) (z : V 4) : V 4 := c.birth (s h z)

/-- Spatial momentum at emission. -/
def shoot (c : ConePatch) (h : Half) (z : V 4) : V 3 :=
  c.aim (s h z) (bearing h z)

end ConePatch

namespace Bench

/-- Cone point in chart and physical coordinates. -/
def sees [Zoom] [Depth] [Bench] : Hy (Kit → Lift → Half → V 4 → V 4 → Prop) :=
  fun d i h z y => d.has i ∧ z ∈ Ω d i ∧ OnCone h r z ∧ (chart d i).ψ z = y

end Bench

variable [Zoom] [Depth] [Bench]

namespace Ribbon

open Branching.Rig.Flight SmoothBranching.Rig.Flight

/-- Properties on one optical flight. `a` and `p` are the emission event
and initial momentum, `z` and `y` the chart and physical endpoints. -/
structure Ray (d : Hy Kit) (i : Hy Lift) (h : Hy Half) (z y a : Hy (V 4)) (p : Hy (V 3)) :
    Prop where
  unit : Ev (rad p * rad a = 1)
  arc : Arc (met d.f) a p (y 0)
  hit : Ev (pos (met d.f) a p (y 0) = y)
  roof : Ev (Segment roof (met d.f) h a p (y 0))
  gap : Ev (0 < h.sign * (y 0 - a 0))
  size : y 0 - a 0 ≐[mac] rad y * min 1 (ρ z)
  pull : Ev (∃ c : ℝ, 0 < c ∧
    (jacmat (chart d i).ψ z)ᵀ *ᵥ terminal (met d.f) a p (y 0) =
      c • tx 1 (-bearing h z))

/-- Emission line and flight information at a site. -/
structure Site (d : Hy Kit) (i : Hy Lift) : Prop where
  start : Ev ((chart d i).birth 0 = (d.vertex i).x)
  birth {t : Hy ℝ} (ht : Ev (|t| < δ)) :
    rad ((chart d i).birth t) ≐[mac] rad (d.vertex i).x ∧
    ‖(chart d i).birth t - (d.vertex i).x‖ ≲[mac] rad (d.vertex i).x * t ∧
    AllJetAt mac (rad (d.vertex i).x) (chart d i).birth t
  aim : Ev (∀ w, rad w = 1 → ∃ c : ℝ, 0 < c ∧
    (chart d i).aim 0 w = c • sp ((d.vertex i).k w))
  /-- If target time is local but displacement large compared with
  emission offset and pulse width, a point of the optical chart gives that time. -/
  localHit {t q : Hy ℝ} {h : Hy Half} {w : Hy (V 3)} :
    Ev (rad w = 1) → Ev (0 < h.sign * (q - (d.vertex i).x 0)) →
    q - (d.vertex i).x 0 ≺[mac] rad (d.vertex i).x →
    t * rad (d.vertex i).x ≺[mac] q - (d.vertex i).x 0 →
    r * rad (d.vertex i).x ≺[mac] q - (d.vertex i).x 0 →
    Ev (∃ z ∈ (tube d i 1).region, OnCone h r z ∧ s h z = t ∧
      bearing h z = w ∧ (chart d i).ψ z 0 = q)

end Ribbon

structure Ribbon (d : Hy Kit) : Prop where
  site {i : Hy Lift} : Ev (d.has i) → Ribbon.Site d i
  ray {i : Hy Lift} {h : Hy Half} {z y : Hy (V 4)} :
    Ev (sees d i h z y) →
    Ribbon.Ray d i h z y ((chart d i).emit h z) ((chart d i).shoot h z)
  /-- In the weak placement, a shared image implies the flight is among
  those tested in the cones condition. -/
  shared : weak = true → Ev (∀ i h z y, sees d i h z y →
    ∀ j, i ≠ j → d.has j → y ∈ (chart d j).ψ '' Ω d j →
      d.Launch budget d.beams i h ((chart d i).emit h z) ((chart d i).shoot h z))
  same : Ev (∀ i h z y, sees d i h z y →
    ∀ j u, sees d j h u y →
      Around δ ((chart d i).emit h z) ((chart d j).emit h u) →
      ¬(Lor.ofSlice (met d.f)).Chron X ((chart d i).emit h z) ((chart d j).emit h u))
  /-- As in Ml3.3, measure F labels both here and at N emission;
  F=i, N=j. -/
  order : Ev (∀ i h z y, sees d i h z y →
    ∀ j k u, sees d j k u y →
      Around δ ((chart d i).emit h z) ((chart d j).emit k u) →
      ∀ z', sees d i h z' ((chart d j).emit k u) →
        0 ≤ k.sign * (s h z - s h z'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
