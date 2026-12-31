module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Support of chart maps and radius of the pose center

At any valid time the maps preserve tubes of radius 0.33 and up.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section

open Cyl

variable {c : Config} {p : ℝ → Pose c} {x : X 4} {R : ℝ}

theorem chart_support (hv : (p (x 0)).Valid) (h : 0.04 ≤ ‖X.tail x - focus‖) :
    chart p x = x := /-impl-/ by
  rw [chart, hv.fwd_support _ h, X.cons_tail]

theorem unchart_support (hv : (p (x 0)).Valid) (h : 0.04 ≤ ‖X.tail x - focus‖) :
    unchart p x = x := /-impl-/ by
  rw [unchart, hv.back_support _ h, X.cons_tail]

theorem chart_mem_tube (hv : (p (x 0)).Valid) (h : 0.33 ≤ R) :
    chart p x ∈ tube R ↔ x ∈ tube R := /-impl-/ by
  change rad (chart p x) ≤ R ↔ rad x ≤ R
  constructor
  · contrapose!
    intro i
    rwa [chart_support hv (focus_far (h.trans i.le)).le]
  · contrapose!
    intro i
    rwa [← unchart_chart hv, unchart_support (by simpa) (focus_far (h.trans i.le)).le]

theorem Pose.Valid.rad_event_lt {z : Pose c} (hv : z.Valid) (t : ℝ) :
    rad (z.event t) < 0.27 := /-impl-/ by
  rw [rad, Pose.event, X.tail_cons]
  linarith [(abs_le.mp (len_sub_focus z.center)).2, hv.center_near]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
