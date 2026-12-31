module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot

/-!
# Prices on the links into zoom diamonds

A field on the whole cylinder, carried by a job, acts at each zoom
pocket. We record local smoothness and costs for both amplitude
and acceleration lifts, in particular the interior game forcing.
This small contract is also used independently of solving for exterior
corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Optic Games

class LinkAPI : Prop where
  liftU {w : Theater} {r : Ask} {d : Hy (Bool → ℝ)} {g : Hy (Duo Fabric)}
      (hr : Proper w r d) (hg : Wide w r g)
      (i : Hy UnitID) (hi : Ev (w.site.home i)) (b : Bool) :
    TameOn w.scale.sub ((w.venue.harbor i).q.c.diamond (15 * Way.L))
      (w.site.way.liftU i (g b))
  liftR {w : Theater} {r : Ask} {d : Hy (Bool → ℝ)} {g : Hy (Duo Fabric)}
      (hr : Proper w r d) (hg : Wide w r g)
      (i : Hy UnitID) (hi : Ev (w.site.home i)) (b : Bool) :
    TameOn w.scale.sub ((w.venue.harbor i).q.c.diamond (15 * Way.L))
      (w.site.way.liftR i (g b))

variable {w : Theater} {r : Ask} {d : Hy (Bool → ℝ)}

theorem live_home {q : HSlot UnitID} (hq : (venue w r).Live q) :
    Ev (w.site.home q.idx) :=
  (show Ev (r.cue.uses w.site q.idx) from hq).mono fun h => h.home

theorem force_tame [LinkAPI] (hr : Proper w r d)
    (q : HSlot UnitID) (hq : (venue w r).Live q) :
    TameOn w.scale.sub ((w.venue.harbor q.idx).q.c.diamond (15 * Way.L))
      (force w r q.val) := by
  cases r with
  | run => exact fun _ _ => JAt.zero
  | reply j => exact LinkAPI.liftR hr (hr.valid j rfl).wide q.idx (live_home hq) q.bit

theorem force_special {j : Job} (h : j.Special) :
    Ev (force w (.reply j) = 0) := by
  filter_upwards [h.2] with _ hh
  funext q z
  simp [force, hh.1, Way.liftR, Way.liftU]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray
