module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue

/-!
# Horizon and station

How to read the Horizon predicate of travel in terms of
the nearby station's red sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Stab

/-- Lift to sheet (at same time and angle). -/
def pose (s : Cal.Site) (b : Beam) : Beam :=
  let x := angle (sp b.x)
  let h := s.shell.sheet
  ⟨h.pt b.time x, h.cov s.i b.time x⟩

variable [Cal.Device] [Annual] [Bench] [Venue] [Stock]

/-- Lift using the ticket of this cycle. -/
def posed [UIdx] (b : Beam) : Beam :=
  pose (Venue.site (ticket (cal.label (cal.cycle b.time)))) b

class PoseAPI [Drum] [Badges] : Prop where
  criterion [Scale] {b : Hy Beam} :
    Alive b.time → (Horizon b ↔ Ev (b.k ≠ 0) ∧ b.gap (posed b) ≺[Budget.level YY] 1)
  proximity [Scale] {b : Hy Beam} :
    Alive b.time → Seen b → b.gap (posed b) ≲[sub] hh ^ (0.15 : ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
