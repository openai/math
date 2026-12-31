module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Gaining physical rank from station controls

For the second stabilization we will need physical regularity and tangent
ranks after a first stabilization. These are consequences of the station
invariant; here we ask only for physical tangent control of the extra
meters, as needed in passing from one orientation to the other.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab

open Cal SmoothBranching.Cyl

class SightAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  gain {e : Env} {laser : Bool} {s : Console e.θ} :
    Latch e laser s → Dwells e.farm (cap laser) s.site.shell
  tangent {e : Env} {laser : Bool} {s : Console e.θ} :
    Latch e laser s → ∀ b : ℕ → ℝ, ∃ h dk,
      Render.CapTangent 2 s.site.p (969 * e.θ.S / 1000) s.site.g h ∧
      Set.EqOn (s.cmd.device.dval s.site.e s.cmd.knobs (geP h) dk) b ↑s.cmd.device.rows
  cd {e : Env} {laser : Bool} {s : Show e.θ} :
    Decking e laser s → IsCd (98 * e.θ.S / 100 : ℕ) s.site.g

namespace Latch

export SightAPI (gain tangent)
end Latch

namespace Decking

export SightAPI (cd)
end Decking

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
