module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar

/-!
# Local repeats in the glider connector pencils

The axial shift law for the A layer even holds in regions of
*local* symmetry. Here is a consequence in stationary water:
local shot matching. In particular the angular profiles and
warp signatures can be observed regardless of spectator
or gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL Stage Silo Rotate

/-- Shift of labels for matching after axial rotation and time
translation. Sign ensures we actually apply the indicated
isometry even on the reversed wing. -/
def offset [Zoom] (t z : K) (e : Bool) : Launch K :=
  (Wing.sign e : K) • ![z,t,0]

def offsetAt [Zoom] (t z : K) (e : Bool) (c : Coord K) : Coord K :=
  (c.1 + offset t z e, c.2)

variable [Request] [Design] [Forecast] [Block] [PiecerAll]

def PlaysBack [Zoom] (a : Take) : Prop :=
  ∀ e v w t z c, (a.half e v).Visible c →
    Still a.b.hall (a.b.nom v) c.1 → Still a.b.hall (a.b.nom w) c.1 →
    Lens.Shot.Local (Iso.az t z).m (Iso.az t z).a
      (a.half e v).shot (a.half e w).shot c (offsetAt t z e c)

/-- Local repeat contract. -/
class Encore [Aperture] [Vista] [Bell] [Rider] : Prop where
  play [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.role = .fly → PlaysBack a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
