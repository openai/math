module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Quay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crossing

/-!
# The C disk part of an exterior year

Cells of the disk (the C-pencils of ADS `tprivate`) in the compact
wave portfolio. Each member supplies an inner or outer straight-ish
chart, here as a single pen using one wing. Especially in the private
core an inner chart must remain clear to unusually high accuracy:
the disk is macroscopic compared with the core ring.

This file specifies what this sector supplies towards the yearly
geometry checks, both at the current and look-ahead year, and even
crossing the years (when both appear for some period in the same
wave solver). Besides the disk pens, the geometry has pens dedicated
to short chords near the glancing annulus; thus we include the
conditions for merging the two portfolios.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Silo.Passport Rotate DSL

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [Glide.Early] [AlmanacTables] [Script] [Engine]

section Region
variable [D.Geo.Widget] [Relay.Press] [Relay.Head] [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- A quiet zone condition, at all observers. On this zone the disk
pens can be compared to short chords (staves or guests), in either
order. -/
def Quiet (b : Brochure) (Z : Set K4) : Prop :=
  ∀ v x, x ∈ Z → High 0 (base b.nom v x - b.hall.ann.gCart x)

structure Guide (b : Brochure) (t : Toll) : Prop where
  outer {Z} : Quiet b Z → ∀ q short,
    Outer (broad t) t (file b q short) (all b q) b.hall.ann Z 0
  allow {Z} : Quiet b Z → ∀ q short,
    Allow (broad t) t (file b q short) (all b q) b.hall.ann Z 0
  rank {q a} : a ∈ Passport.outer (all b q) → a.rank.val = 3
  tiled {q a} : a ∈ Passport.outer (all b q) → ∀ v, (b.stave q a v).tiled = false
  coast {q a} : a ∈ Passport.outer (all b q) →
    ∀ v e, Coast b.hall b.slip ((b.stave q a v).wing e)
  sky {q a} : a ∈ Passport.outer (all b q) →
    ∀ v e, Coast b.hall b.slip ((stave (b.stave q a) v).wing e)
  facing {q a v v' u z} : a ∈ Passport.outer (all b q) →
    IntK (u / (2*K.pi)) → IntK (b.hall.mz * z / (2*K.pi)) →
    NomMatch (Iso.az u z) Set.univ (b.nom v) (b.nom v') →
    Facing (b.slip.year.pen a 20000) (b.slip.leaflet.ratio a)
      Set.univ (Iso.az u z) false true
      (b.stave q a v) (b.stave q a v') (b.band q a v) (b.band q a v')
  render {q a v} {r : Hy (Relay.Ledger ℝ)} : a ∈ Passport.outer (all b q) →
    Models (b.nom v) r.nom →
    (b.stave q a v).Renders (staveRaw b.print r q a) ∧
    Models (b.band q a v) (bandRaw b.print r q a)
  after {b' : Brochure} : Quay b' t → b.toTicket = nowTicket → b'.toTicket = nextTicket →
    (∀ v x, High 0 (b.nom v x - b'.nom v x)) → ∀ q short q' short',
    (file b q short).After (broad t) t (Passport.outer (all b q))
      (file b' q' short') (Passport.outer (all b' q'))

end Region

class Atlas : Prop where
  rank {a} : a ∈ Engine.cells → a.rank = 3
  guide [D.Geo.Widget] [Relay.Press] [Relay.Head] [Zoom] [Desk] [Desk.Compact] [Scenario]
    {b t} : Quay b t → Guide b t
  radius [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane ≠ .main → ∀ {x},
    -0.01 * Scenario.hall.ann.quiet ≤ Scenario.hall.level x → Hall.radius x ≤ 4

theorem Quay.guide [Atlas] [D.Geo.Widget] [Relay.Press] [Relay.Head]
    [Zoom] [Desk] [Desk.Compact] [Scenario] {b t} (h : Quay b t) : Guide b t :=
  Atlas.guide h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
