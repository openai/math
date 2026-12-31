module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTailor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI

/-!
# Relay versus short pencils

How the relay geometry can work in the presence of short
chords of the annulus construction.

This contract concerns one cell of the relay. Pass the
`Cuff` test (a velocity criterion to interact with those
chords **in either order**) using in particular a
criterion on axial angles near the level (`Take.Clad`).
See `Coat.Theory` for more on the argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

public section

open ZoomCalc Stage Silo Spark D.Geo.Pair

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Press]
variable [Aperture] [Vista] [Bell] [Rider]

class CoatCheck : Prop where
  cuff [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {o : Order}
      {d : Bool} {a : Take} {P} :
    p.OK → o.OK p → a.At (o.e.day d) o.toll → a.Solo o.toll →
    (a.costume o.toll).Dressed a.band →
    let c := (a.costume o.toll).sky
    (a.Dummy ∨
      ((∀ v, a.Clad o.toll v) ∧ o.toll.cap ≠ 0 ∧
       Covers P c.gear.b (fun v x => Jacket o.toll.wide (c.pull v) x))) →
    Cuff P o.toll.wide o.toll.η c.gear p.hall.ann.gCart (Prod.snd ⁻¹' o.zone) c.stave c.mast

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
