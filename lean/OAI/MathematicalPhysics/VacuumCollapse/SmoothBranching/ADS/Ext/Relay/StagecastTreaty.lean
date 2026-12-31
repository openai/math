module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastAwake

/-!
# License for the relay

Main API delivering the geometry in any year (`Stagecast.Event`).
Allows extra weather probes as in `Stagecast.Awake`.

This licenses the pens themselves; it is complemented with
separate checks for their coverage, footprint and contour
roles (room-making, tracer geometry, and so on). See
`R.Silo.Binder.Passport.Crossing` for the goals `Outer`
and `Allow` and how they fit into joint licensing.
Also `Stagecast.Climate` for treating yet more sharp probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [Rider] [Press] [Head]

/-- On admissible orders we get all the packet checks.
Independently we have cell availability, real rendering,
and compatibility with the lighter crop (facing agreement
on a region including a large-depth zone). -/
class Treaty : Prop where
  give [AlmanacTables] [Zoom] [Desk] [Calendar] [D.Geo.Widget] [T.Disk.Engine]
      {p : Province} {o : Order} {P} :
    p.OK → o.OK p → o.Aware P → o.Given p P
  cells (k) : Press.cells k = Press.cells .full
  render [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → ∀ (v) (l : Hy (Ledger ℝ)), (s.b.ledger v).Link l →
      ∀ k, ∀ a ∈ Press.cells k,
        (Press.staveK s.b.print (s.b.ledger v) k a).Renders (Press.staveRaw s.b.print l k a) ∧
        Models (Press.bandK s.b.print (s.b.ledger v) k a) (Press.bandRaw s.b.print l k a)
  lite [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → ∀ v, ∀ a ∈ Press.cells .lite,
      ∃ U, (∀ x, 1e-7 * s.b.slip.dial.W ≤ s.b.hall.level x → x ∈ U) ∧
        Passport.Facing (s.b.slip.year.pen a 20000) (s.b.slip.leaflet.ratio a)
          U .ident false false
          (Press.staveK s.b.print (s.b.ledger v) .full a)
          (Press.staveK s.b.print (s.b.ledger v) .lite a)
          (Press.bandK s.b.print (s.b.ledger v) .full a)
          (Press.bandK s.b.print (s.b.ledger v) .lite a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
