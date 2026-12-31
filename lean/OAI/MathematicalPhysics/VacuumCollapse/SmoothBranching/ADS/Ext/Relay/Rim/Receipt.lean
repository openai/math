module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng

/-!
# Rim actors

The staves covering the cap (ADS rgeo; also dann, rattach).
In particular: untiled, repitched across years, transversality
by yaw gaps. `Receipt` for the single-layer criteria and heading
bounds to help with the remaining duet tests across layers.
See `Actors.Reunion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo

class Receipt [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
    [PiecerAll] : Prop where
  score [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.rim.Score
  years [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.rim.Years
  duets [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.rim.Duets
  ray [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.role = .rim → a.Valid p → ∀ v e b,
      let f := a.half e v
      f.Visible b ∨ f.Shows b →
      let u := f.guide.heading b
      let x := f.win.pos b
      let g := a.b.nom v x
      Heng.Frame a.b.hall.s x g ∧ Heng.Ray g u ∧
        |u 0| ∈ Set.Icc (a.b.hall.d ^ s 605) (a.b.hall.d ^ s 605)⁻¹ ∧
        |Heng.peg x g u| ∈ Set.Icc (a.b.hall.d ^ s 606) (a.b.hall.d ^ s 604)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
