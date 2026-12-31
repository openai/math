module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Wall pencilling year on year

This is for the interaction of a copy of the wall construction
with itself, including across years (likewise from ensemble to
ensemble). Region coverage and the interaction with the other
copy are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
open Spark Stave

/-- Launcher provisions for using wall staves of the same color. -/
class Infuse : Prop where
  years [AlmanacTables] [Zoom] [Desk] [Calendar]
      {p : Province} {s : Stagebill} {a : Take} {t} :
    p.OK → s.OK p → a.role = .wall → a.At s t →
    (∀ e v c, Bright ((a.half e v).haze a.short c) →
      a.Places ((a.half e v).win.pos c)) →
    a.RoleAt t
  duets [AlmanacTables] [Zoom] [Desk] [Calendar]
      {p : Province} {g : Ensemble} {d a d' b t} :
    p.OK → g.OK p → Versus g d a d' b →
    a.role = .wall → b.role = .wall → a.color = b.color →
    a.At (g.day d) t → b.At (g.day d') t →
    ∀ i : Bool, ∃ B, ∀ ⦃t'⦄,
      a.Pays (g.day d) t' → b.Pays (g.day d') t' → a.Duet b t' i B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
