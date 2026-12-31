module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# The portfolio associated to a year

We make a family of observers for the exterior WKB solves. The
parameters are the time shift, longitude shift, and supplementary
slow angle (`Sky`). Everything is determined by the compact year's
brochure and a few switches (the survey and whether or not to use
short masts). Masts are for auxiliary checks; before changing
observers they're determined by the same parameters as individual
staves.

Thus there is a portfolio `file` for these parameters, and its lobby (data
for the actual WKB solver) coincides with the brochure's `lobbyISO`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Rotate

variable [Request] [Design] [Forecast] [Zoom]
variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]

variable (b : Brochure) (q : Survey)

abbrev all := cells b.hall.lane q

/-- Geometry of a year, with arbitrary mast choices. -/
def sky (n : Year.Cell → K → Mast) : Portfolio (Fin 3) where
  year := b.slip.year
  leaflet := b.slip.leaflet
  base := base b.nom
  stave a := stave (b.stave q a)
  band a := band (b.band q a)
  mast a := mast (n a)

abbrev blank : Mast := ⟨fun _ => 0, fun _ _ => 0⟩

variable [Relay.Head]

def mastOf (t : Ticket) (l : Relay.Ledger K) (q : Survey) (short : Bool)
    (a : Year.Cell) : Mast :=
  match sector t.hall.lane a with
  | .inner => blank
  | .relay => Relay.Head.mast t.print l q.crop short a
  | .disk => blank

abbrev masts (short : Bool) (a : Year.Cell) (v : K) : Mast :=
  mastOf b.toTicket (b.ledger v) q short a

def file (short : Bool) : Portfolio (Fin 3) :=
  sky b q (masts b q short)

abbrev folio := file b q false

variable (short : Bool)

theorem file_lobby (z : Sky) :
    (file b q short).lobby z = b.lobbyISO q (wind z) (z 2) := rfl

theorem lobby_calm (v : K) :
    (file b q short).lobby (calm v) = b.lobby q v := by
  rw [file_lobby, wind_calm, calm_two, Brochure.lobbyISO_ident]

omit [Relay.Head] in
/-- Rendering guard, with or without the canonical masts. -/
theorem Portfolio.Valid.guarded {b : Brochure} {q : Survey} {n t W s}
    (h : (sky b q n).Valid W t s) {a} (ha : a ∈ s) (v : K) :
    Guarded (b.slip.leaflet.tau a) (b.nom v) (b.stave q a v) (b.band q a v) := by
  rw [← base_calm v b.nom, ← stave_calm v (b.stave q a), ← band_calm v (b.band q a)]
  exact .atParam (h.guard ha) (calm v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
