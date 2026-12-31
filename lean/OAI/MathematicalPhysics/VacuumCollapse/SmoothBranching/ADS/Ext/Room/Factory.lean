module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Inkpatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook

/-!
# Configuring preparation and renewal

These are the actual room configurations. Uses are in ADS `rell`, `rattach`.
For the yearly calls we work on the main lane only.

* `morningPacket`: through-wall stationary work, polar insertion.
* `singlePacket`: current-year geometries, single-year renewal
  calculations (including short radial sweeps, upper and lower).
* `doublePacket`: like `singlePacket` but we also install the next year's
  waves. For renewing the through-wall stationary twin and running the
  sweeps.
* `tomorrowPacket`: like `singlePacket` one year later; used to ensure
  we can pass to the next year. The geometry of `doublePacket` for
  that year is reused (with frozen angle).

In all of this, angles matter because of the year-zero spectator
carried in the renewal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo Harbor Station Stage Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]

/-! ## Preparation -/

/-- Preparation uses a single geometry with nomination `dawnNom`. -/
def morningPacket : Packet where
  now := .one dawn
  next := .one dawn
  pair := false
  sun _ := dawnVenueK
  tank _ := dawnVenueK
  wall _ := dawnNom

/-! ## Renewal -/

variable [AlmanacTables] [RSky.Lamp] [Morn] [Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Near-annulus common field. -/
abbrev quietWall : Cloth K := repairK hall.ann venue

/-- Current geometries. Year zero uses just the actual nomination.
Otherwise on the upper side use the outer solution, patched near
the annulus; on the lower side, the older stationary twin (also
patched). Don't need grazing data on the lower side. -/
def nowOffice [NomNow] : Office where
  toTicket := current.toTicket
  hiLedger v :=
    { nom := if (slip 0).age = 0 then current.nom v else inkpatch hall quietWall (sun v)
      graze := (current.ledger v).graze }
  loLedger v :=
    { nom := if (slip 0).age = 0 then current.nom v else inkpatch hall quietWall baseMist
      graze := .blank }

/-- Next geometries. Advance the stationary twin used in nomination. -/
def nextOffice [NomNext] : Office where
  toTicket := ahead.toTicket
  hiLedger v := ⟨inkpatch hall quietWall (sun v), (ahead.ledger v).graze⟩
  loLedger _ := ⟨inkpatch hall quietWall twinMist, .blank⟩

def singlePacket [NomNow] : Packet where
  now := nowOffice
  next := nowOffice
  pair := false
  sun := sun
  tank _ := twinMist
  wall _ := quietWall

def doublePacket [NomNow] [NomNext] : Packet :=
  { singlePacket with next := nextOffice, pair := true }

def tomorrowPacket [NomNext] [NewStock] : Packet where
  now := nextOffice.pin 0
  next := nextOffice.pin 0
  pair := false
  sun _ := sun 0
  tank _ := newMist
  wall _ := quietWall

theorem nowOffice_first [NomNow] (h : (slip 0).age = 0) : nowOffice = Office.one current := by
  simp only [nowOffice, current, h, ↓reduceIte]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
