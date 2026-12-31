module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.GallerySeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Polish

/-!
# Deposition of plate data in the Gallery

Adapters to the archive protocol, from the various stages of
the plate construction in a step. See
`Thread`, `Seal` and the plate interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false

public section

section
open Stage Silo D.Tail

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

theorem start [Rules] [NomNow] [PBFeeds] [PB] : Start where
  warm := PB.plate

variable [TrayPlate] [CapeHands] [Room.Far]

theorem changes [TrayBed] [Cape] [Room.Splice] : Changes where
  near := Cape.edit
  far := Room.Splice.edit

variable [Rules] [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp] [RSky.Mark] [Room.FarMark]
variable [NomNow] [NomNext] [MixBed] [MixPlate] [PassPlate] [TrayCoat] [Passport.Still]
variable [LastBed] [LastPlate] [OutPlate]

variable [Loom] [RSky.Polish] [Bowl.Serve] [Room.Latter]

theorem serving [OutBed] [OutCoat] [Canopy] : Serving where
  trail := {
    edits := fabric_of_loom
    polish := RSky.Polish.passage.polished
    peel := Bowl.Serve.peeled
    handover := Canopy.plate
    far_tag := Room.Latter.tag
    sky_tag := RSky.Polish.passage.sky
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Plate.Archive.start
  SmoothBranching.ADS.Ext.Plate.Archive.changes
  SmoothBranching.ADS.Ext.Plate.Archive.serving

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
