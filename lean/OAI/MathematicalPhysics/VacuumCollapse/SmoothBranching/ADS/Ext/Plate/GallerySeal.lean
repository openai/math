module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Released

/-!
# Writing out the plate cache

The ingredients for an outgoing record are all available in the
course of a step; choose a raw record with the required properties,
then use that component of the new checkpoint for the iteration's
two obligations regarding the archive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc Ultra Stage Silo Stage.Scenario Archive

variable [Request] [Design] [Forecast] [Block] [Rules]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast]
  [Room.FarMark] [RSky.Mark] [OutPlate]

section
attribute [local instance] Scenario.calendar
open Calendar (slip)

/-- Input obligation regarding amendments. -/
class Archive.Serving [TrayPlate] [MixPlate] [PassPlate] [LastPlate] : Prop where
  trail [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Trail day1 hall (slip 0) (slip 1) TrayPlate.p MixPlate.p PassPlate.p LastPlate.p
      OutPlate.p Room.FarMark.far RSky.Mark.sky

end

abbrev Archive.Record [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (k : Hy Cache) : Prop :=
  Current day1 k ∧ Photograph day1 k OutPlate.p Room.FarMark.far RSky.Mark.sky

class Seal where
  payload [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Hy Cache
  record [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Record payload

section
variable [TrayPlate] [MixPlate] [PassPlate] [LastPlate]
  [Receipt] [Foundation] [Serving]
  [Theory] [TransferTheory] [FilterTheory] [GenericAPI.SizeTheory]
  [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]

private theorem exists_record [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ k : Hy Cache, Record k :=
  Foundation.tomorrow.store.record Foundation.tomorrow.weather
    (Serving.trail.settle Foundation.upgrade Receipt.account)

@[instance_reducible]
def Archive.sealing : Seal where
  payload := exists_record.choose
  record := exists_record.choose_spec

end

variable [Seal]

stage_state 2710000 Seal.payload

variable [Written] [Seal.payload.Packed]

private theorem recorded [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Record (cache Written.new) := by
  have e : @Eq (Hy Cache) (cache Written.new) Seal.payload := by
    funext
    exact Bus.get_eq Seal.payload.Packed.eqn
  exact e ▸ Seal.record

theorem Archive.write : checkpoint.Write where
  done := recorded.1

attribute [local instance] cabinet

theorem Archive.release : Released where
  image := recorded.2.image

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Plate.Archive.sealing
  SmoothBranching.ADS.Ext.Plate.Archive.write
  SmoothBranching.ADS.Ext.Plate.Archive.release

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
