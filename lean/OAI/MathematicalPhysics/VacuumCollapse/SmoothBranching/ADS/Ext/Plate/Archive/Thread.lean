module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Needle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.GalleryFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib

/-!
# The stored plate through half a step

Define the archive test and payload accessors, the incoming plate
tray and its immediate edit. Prove their guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc Ultra

open Stage Silo Stage.Scenario D.Tail

variable [Request] [Design] [Forecast] [Block]

@[expose] def cache (b : Bus) : Cache := b.get 2710000

@[expose, instance_reducible]
def cabinet : Gallery where
  plate a y b := showPlate a y.X (cache b)
  target a y b := showTarget a y.X (cache b)
  far _ y b := (fields y.X (cache b).draft).far
  sky _ y b := (fields y.X (cache b).draft).sky

attribute [local instance] cabinet

theorem Photograph.image [Zoom] {d : Date} {p far sky} {b : Hy Bus}
    (h : Photograph d (cache b) p far sky) : Image d b p far sky :=
  ⟨h.plate.mix, h.plate.graph, h.target, h.far_link, h.sky_link⟩

variable [Aperture] [Vista] [Bell] [AlmanacTables]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [Rules]

@[expose] def checkpoint (p : Input) (_t b : Bus) : Prop :=
  Licensed p.toSite p.hall p.almanac (cache b)

stage_check checkpoint

variable [Script] [Cast]

section
variable [PBFeeds]

/-- Input obligation for the plate at start-up. -/
class Start : Prop where
  warm [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → Warm Rules.vortex day0 hall y PBFeeds.p

/-- The guarantees we keep internally for the incoming tray. -/
class Receipt [TrayPlate] : Prop where
  account [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Account day0 hall y TrayPlate.p

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

structure Decoded (p : Plate K) : Prop where
  account : Account day0 hall y (fun _ => p)
  view : ∃ far sky, Tagged hall y p far sky ∧ Image day0 Hand.old p far sky
  compass : ∃ Y, Compass hall y p Y

open Classical in
def chosen : Plate K :=
  if h : ∃ p, Decoded p then h.choose else PBFeeds.p 0

end

@[instance_reducible]
def tray : TrayPlate where
  p v := if (y).age = 0 then PBFeeds.p v else chosen

attribute [local instance] tray

variable [checkpoint.Read] [Foundation] [Theory] [TransferTheory] [FilterTheory]
  [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] [AxK.Theory]

private theorem decoded [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (i : (y).age ≠ 0) : Decoded chosen := by
  have license : Current day0 (cache Hand.old) := by
    filter_upwards [Calendar.today.first, Hand.checkpoint] with u age check
    rw [Mark.shift_zero] at age
    exact checkpoint.Read.get _ _ _ (check (mt age.mp i))
  have f := Foundation.today
  obtain ⟨_, _, c⟩ := f.store.collect f.weather f.funded license
  have h : ∃ p, Decoded p :=
    ⟨_, c.account, ⟨_, _, c.tagged, c.photo.image⟩,
      ⟨_, (c.needle Foundation.tune f.weather.pos).works⟩⟩
  rw [chosen, dite_eq_left h]
  exact h.choose_spec

theorem receipt [Start] : Receipt where
  account := by
    intros
    change Account _ _ _ (fun v => if (y).age = 0 then PBFeeds.p v else chosen)
    by_cases i : (y).age = 0
    · simp only [ite_eq_left i]
      have f := Foundation.today
      exact account_warm f.weather.toSeason f.funded (Start.warm i)
    · simp only [ite_eq_right i]
      exact (decoded i).account

theorem portal [Start] : Portal where
  ready := receipt.account.ready
  start i := funext fun _ => ite_eq_left i
  static i _ := (ite_eq_right i).trans (ite_eq_right i).symm
  tagged i := by
    rw [show TrayPlate.p 0 = chosen from ite_eq_right i]
    exact (decoded i).view
  compass i := by
    rw [show TrayPlate.p 0 = chosen from ite_eq_right i]
    exact (decoded i).compass

end

variable [TrayPlate] [CapeHands] [Room.Far]

@[instance_reducible]
def blendWire : MixPlate where
  p := blend TrayPlate.p CapeHands.heat Room.Far.heat

/-- Input obligations for edits. -/
class Changes : Prop where
  near [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Edit hall y TrayPlate.p CapeHands.heat
  far [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Edit hall y TrayPlate.p Room.Far.heat

section
variable [Receipt] [Changes] [Foundation]

attribute [local instance] blendWire

private theorem woven [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Fabric hall y TrayPlate.p MixPlate.p :=
  fabric Receipt.account.ready Changes.near Changes.far (line_le Foundation.today.weather.toSeason)

theorem loom : Loom where
  mix := rfl
  clad := woven.clad
  axial := woven.axial
  zone := woven.zone

end

omit [Rules] in
theorem fabric_of_loom [MixPlate] [Loom] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Fabric hall y TrayPlate.p MixPlate.p :=
  ⟨Loom.clad, Loom.axial, Loom.zone, by rw [Loom.mix]; exact fun _ => rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Plate.Archive.cabinet
  SmoothBranching.ADS.Ext.Plate.Archive.tray
  SmoothBranching.ADS.Ext.Plate.Archive.portal
  SmoothBranching.ADS.Ext.Plate.Archive.receipt
  SmoothBranching.ADS.Ext.Plate.Archive.blendWire
  SmoothBranching.ADS.Ext.Plate.Archive.loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
