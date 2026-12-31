module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Workday
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Arctic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceInterval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy

/-!
# Commission the metric fields

Here we provide the field data used in a compact step and reconstruct
it at both ends. In particular this closes the Warden side of the
transaction for the secular drift tolerance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Commission

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc
open Ultra Stage Stage.Scenario D.Tail Harbor Room.Station

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Aperture] [Vista]
variable [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1
local notation "r" => (5 - (Almanac.X (Slip.toAlmanac y))⁻¹)
local notation "w" => (Slip.x y * c 92)
local notation "w₁" => (Slip.x y * c 93)
local notation "w₃" => (Slip.x y * c 99.95)

/-! ## Data

Raw accessors for reconstruction are functions on the bus fixed
before even building the checkpoint test. They can use raw fields
from the other systems.

The metric fields over K are the quiet patch, checkpoint readings
and local patch formulas. These are single-step constructions using
the skill of other systems (like the proposals for modifications),
at different points in the step.

Mail carries the main data just as it is at the indicated point of
the step — one part even copies the incoming bed! No need to glorify
the representatives before decoding.

-/

@[instance_reducible]
def archive [Morn] [Shed] [Ell.Respond] [Backdrop] [DawnStock] : Archive where
  nominal p s := (decoder p).restore (collect s) p.sun (p.baseMist s)
  upper p s := (decoder p).mask (collect s).upper
  lower p s := (decoder p).mask (collect s).lower

@[instance_reducible]
def home [Awning] : Home where
  bed p s := (decoder p).unfoldCot (collect s) (Awning.read p s)

@[instance_reducible]
def current [Archive] : NomNow where
  g := if (y).age = 0 then fun _ => repairK hall.ann venue
    else fun _ => clothShadow (Archive.nominal point Hand.old)

@[instance_reducible]
def incoming [Home] [PBFeeds] : TrayBed where
  g := if (y).age = 0 then PBFeeds.g
    else fun _ => clothShadow (Home.bed point Hand.old)

@[instance_reducible]
def proposed [Morn] [Shed] [Ell.KRespond] [Backdrop] [DawnStock] [Room.Shade] [TrayBed] : NomNext where
  g := ahead TrayBed.g sun (fun _ => twinMist) Room.Shade.upper Room.Shade.lower

@[instance_reducible]
def combine [CapeHands] [Room.Far] [TrayBed] : MixBed where
  g v x := CapeHands.g v x + Room.Far.g v x - TrayBed.g v x

@[instance_reducible]
def package [Room.Shade] [TrayBed] [OutBed] : Payload where
  mail := parcel (TrayBed.g 0) OutBed.g Room.Shade.upper Room.Shade.lower

/-! ## Far fields for nomination -/

section Far

variable [Zoom] [Desk] [Desk.Compact] [Scenario]

omit [Cast] [Aperture] [Vista] in
theorem off {x} (hx : r ≤ Hall.radius x) : 0.38 ≤ |AxK.srad x - 3| := by
  rw [radius] at hx
  linarith only [radius_four, hx, le_abs_self (AxK.srad x - 3)]

omit [Cast] in
theorem sunlight [AxK.Theory] [Morn] [Shed] [Room.SunTheory] (hl : lane = .main) :
    Gross w hall (y).time venue r sun where
  width := let h := Room.SunTheory.main hl; h.width.mono' (h.budget.trans (by eprice []))
  symm := (Room.SunTheory.main hl).symm
  time hs := (Room.SunTheory.main hl).time hs
  fake v x hx := sun_out v x (off hx)
  axial hz _ _ := by
    rw [← AxK.rotM_mulVec, Loom.rot_trivial (mz_one hl) hz,
      Matrix.one_mulVec, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

omit [Cast] in
theorem mist {f F} (a : Warm (tankWidth y) ∅ f) (b : Reel venue hall.d f F) :
    Gross w hall (y).time venue r (fun _ => f) where
  width := (a.toUniformZ.mono' (by unfold tankWidth; split <;> eprice [])).pre_snd
  symm _ := a.symm
  time _ _ x := (a.toric x).time _
  axial _ _ x := (a.toric x).axial _
  fake _ x hx := b.agrees x (off hx)

omit [Cast] [Aperture] [Vista] in
theorem signal {u} (h : Room.Shade.Fit w (y).time.inherited u) : Signal u where
  width := h.width
  time := h.time
  price x := Price.one.of_le (h.bounds x).1 (h.bounds x).2

end Far

/-! ## Ingress of the current nomination -/

section Current

attribute [local instance] current

section
variable [Archive] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

lemma first_now (hy : (y).age = 0) : NomNow.g = fun _ => repairK hall.ann venue :=
  ite_eq_left hy

lemma later_now (hy : (y).age ≠ 0) :
    NomNow.g = fun _ => clothShadow (Archive.nominal point Hand.old) := ite_eq_right hy

end

variable [Forecast.Ready] [Booking]
  [AxK.Theory] [TransferTheory] [FilterTheory] [ElemTheory] [ArcTheory] [RepairTheory]

variable [Morn] [Shed] [Ell.Respond] [Backdrop] [DawnStock] [Ell.KRespond]
  [Room.SunTheory] [DawnProgram] [BoxOffice]
attribute [local instance] archive

lemma nomination [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    NomReport (sun 0) baseMist (Archive.nominal point Hand.old)
      (Archive.upper point Hand.old) (Archive.lower point Hand.old) := by
  refine read_nom hy (collect Hand.old) (S := point.sun) (M := point.baseMist Hand.old) fun l => ?_
  let t := BoxOffice.ticket l
  exact ⟨(show sun = fun _ => sun 0 from funext (sun_later hy)) ▸ sunlight l,
    mist t.base t.baseReel, (Room.SunTheory.main l).models, t.baseReel.models⟩

theorem oldPatch : OldPatch where
  upper hy l _ x hx a := by rw [later_now hy]; exact ((nomination hy).patch l x hx).1 a
  lower hy l _ x hx a b := by rw [later_now hy]; exact ((nomination hy).patch l x hx).2 a b

theorem now [DriftTheory] [LowTheory] [Home] [test.Read] : Now where
  paid := by
    intros
    by_cases hy : (y).age = 0
    · rw [first_now hy]
      exact pay (quiet (by eprice [])) basis.paid.taut.drift
    · rw [later_now hy]
      let h := nomination hy
      exact pay h.gross ((passed hy).nom hy h.gross h.mount)
  near := by
    intros
    by_cases hy : (y).age = 0
    · rw [first_now hy]
      exact basis.near
    · rw [later_now hy]
      exact (nomination hy).near
  const _ := by
    by_cases hy : (y).age = 0
    · rw [first_now hy]
    · rw [later_now hy]
  zero hy v := congrFun (first_now hy) v
  mount hy := by rw [later_now hy]; exact (nomination hy).mount
  upper hy := (nomination hy).upper
  lower hy := (nomination hy).lower

end Current

/-! ## Ingress of the soft metric -/

section Incoming

attribute [local instance] incoming
variable [PBFeeds]

section
variable [Home] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

omit [Aperture] [Vista] in
lemma first_tray (hy : (y).age = 0) : TrayBed.g = PBFeeds.g := ite_eq_left hy

omit [Aperture] [Vista] in
lemma later_tray (hy : (y).age ≠ 0) :
    TrayBed.g = fun _ => clothShadow (Home.bed point Hand.old) := ite_eq_right hy

end

attribute [local instance] home
variable [Awning] [ArcticSleeve] [Arctic]
variable [Forecast.Ready] [Booking]
  [AxK.Theory] [TransferTheory] [FilterTheory] [ElemTheory] [RepairTheory]

omit [PBFeeds] in
theorem cot [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    let g := clothShadow (Home.bed point Hand.old)
    Gross w₁ hall (y).time venue r (fun _ => g) ∧
    Mounted g (Home.bed point Hand.old) point.almanac.time.inherited ∧
    ∀ x, 1e-7 * Hall.collar (y).X ≤ hall.level x →
      hall.level x ≤ 500 * ((y).X ^ 10)⁻¹ → g x = ArcticSleeve.g x :=
  let t := Arctic.read hy
  read_cot hy (collect Hand.old)
    { width := (t.width.mono' (by eprice [])).pre_snd
      symm _ := t.symm
      axial _ _ := t.axial _
      time hs _ := t.time hs.fast }
    t.models

theorem wing : Wing where
  pb := first_tray
  arctic hy v x h k := by rw [later_tray hy]; exact (cot hy).2.2 x h k

variable [Plate.Rules] [NomNow] [PB] [Archive] [Now] [test.Read] [ArcTheory]

theorem incoming_budget [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Gross w₁ hall (y).time venue r TrayBed.g ∧ Drift venue TrayBed.g slack := by
  by_cases hy : (y).age = 0
  · rw [first_tray hy]
    exact ⟨PB.gross hy, advance_initial (PB.gross hy).width (by eprice []) fun v x => by
      rw [← Now.zero hy v]
      exact PB.pair hy v x⟩
  · rw [later_tray hy]
    exact ⟨(cot hy).1, (passed hy).slack_drift hy (cot hy).1 (cot hy).2.1⟩

theorem tray [DriftTheory] [LowTheory] : Tray where
  paid := pay incoming_budget.1 (drift_mono incoming_budget.2 slack_le)
  slack := incoming_budget.2
  pair v x := by
    by_cases hy : (y).age = 0
    · rw [first_tray hy]
      exact (PB.pair hy v x).mono (by eprice [])
    · rw [later_tray hy, Now.const v]
      exact (passed hy).pair hy (cot hy).1 (cot hy).2.1 Now.paid.toGross (Now.mount hy) x
  pair_zero hy v x := by rw [first_tray hy]; exact PB.pair hy v x
  warm v x hx := by
    by_cases hy : (y).age = 0
    · rw [first_tray hy]; exact PB.warm hy v x hx
    · rw [later_tray hy]
      exact (passed hy).warm hy (cot hy).1 (cot hy).2.1 x hx
  const hy _ := by rw [later_tray hy]
  mount hy := by rw [later_tray hy]; exact (cot hy).2.1

end Incoming

/-! ## Next nomination -/

section Proposed

variable [Morn] [Shed] [Ell.KRespond] [Backdrop] [DawnStock] [Room.Shade] [TrayBed] [Booking]
attribute [local instance] proposed

theorem patch : Patch where
  upper l _ _ hx a := y_eye.upper l hx a
  lower l _ _ hx a b := y_eye.lower l hx a b

variable [NomNow] [Home] [Tray] [Room.Interval]

theorem pair [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price ((z).x * (z).page.v 225) (NomNext.g v x - TrayBed.g v x) :=
  ahead_price v x (Tray.warm v x)
    (fun l h => Room.Interval.upper l v x (lt_of_le_of_lt (by norm_num) h))
    (fun l h => Room.Interval.lower l v x (lt_of_le_of_lt (by norm_num) h))

theorem proposal [Ell.Respond] [DawnProgram] [BoxOffice] [Room.SunTheory] [Room.Stamp]
    [AxK.Theory] [ElemTheory] [RepairTheory] [ArcTheory] [DriftTheory] [LowTheory] :
    Next where
  paid := charge (by eprice []) (ahead_gross Tray.paid.toGross fun l =>
    let t := BoxOffice.ticket l
    ⟨sunlight l, mist t.twin t.twinReel,
     signal Room.Stamp.upper, signal Room.Stamp.lower⟩) pair
  near := fun _ _ => y_eye.nominate_near
  pair := pair
  const hy v := ahead_const v (Tray.const hy v) fun _ => ⟨sun_later hy v, rfl⟩

end Proposed

/-! ## Combined renewals -/

section Mix

attribute [local instance] combine
variable [CapeHands] [Room.Far] [TrayBed] [TrayPlate] [Room.Splice]

theorem blend : Blend where
  formula _ _ := rfl
  disk l v x := by
    change _ + Room.Far.g v x - _ = _
    rw [Room.Splice.support v x (Or.inl l), add_sub_cancel_right]

variable [Cape]

theorem renewal_price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price (3 * (y).year.P 31) (MixBed.g v x - TrayBed.g v x) := by
  rw [blend.formula]
  rw [add_sub_assoc, add_sub_right_comm]
  exact (Cape.price v x).add (Room.Splice.price v x)

variable [NomNow] [Home] [Tray] [RawTheory]

theorem renewal_gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Gross w₃ hall (y).time venue r MixBed.g where
  width := (Cape.gross.width.add Room.Splice.gross.width).sub (Tray.paid.width.mono' (by eprice []))
  symm v x := ((Cape.gross.symm v x).add (Room.Splice.gross.symm v x)).sub (Tray.paid.symm v x)
  fake v x h := by
    rw [blend.formula, Cape.gross.fake v x h, Room.Splice.gross.fake v x h, Tray.paid.fake v x h,
      add_sub_cancel_right]
  time hs _ _ := by
    rw [blend.formula, Cape.gross.time hs, Room.Splice.gross.time hs, Tray.paid.time hs, blend.formula]
  axial ht _ _ := by
    rw [blend.formula, Cape.gross.axial ht, Room.Splice.gross.axial ht, Tray.paid.axial ht,
      blend.formula, mul_sub, mul_add, sub_mul, add_mul]

theorem mix [Booking] [ArcTheory] [DriftTheory] [LowTheory] : Mix where
  paid := charge (by eprice []) renewal_gross (fun v x => (renewal_price v x).mono mix_price_le)
  price := renewal_price

end Mix

/-! ## Egress -/

variable [TrayBed] [OutBed]

/-- Final wage account carried into the checkpoint. Split this off
before the actual checkpoint; for charging the checkpoint we'll also
use the next nomination's surplus. -/
class Receipt : Prop where
  account [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Payment

theorem receipt [Booking] [DriftTheory] [LowTheory] [ArcTheory] [NomNow] [Home] [Tray]
    [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
    [D.E.Size] [D.G.Maker] [T.Glide.Early] [RSky.Lamp] [NomNext] [MixBed] [Mix]
    [PassPlate] [TrayCoat] [Passport.Still] [LastBed] [LastPlate]
    [Bowl.Serve] [Plate.Rules] [OutPlate] [OutCoat] [Canopy] : Receipt where
  account := payment (Bowl.Serve.price 0) Canopy.price Canopy.gross Canopy.warm

variable [Written]

section Record

variable [Room.Shade]
attribute [local instance] package
variable [Payload.mail.Packed]

omit [Aperture] [Vista] [Bell] [AlmanacTables] in
lemma open_mail [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] [UIdx] :
    collect Written.new = parcel (TrayBed.g 0) OutBed.g Room.Shade.upper Room.Shade.lower :=
  Bus.get_eq Payload.mail.Packed.eqn

variable [Morn] [Shed] [Ell.Respond] [Backdrop] [DawnStock] [Room.Stamp]
variable [Booking] [Forecast.Ready] [AxK.Theory] [FilterTheory]
attribute [local instance] archive

theorem stamp : Stamp where
  upper l := by
    change Models _ ((decoder point.next).mask (collect Written.new).upper)
    simp only [open_mail]
    exact transmit_signal (signal Room.Stamp.upper) l
  lower l := by
    change Models _ ((decoder point.next).mask (collect Written.new).lower)
    simp only [open_mail]
    exact transmit_signal (signal Room.Stamp.lower) l

variable [Ell.KRespond] [Awning] [NomNow]
attribute [local instance] home proposed

theorem keep [Receipt] [Now] [Tray] [Next] [NewStock] [After] [Room.SunTheory] [Roundtrip] :
    Keep where
  paid := Receipt.account.paid
  price := Receipt.account.price
  zero hy x := (Receipt.account.price x).sub_trans (open_price hy 0 x)
  nominate := by
    intros
    change Mounted _ ((decoder point.next).restore (collect Written.new)
      point.sun (point.next.baseMist Written.new)) _
    simp only [open_mail]
    exact record_nom Tray.paid Next.paid.toGross
      (fun l => ⟨(Room.SunTheory.main l).models, (After.shows l).base,
        signal Room.Stamp.upper, signal Room.Stamp.lower⟩)
  mount := by
    intros
    obtain ⟨g, a, b⟩ := Roundtrip.exists_read
    change Mounted _ ((decoder point.next).unfoldCot (collect Written.new)
      (Awning.read point.next Written.new)) _
    simp only [open_mail]
    exact record_cot Receipt.account.paid a.models (fun x h k => (b x h k).symm)

end Record

theorem checkpoint [Booking] [NomNow] [Archive] [Home] [Tray] [NomNext] [Next] [Keep] [Receipt]
    [ArcTheory] [TransferTheory] [Forecast.Ready] : test.Write where
  done := Receipt.account.passes Keep.nominate Keep.mount

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.archive
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.home
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.current
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.incoming
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.proposed
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.combine
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.package
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.oldPatch
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.now
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.wing
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.tray
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.patch
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.proposal
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.blend
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.mix
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.receipt
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.stamp
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.keep
  SmoothBranching.ADS.Ext.Silo.Warden.Commission.checkpoint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Commission
