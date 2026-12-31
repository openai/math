module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Hallway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Broad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPrint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MailContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankCharter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates

/-!
# Prices by renewal sweeps on exposure zones

Track the paired sweep in renewal of compact equations (ADS
`rattach`). Here:

* Mosaic: fitting together the corrections after renewal;
* Usher: exploiting the precise renewal zones for comparisons;
* Festival: coordinating schedules and readouts, even sharp
  information in the exposure checkpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Mosaic: On the far exposures after renewal

Identify the fields, costs and sharp support information after
both renewals (near and far).
-/

section

open ZoomCalc Stage Stage.Scenario Silo Plate RSky D.Tail

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "Y" => Calendar.slip 0
local notation "Z" => Calendar.slip 1

section Numeric

/-- Smaller depth threshold, still sufficient to be beyond the
other proposed modification. -/
def spill (x : KV 4) : Prop := hall.d ^ s 640 ≤ hall.level x

variable [Bell] [AlmanacTables] [Forecast.Ready]

theorem spill_limit (m : lane = .main) {A} (hA : Price 0 A) :
    A * (Y).dial.a < hall.d ^ s 640 := by
  have h : Calendar.dw * (s 640) ≤ (Y).x := by
    refine le_trans ?_ (Calendar.x_ge Calendar.today)
    refine mul_le_mul_of_nonneg_left ?_ Calendar.dw_nonneg
    rw [show Calendar.lane = .main from m]
    dsimp only [Lane.startWt]
    price []
  have q := Calendar.stamp_scale.pow (s 640)
  have a : ExactPrice ((Y).x * 10) (Y).dial.a := .mon _
  have a9 : Price ((Y).x * 10) (A * (Y).dial.a) := by
    simpa using hA.mul a.price
  exact lt_of_le_of_lt (le_abs_self _)
    (((a9.high (by linarith only [h,(Y).pos])).abs_lt q.low).trans_le
      (abs_of_pos q.pos).le)
theorem cape_edge (m : lane = .main) :
    9 * (Y).dial.a < hall.d ^ s 640 :=
  spill_limit m (Price.ofNat _)

end Numeric

variable [Bell] [AlmanacTables] [Cast] [Shade]
variable [TrayBed] [TrayPlate] [Duet]

section Around
variable [Hand] (m : lane = .main) {b : Bool}
include m

theorem Full.spill {x} (h : Full b x) : spill x :=
  sep.trans (le_of_not_gt (fun lt => one_ne_zero
    (h.1.symm.trans ((Duet.voice m b).off x (.inr lt.le)))))

theorem Full.quiet [ArcTheory] [Room.Stamp] {z : Pt K} (h : Full b z.1)
    (hz : z ∈ slit) (v) : (TrayPlate.p v).S =ᶠ[nhdsZ z] 0 := by
  have hol : HolAt (mask b) z.1 := by
    cases b
    · exact Room.Stamp.lower.width.holAt z.1
    · exact Room.Stamp.upper.width.holAt z.1
  obtain ⟨p,hp⟩ := hol.contAtZ 0
  obtain ⟨q,k⟩ := exists_exact (show z.2 ≠ 0 from hz)
  filter_upwards [disc_mem_nhdsZ p,disc_mem_nhdsZ q] with u hp' hq'
  have e := mem_disc.mp (hp hp'.fst)
  have a : ExactPrice 0 (mask b z.1) := h.1.symm ▸ ExactPrice.one
  have e' := a.add e
  have l := k.add (mem_disc.mp hq'.snd)
  rw [add_sub_cancel] at e' l
  exact ((Duet.voice m b).clear v).vacant u e'.ne_zero l.ne_zero

end Around

variable [MixBed] [MixPlate]

structure Display [Hand] (m : lane = .main) : Prop where
  bed (b v x) : Full b x → MixBed.g v x = (Duet.voice m b).g v x
  lamp (b v z) : Full b z.1 → z ∈ slit → Hall.radius z.1 ≤ 7 + 0.5 / (Y).X →
    (MixPlate.p v).H z = (Duet.voice m b).H v z
  quiet (b v z) : Full b z.1 → z ∈ slit → (MixPlate.p v).S =ᶠ[nhdsZ z] 0
  price (v z) : spill z.1 → z ∈ band →
    Price (0.3 * Fare.pay Y) ((MixPlate.p v).H z - (TrayPlate.p v).H z)
  axial (v z) : hall.R z.1 ≤ 0.11 → z ∈ slit →
    AxialAt (TrayPlate.p v).H z → AxialAt (MixPlate.p v).H z

class Mosaic : Prop where
  display [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) : Display m

section
variable [CapeHands] [Far] [Cape] [Refrain]
  [Loom] [Warden.Blend] [ArcTheory] [Room.Stamp] [Forecast.Ready]

private theorem showDisplay [Hand] (m : lane = .main) : Display m where
  bed b v x h := by
    rw [Warden.Blend.formula,Cape.support v x ((cape_edge m).le.trans (h.spill m)),
      Refrain.bed m b v x h, add_sub_cancel_left]
  lamp b v z h hz rad := by
    rw [Loom.mix]
    simp only [blend,Pi.add_apply,Cape.zero v z hz ((cape_edge m).le.trans (h.spill m)),
      Refrain.lamp m b v z h rad,add_zero,add_sub_cancel]

  quiet b v z h hz := by
    rw [Loom.mix]
    exact h.quiet m hz v
  price v z s hz := by
    rw [Loom.mix]
    simp only [blend, Pi.add_apply,Cape.zero v z (band_subset_slit hz)
      ((cape_edge m).le.trans s),add_zero,add_sub_cancel_left]
    exact (Refrain.surplus v z hz).mono (by eprice [(Y).pos])
  axial v z r h := Loom.axial v z h (by convert r using 1; norm_num)

omit [Zoom] [Desk] [Desk.Compact] [Scenario] in
theorem mosaic : Mosaic where
  display m := showDisplay m

end

/-- The high region is above spill. -/
def Spill : Prop := ∀ x, hall.R x ∈ Set.Icc 0.091 1.3 → spill x

theorem gain [Mosaic] [Hand] (m : lane = .main) (s : Spill) :
    Gain hall Y (fun v => (MixPlate.p v).H) (fun v => (TrayPlate.p v).H) :=
  fun v z g => (Mosaic.display m).price v z (s _ g.2.2) g.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Palace.mosaic

/-! ## High-start comparison -/

section
open ZoomCalc Stage Stage.Scenario Silo Plate RSky Lantern

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script] [Cast]
variable [Bell] [AlmanacTables] [Harbor.Morn] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "Y" => Calendar.slip 0

/-- Credentials on the incoming energy, with a stationary reading
for high-start comparison. -/
structure Anchor [TrayPlate] (d : Roll) : Prop where
  joint : Joint width (light d)
  axial (z) : z ∈ band → AxialAt (light d 0) z
  hours (u t) : Holds (light d) u t
  early (z) : z ∈ band → hall.R z.1 ∈ Set.Icc 0.091 0.243 →
    Price ((Y).x * c 135)
      (light d 0 z - OpticK.root (Harbor.Morn.early z.1) z.2)
  tray (v z) : z ∈ band → spill z.1 → Shutter.polar hall (v,z.1) = 0 →
    (TrayPlate.p v).H z = light d v z

variable [TrayPlate]

namespace Anchor
variable {d : Roll} (a : Anchor d)
include a

theorem tray_eq (s : Spill) (v) {z} (hz : z ∈ band)
    (r : hall.R z.1 ∈ Set.Icc 0.091 1.3)
    (e : hall.R z.1 ≤ 0.11 ∨ Away z) :
    (TrayPlate.p v).H z = light d 0 z := by
  rw [a.tray v z hz (s _ r)]
  · simpa [Plate.shift] using a.hours v 0 0 (band_subset_slit hz)
  rcases e with lo|ha
  · exact Shutter.polar_low s_pos (lo.trans (by norm_num))
  · exact Shutter.polar_off s_pos ha

variable [Shade] [TrayBed] [Duet] [MixBed] [MixPlate] [Mosaic]

theorem broad [AxK.Theory] (s : Spill) (m : lane = .main) (toll : (Y).x * c 136 ≤ Harbor.Morn.toll) :
    Broad hall Y (fun v => (MixPlate.p v).H) where
  toll := toll
  axial v z h := by
    obtain ⟨hz,_,lo,hi⟩ := h
    refine (Mosaic.display m).axial _ _ hi (band_subset_slit hz) ?_
    intro θ
    have r : hall.R z.1 ∈ Set.Icc 0.091 1.3 := ⟨lo,hi.trans (by norm_num)⟩
    have e : hall.R (rot θ z).1 = hall.R z.1 := Wash.R_rot ..
    rw [a.tray_eq s v hz r (.inl hi),
        a.tray_eq s v (rot_band hz θ) (e.symm ▸ r) (.inl (e.trans_le hi))]
    exact a.axial _ hz θ
  station := by
    refine ⟨_,a.joint.regular 0,fun z hz => ⟨a.axial _ hz,fun t => ?_⟩, ?_⟩
    · simpa using a.hours 0 t 0 (band_subset_slit hz)
    rintro v z ⟨hz,_,lo,hi⟩ ha
    refine ⟨?_,a.early _ hz ⟨lo,hi⟩⟩
    have r : hall.R z.1 ∈ Set.Icc 0.091 1.3 := ⟨lo,hi.trans (by norm_num)⟩
    rw [← a.tray_eq s v hz r (.inr ha)]
    exact (Mosaic.display m).price v z (s _ r) hz

end Anchor
end

/-!
# Usher: Using the relay footprints in the splice

See ADS `rattach`.

Far exposures span two renewal zones. The footprints enter not
just in covering regions with those zones, but through precise
comparisons between auxiliary geometries for the sweep calculations
and the actual geometry for the wave layer solver. In particular
we exploit:

* Current (one-year) comparison already when nominating for the year
  ahead, with currency of the masks;
* A retreat of exposure renewal zones and a gap in the current
  layers when viewed from the zones ahead;
* Together with nomination matching, the facing comparative for
  staves in use, both now and in advance.
-/

section

open ZoomCalc Stage Relay Silo Zones

def panel (i : Bool) : Panel := bif i then .upper else .lower

theorem panel_ne_wide (i) : panel i ≠ .wide := by cases i <;> intro h <;> cases h

variable [Request] [Design] [Forecast] [Zoom] [Loom]
variable {i : Bool} {b : Brochure} {v : K} {a : ℝ} {x : KV 4}

/-- Exposure region at one score threshold. -/
def seat (i : Bool) (b : Brochure) (v : K) (a : ℝ) : Set (KV 4) :=
  Wallet.zone b v (panel i) a

namespace seat

theorem mail : seat i b v a = Mail.zone i b v a := by cases i <;> rfl

theorem cost : seat i b v a = {x | capped (Palace.cost i (b.atlas v) x) a} := by
  cases i <;> rfl

theorem mono {a'} (le : a ≤ a') : seat i b v a ⊆ seat i b v a' :=
  fun _ h => capped.mono h le

theorem address {o} (h : Mail.Address b o) (ha : a ∈ Set.Icc (-10) 7) :
    seat i b v a = seat i (Mail.special i o) v a := by
  rw [mail,mail,h.match_zone _ _ ha]

end seat

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] [Grain] [Peaks] [Facia] [Relay.Press]

/-- Conditions even for a single year. -/
structure Plays (b : Brochure) : Prop where
  frame : Wallet.FrameSafe b
  shore (v : K) : Wallet.Shore b v
  patrol (v : K) : Wallet.Patrol ⟨b,b,false,Calendar.dw⟩ v

/-- Consecutive years, including retreat and doubled protection. -/
structure PlaysOn (b b' : Brochure) : Prop where
  play : Plays b
  successor : Plays b'
  patrol (v : K) : Wallet.Patrol ⟨b,b',true,Calendar.dw⟩ v

section
variable [Rider] [Keel] [Meridian] [Lock]

theorem plays {p : Province} (hp : p.OK) {s : Stagebill} (h : s.OK p) : Plays s.b :=
  ⟨Lock.frame hp h, (Meridian.sealed hp h.solo).shore, (Meridian.sealed hp h.solo).patrol⟩

theorem playsOn {p : Province} (hp : p.OK) {e : Ensemble} (h : e.OK p) (he : e.pair) :
    PlaysOn e.y.b e.z.b :=
  ⟨plays hp h.y, plays hp h.z, he ▸ (Meridian.sealed hp h).patrol⟩

end

omit [Aperture] [Vista] [Bell] [AlmanacTables]

namespace Plays
variable (p : Plays b)
include p

theorem wide (ha : a ∈ Wallet.bids) :
    Avg.Wide (b.slip.x * c 92) (seat i b v a) := by
  have r : a ∈ Set.Icc (-17.6) 17.6 :=
    ⟨le_trans (by norm_num) ha.1, ha.2.trans (by norm_num)⟩
  intro x hx y h
  exact ((p.frame.width.panel (x := (v,x)) (y := (v,y))
    (.inr ⟨rfl,(mem_disc.mp h).price⟩) _).cap r).mp hx

theorem depth (ha : a ≤ 10) (hx : x ∈ seat i b v a) :
    b.hall.d ^ s 630 < b.hall.level x :=
  (p.shore _).high _ (seat.mono ha hx)

theorem upper (ha : a ≤ 10) (hx : x ∈ seat true b v a) :
    0.113 ≤ b.hall.R x :=
  ((p.shore _).wide ((p.shore _).nest (by norm_num [Wallet.bids]) (seat.mono ha hx))).1

theorem apart (ha : a ≤ 10) :
    Disjoint (seat i b v a) (seat (!i) b v a) := by
  refine Disjoint.mono (seat.mono ha) (seat.mono ha) ?_
  cases i
  · exact (p.shore _).apart.symm
  · exact (p.shore _).apart

theorem split (ha : a ∈ Wallet.bids) :
    (∃ i, x ∈ seat i b v a) ↔ x ∈ Wallet.lee b v 9 a := by
  rw [← (p.shore _).split ha]
  simp only [Bool.exists_bool]
  exact or_comm

theorem secure (ha : a ∈ Wallet.bids) (j) :
    Wallet.secure b v j (seat i b v a) :=
  ((p.patrol _).zone ha (panel i) j (fun h => (panel_ne_wide i h).elim)).secure false

theorem expires (j) :
    Wallet.expires b v j (seat i b v (-8.1)) := by
  intro x hx
  apply (p.patrol _).lee_exp (k := max 9 j.val) (by omega) j (le_max_right _ _)
  have h := (p.split (by norm_num [Wallet.bids])).mp ⟨i, hx⟩
  refine ⟨h.1, ?_⟩
  change capped ((Wallet.chart b _).through _ _) _
  rw [p.frame.big _ (le_max_left ..)]
  exact h.2

end Plays

namespace PlaysOn
variable {b' : Brochure} (p : PlaysOn b b')
include p

theorem secure (ha : a ∈ Wallet.bids) (j) :
    Wallet.secure b' v j (seat i b v a) :=
  ((p.patrol _).zone ha (panel i) j (fun h => (panel_ne_wide i h).elim)).secure true

theorem retreat (ha : a ≤ 10) :
    seat i b' v a ⊆ seat i b v (-9) :=
  (seat.mono ha).trans ((p.patrol _).promise rfl _ (panel_ne_wide i))

end PlaysOn

end

section
open ZoomCalc Stage Relay Silo

/-! ## Through both sectors -/

section

variable [Request] [Design] [Forecast] [Zoom] [Block] [Bell] [AlmanacTables]
variable [Desk] [Calendar] [Desk.Compact] [Forecast.Ready]

local notation "u" => Calendar.dw * (s 630)

private theorem ladder (m : Calendar.lane = .main) {i} (r : Calendar.Run i) :
    let q := (Calendar.slip i).dialPrices
    u < q.W ∧ u < 2 * q.δ ∧ u < q.a := by
  have h := (Calendar.slip i).refined (.inr (by
    simpa only [sub_add_cancel] using! Calendar.xw_next (i-1)))
  have t : u < (Calendar.slip i).dialPrices.χ := by
    rcases Calendar.dw_cases with e | ⟨e,k⟩
    · rw [e,zero_mul]
      exact h.χ_pos
    · have := Calendar.initial k
      refine lt_of_lt_of_le ?_ h.floor
      have p := Calendar.x_ge r
      rw [m,e] at p
      rw [e, show (Calendar.slip i).oldPage.v 245 = s 245 from Desk.menu_v_first _ (by decide)]
      dsimp only [Lane.startWt] at p
      price [p]
  dsimp only
  constructor
  · linarith only [t,h.χ_pos,h.χ_Δ,h.Δ_pi,h.pi_W]
  constructor
  · linarith only [t,h.χ_pos,h.χ_Δ,h.Δ_pi,h.pi_W,h.W_δ]
  · linarith only [t,h.χ_pos,h.χ_Δ,h.Δ_pi,h.pi_W,h.W_δ,h.δ_a]

theorem row_small (m : Calendar.lane = .main) {i} (r : Calendar.Run i)
    (k : D.Geo.Row) {A : K} (p : Price 0 A) :
    A * k.diam (Calendar.slip i).dial < Calendar.scale ^ s 630 := by
  have t := Calendar.stamp_scale.pow (s 630)
  suffices High (u) (k.diam (Calendar.slip i).dial) by
    apply lt_of_le_of_lt (le_abs_self _)
    have w := p.mul_high this
    rw [zero_add] at w
    exact (w.abs_lt t.low).trans_le (abs_of_pos t.pos).le
  have h := (Calendar.slip i).scale
  obtain ⟨h₁,h₂,h₃⟩ := ladder m r
  cases k
  · exact h.lipDiam.price.high h₃
  · exact h.Ldiam.price.high h₂
  · exact h.Odiam.price.high h₂
  · exact h.Hdiam.price.high h₁

end

variable [Request] [Design] [Forecast] [Zoom] [Block] [Bell] [AlmanacTables]
variable [Desk] [Calendar] [D.Geo.Widget]

/-- Beyond the annular footprints. -/
structure Beyond (b : Brochure) : Prop where
  main : b.hall.lane = .main
  high : 4 * b.slip.dial.Hdiam < b.hall.d ^ s 630
  through (j x) : b.hall.d ^ s 630 ≤ b.hall.level x →
    (D.Geo.Widget.flagsK b.print.hall b.print.year).through j x ≤ 0

theorem beyond_row [Desk.Compact] [Forecast.Ready] (m : Calendar.lane = .main)
    {i} (r : Calendar.Run i) {b : Brochure} (y : b.slip = Calendar.slip i)
    (d : b.hall.d = Calendar.scale) (main : b.hall.lane = .main)
    (f : D.Geo.Foam b.hall.ann b.slip.dial (D.Geo.Widget.flagsK b.print.hall b.print.year).sound) :
    Beyond b where
  main := main
  high := by rw [d,y]; exact row_small m r .high (Price.ofNat 4)
  through j x hx := by
    by_contra! h
    obtain ⟨k,hk⟩ := f.split (shell:=false) (j:=j) (X:=x) (t:=0)
      (by norm_num) (fun t ht => le_trans ((Reads.real _).le .zero (.of_forall ht.le)) h.le)
    have q := row_small m r k (A:=1.001) ((Price.ofNat 2).of_le (by norm_num) (by norm_num))
    rw [← d,← y] at q
    exact q.not_ge (hx.trans hk.upper)

variable [Loom] [Grain] [Peaks] [Press] [Facia]
variable {b : Brochure} {v : K} {x : KV 4} {i : Bool}

namespace Plays
omit [Bell] [AlmanacTables]
variable (p : Plays b)
include p

theorem counts (m : b.hall.lane = .main) :
    b.through 31 v x = max
      ((D.Geo.Widget.flagsK b.print.hall b.print.year).through 31 x)
      ((b.atlas v).through 9 x) := by
  unfold Brochure.through Ticket.through mergeScore
  rw [ite_eq_right (by decide), ite_eq_left m]
  exact congrArg (max _) (congrFun (p.frame.big _ (by decide)) _)

theorem covers (m : b.hall.lane = .main)
    (d : b.hall.d ^ s 630 ≤ b.hall.level x) (t : b.through 31 v x ≤ 0.96) :
    ∃ i, x ∈ seat i b v 4 := by
  rw [p.counts m] at t
  exact (p.split (by norm_num [Wallet.bids])).mpr ⟨d,fun _ hr =>
    (le_max_right _ _).trans (t.trans ((by norm_num : (0.96:K) ≤ 4).trans
      ((Reads.ofNat 4).le (.real _) (.of_forall hr.le))))⟩

omit [D.Geo.Widget] in
theorem retreat_cost (hx : x ∈ seat i b v (-8.1)) :
    (b.atlas v).through 9 x ≤ -7.5 := by
  have h := ((p.split (by norm_num [Wallet.bids])).mp ⟨i, hx⟩).2
  refine (h (-8) (by norm_num)).trans ?_
  rw [map_neg,map_ofNat]; norm_num

theorem reserved (g : Beyond b) (hx : x ∈ seat i b v (-8.1)) :
    b.through 31 v x ≤ 0.96 := by
  rw [p.counts g.main]
  exact max_le ((g.through _ _ (p.depth (by norm_num) hx).le).trans (by norm_num))
    ((p.retreat_cost hx).trans (by norm_num))

theorem quiet [T.Disk.Engine] (g : Beyond b) (hx : x ∈ seat i b v (-8.1)) :
    Passport.noRelay b v x := by
  refine ⟨(g.high.trans (p.depth (by norm_num) hx)).trans_le (le_abs_self _),
    ?_,fun j hj hr => ?_⟩
  · change (Wallet.chart b _).through 31 _ ≤ _
    rw [p.frame.big _ (by decide)]
    exact p.retreat_cost hx
  · have sec := (sector_relay (a := j)).mpr ⟨hr,g.main⟩
    intro ht
    apply p.expires j.rank hx
    refine ⟨_,j,(mem_cells_relay sec).mp hj,rfl, ?_⟩
    rw [Brochure.stave,Ticket.stave,sec] at ht
    exact ht

end Plays

end

/-! ## Era selectors -/

section
open ZoomCalc Stage Relay Silo Stage.Scenario

section
variable [Request] [Design] [Forecast] [Zoom]

abbrev leaf (i : Bool) (o : Office) := o.brochure (primary i)

theorem special_leaf (i : Bool) (o : Office) : Mail.special i o = leaf i o := by
  cases i <;> rfl

theorem seat_pin [Loom] (i : Bool) (o : Office) (v : K) (a : ℝ) :
    seat i (leaf i (o.pin v)) v a = seat i (leaf i o) v a := by
  cases i <;> rfl

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Loom] [NomNow]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
attribute [local instance] Scenario.calendar
variable [Shade] [Grain] [Peaks] [Facia] [Press]

/-- In a step, at a current nomination already in place. -/
structure Front : Prop where
  main : lane = .main
  plays : Plays current
  post : Mail.Ready current nowOffice Shade.marker

variable {i : Bool} {v : K} {x : KV 4} {a : ℝ}

namespace Front
variable (f : Front)
include f

theorem address (ha : a ∈ Set.Icc (-10) 7) :
    seat i current v a = seat i (leaf i nowOffice) v a := by
  rw [← special_leaf]; exact seat.address f.post.toAddress ha

theorem nom (ha : a ≤ 7) :
    Set.EqOn (current.nom v) ((leaf i nowOffice).nom v) (seat i current v a) := by
  rw [← special_leaf]
  exact (f.post.nom _ _).mono ((seat.mono ha).trans seat.mail.le)

theorem selected (h : mask i x ≠ 0) (v : K) :
    x ∈ seat i current v 6 := by
  rw [seat.mail]
  exact not_not.mp fun hn => h (f.post.zero hn)

theorem charted (v : K) (h : mask i x ≠ 0) :
    x ∈ seat i (leaf i nowOffice) v 7 := by
  rw [← f.address (by norm_num)]
  exact seat.mono (by norm_num) (f.selected h _)

theorem full (h : x ∈ seat i current v 4) : Full i x := by
  refine ⟨f.post.one (seat.mail ▸ h), ?_⟩
  by_contra k
  exact Set.disjoint_left.mp (f.plays.apart (by norm_num)) (seat.mono (by norm_num) h) (f.selected k v)

theorem developed (h : x ∈ seat i (leaf i nowOffice) v 4) : Full i x :=
  f.full ((f.address (by norm_num)).ge h)

theorem rim (hx : topRange x) : mask true x ≠ 0 :=
  (f.full (i:=true) (v := 0) (seat.mono (a:=-10) (by norm_num) ((f.plays.shore _).above hx.1))).1 ▸ one_ne_zero

theorem lap (hx : lapRange x) : mask false x ≠ 0 :=
  (f.full (i:=false) (v := 0) (seat.mono (a:=-9) (by norm_num) ((f.plays.shore _).below
      (hx.imp And.right id)))).1 ▸ one_ne_zero

theorem off (x) (h : Wash.Protected hall x) : mask i x = 0 := by
  by_contra k
  exact (f.plays.depth (by norm_num) (f.selected k 0)).not_ge
    (h.resolve_left (not_not.mpr f.main))

theorem circle (x) (h : hall.R x ≤ 11/100) (θ : K) :
    mask i (AxK.rot θ x) = mask i x := f.post.rotate _ (h.trans (by norm_num)) _

theorem upper (h : mask true x ≠ 0) : 0.113 ≤ hall.R x :=
  f.plays.upper (by norm_num) (f.selected h 0)

end Front

variable [NomNext] [D.Geo.Widget]

/-- Through next year's nomination. -/
structure Back : Prop extends Front where
  trail : PlaysOn current ahead
  carry : Mail.Return current ahead nextOffice
  beyond : Beyond current

namespace Back
variable (b : Back)
include b

theorem positioned (h : x ∈ seat i (leaf i nextOffice) v 8) :
    x ∈ seat i current v (-9) := by
  refine b.trail.retreat (a := 8) (by norm_num) ?_
  rw [seat.mail,b.carry.match_zone _ _ (by norm_num),special_leaf,← seat.mail]
  exact h

theorem nom :
    Set.EqOn (ahead.nom v) ((leaf i nextOffice).nom v) (seat i current v 4) := by
  rw [← special_leaf,seat.mail]
  exact b.carry.nom _ _

end Back

end

section
open ZoomCalc Stage Relay Silo Stage.Scenario

variable [Request] [Design] [Forecast] [Zoom] [Desk] [Block] [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Loom] [Press]

abbrev pass [Calendar] (b d : Brochure) : Coupon :=
  ⟨b,d,true,Calendar.dw⟩

def Licensed [Calendar] (p : Province) (b d : Brochure) : Prop :=
  ∃ e : Ensemble, e.OK p ∧ e.coupon = pass b d

omit [Loom] [Press] in
theorem licensed [Calendar] {p : Province} {e : Ensemble}
    (h : e.OK p) (he : e.pair) : Licensed p e.y.b e.z.b :=
  ⟨e,h,by rw [Ensemble.coupon, pass, he]⟩

variable [Rider] [Silver]

section
variable [Calendar]

theorem reflect {p : Province} (hp : p.OK)
    {b d b' d' : Brochure} (hb : Licensed p b d) (hb' : Licensed p b' d')
    {v : K} {i : Bool}
    (h : Wallet.Silvering (pass b d) (pass b' d') v v (panel i) 4) :
    Wallet.reflectHere b b' v v (seat i b v 4) ∧
    Wallet.reflectHere d d' v v (seat i b v 4) := by
  obtain ⟨e, he, eq⟩ := hb
  obtain ⟨f, hf, eq'⟩ := hb'
  rw [← eq, ← eq'] at h
  have m := Silver.mirrors hp he hf h
  rw [eq,eq'] at m
  exact ⟨m.face false, m.face true⟩

theorem self_reflect {p : Province} (hp : p.OK) {s : Stagebill} (hs : s.OK p)
    (v : K) (i : Bool) {a} (ha : a ∈ Set.Icc (-9) 9) :
    Wallet.reflectHere s.b s.b v v (seat i s.b v a) :=
  (Silver.mirrors (v := v) (w := v) hp hs.solo hs.solo
    ⟨panel_ne_wide i,ha,rfl,rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩).face false

end

variable [Script] [Desk.Compact] [Scenario] [Cast] [Hand]
variable [T.Glide.Early] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Grain] [Peaks] [Facia] [Shade] [NomNow] [NomNext] [D.Geo.Widget]
attribute [local instance] Scenario.calendar

theorem Back.faces (b : Back) (hp : Province.actual.OK)
    (hb : Licensed Province.actual current ahead)
    {i : Bool} (l : Licensed Province.actual (leaf i nowOffice) (leaf i nextOffice))
    (v : K) :
    Wallet.reflectHere (leaf i nowOffice) current v v (seat i current v 4) ∧
    Wallet.reflectHere (leaf i nextOffice) ahead v v (seat i current v 4) := by
  rw [b.toFront.address (by norm_num)]
  exact reflect hp l hb (.symm
    { panel := panel_ne_wide i
      level := by norm_num
      match_ := b.toFront.address (by norm_num)
      pair := rfl
      ticket := by rintro (_|_) <;> rfl
      nom := by
        rintro (_|_)
        · exact b.toFront.nom (by norm_num)
        · exact b.nom
      graze := by cases i <;> rintro (_|_) h <;> first | rfl | cases h })

end

/-!
# Festival: Coordinating sweeps with exposure readings

Here we run the exposure calculations from an actual schedule at a
step (but can still abstract the parameters of the step). Given
the sweep facts including coupons, we derive readout calibration,
prices, hours, even axial symmetry of the cold lower reading. This
uses corresponding solver credentials; geometry inputs needed to
pass the actual checkpoint come later. Compare renewal in ADS
`rattach`.
-/

section

open Ultra ZoomCalc Marshal EE.Spot Raw Crew Radial Silo

variable [Request] [Design] [Forecast] [Zoom]

section
omit [Zoom] [Request] [Design] [Forecast]

def reserve (i : Bool) : Case := bif i then .wide else .slate

theorem primary_regular (i : Bool) : (primary i).Regular := by
  cases i <;> exact ⟨rfl,nofun⟩

theorem reserve_regular (i : Bool) : (reserve i).Regular := by
  cases i <;> exact ⟨rfl,nofun⟩

end

abbrev entryWidth (y : Year) := y.x * c 99.95

section
omit [Zoom]

theorem sweep_pos (y : Year) : 0 < y.sweepWidth := by eprice [y.pos]

theorem sweep_w (y : Year) : y.sweepWidth ≤ entryWidth y := by eprice [y.pos]

end
theorem regular_band {r : Roster} (h : r.Valid) : r.Band r.y.sweepWidth where
  lo := le_trans (mul_le_mul_of_nonneg_left h.toll.charge_max (by norm_num))
    (by eprice [r.y.pos])
  hi := by eprice [r.y.pos]

theorem regular_fee (r : Roster) : 10 * (r.y.sweepWidth + r.fee) ≤ entryWidth r.y := by
  eprice [r.y.pos]

/-- Health funds at the pivot suffice. -/
def Solvent (d : Docket) : Prop :=
  ∀ x, Healthy (d.patch d.pivot x)

variable [Block] [Relay.Press] [T.Disk.Engine] [D.Geo.Widget] [Inset]
variable [Pen.Press] [Pen.Chief]

theorem eligible [RawTheory] [Warden.LowTheory] {p : Packet} {k τ} {g : Sheet} {i}
    (h : p.License k τ) (healthy : Solvent (p.docket k))
    (stands : ((p.docket k).office i).Standing g)
    (charged : (p.docket k).Charged i)
    (thin : (p.docket k).Thin i p.y.year.sweepWidth)
    (width : UniformZ p.y.year.sweepWidth g) :
    (Booth.mk (p.docket k) i g).Eligible p.y.year.sweepWidth where
  ready := h.ready
  bedside := h.bedside
  charged := charged
  standing := stands
  healthy x := by
    apply (healthy x).transfer (h.bedside.patch stands |>.symm x)
    rw [Docket.patch_sub]
    exact ((h.bedside.alpha x).smul (stands.close x)).high (by eprice [((p.docket k).office i).y.pos])
  pos := sweep_pos _
  band := regular_band h.valid
  thin := thin
  width := by
    have le := le_trans h.valid.toll.charge_max (show _ ≤ (p.roster k).y.sweepWidth by
      eprice [(p.roster k).y.pos])
    exact (h.wall.mono' le).add ((h.alpha.mono' le).smul (width.sub (h.wall.mono' le)))

variable [Relay.Loom] [Relay.Facia] [Relay.Grain]

/-- Data for a sweep run. -/
structure Series where
  p : Packet
  dw : ℝ
  μ : K
  spin : K
  τ : K → K → Prop
  tank : Cloth K

namespace Series
open Sweep

variable (s : Series)

def score := concert s.p s.dw s.μ s.spin s.τ s.tank
abbrev y := s.p.y.year
abbrev hall := s.p.hall
abbrev sheet (i : Bool) := s.score.primary i
abbrev guard (i : Bool) := s.score.outerBed i
def first (i : Bool) : Booth := ⟨s.p.docket (primary i),0,s.sheet i⟩
def second (i : Bool) : Booth := ⟨s.p.docket (reserve i),0,s.guard i⟩
abbrev view (i : Bool) : Viewing := ⟨s.first i,s.second i⟩
abbrev offer (i : Bool) := (s.first i).offer
def shine (i : Bool) := Lantern.shine s.hall i (s.first i).roll (s.second i).roll
abbrev proposal (i : Bool) := s.score.use s.hall i (s.view i).lamps

theorem desk (i : Bool) : (s.first i).office = s.score.desk i := by cases i <;> rfl

theorem office (i : Bool) : (s.second i).office = s.score.reserve i := by cases i <;> rfl

theorem shift_hours (i : Bool) {u t} (h : s.τ u t) : shift u t ∈ s.score.hours i := by
  cases i
  · exact ⟨u,t,trivial,rfl⟩
  · exact ⟨u,t,h,rfl⟩

structure Live : Prop where
  good : s.score.Good
  play : Playbook s.p s.score
  license {k : Case} : k.Regular → s.p.License k s.τ
  solvent {k : Case} : k.Regular → Solvent (s.p.docket k)

namespace Live
variable [Sweep.Theory] {s}
variable (h : s.Live) (i : Bool)
include h

theorem invariant : Radial.invariant (s.score.hours i) (s.sheet i) :=
  ((results h.good).officer i).invariant

theorem guard_invariant : Radial.invariant (s.score.hours i) (s.guard i) :=
  ((results h.good).stocks h.good i).invariant

variable [Warden.LowTheory] [RawTheory]

theorem ordinary : Ordinary s.score i (s.first i) s.y.sweepWidth := by
  have st := (results h.good).officer i
  rw [← s.desk] at st
  exact ⟨eligible (h.license (primary_regular i)) (h.solvent (primary_regular i))
    st.stands (.zero _) (.zero _ _) st.width,rfl,s.desk i⟩

theorem first : (s.first i).Eligible s.y.sweepWidth := (h.ordinary i).eligible

theorem second : (s.second i).Eligible s.y.sweepWidth := by
  have st := (results h.good).stocks h.good i
  rw [← s.office] at st
  exact eligible (h.license (reserve_regular i)) (h.solvent (reserve_regular i))
    st.stands (.zero _) (.zero _ _) st.width

theorem valid : (s.view i).Valid s.score i s.y.sweepWidth s.y.sweepWidth := by
  refine ⟨h.ordinary i,h.second i,rfl,fun v => ⟨?_,?_⟩⟩
  · have a : (8.5:ℝ) ∈ Zones.levels := by norm_num [Zones.levels]
    have t : (0.2:ℝ) ∈ Zones.thresholds := by norm_num [Zones.thresholds]
    cases i
    · exact h.play.coldC v _ a _ t
    · exact h.play.coldB v _ a _ t
  · cases i <;> exact fun _ _ => ⟨rfl,.inr rfl⟩

end Live

/-! ## Joint time symmetry -/

def timing : Set Turn :=
  {g | ∃ u t, s.τ u t ∧ g = shift u t}

theorem timing_subset (i : Bool) : s.timing ⊆ s.score.hours i := by
  rintro _ ⟨u,t,h,rfl⟩
  exact s.shift_hours i h

omit [Block] [Relay.Press] [T.Disk.Engine] [D.Geo.Widget] [Inset]
  [Pen.Press] [Pen.Chief] [Relay.Loom] [Relay.Facia] [Relay.Grain] in
theorem rotation (k : Case) : Packet.Rotation k s.τ s.timing := by
  rintro _ ⟨u,t,h,rfl⟩
  refine Packet.Beats.time rfl (fun _ v => ?_)
  simpa [Palace.shift]

namespace Live
variable [Sweep.Theory] {s} (h : s.Live) (i : Bool)
include h

theorem rotary : (s.first i).Rotary s.timing :=
  ⟨(h.license (primary_regular i)).kicker.rotary (s.rotation _),
    fun _ hg => h.invariant i _ (s.timing_subset i hg)⟩

theorem rotary_guard : (s.second i).Rotary s.timing :=
  ⟨(h.license (reserve_regular i)).kicker.rotary (s.rotation _),
    fun _ hg => h.guard_invariant i _ (s.timing_subset i hg)⟩

variable [Warden.LowTheory] [RawTheory] [Marshal.Theory] {u t : K}

theorem hours (p : s.τ u t) :
    Lantern.Hours (s.first i).roll u t :=
  (h.first i).hours (h.rotary i) ⟨_,_,p,rfl⟩

theorem guard_hours (p : s.τ u t) :
    Lantern.Hours (s.second i).roll u t :=
  (h.second i).hours (h.rotary_guard i) ⟨_,_,p,rfl⟩

end Live

/-- Additional suitability for joining. -/
structure Venue (V : Cloth K) : Prop where
  mz : s.hall.mz = 1
  scale : 0 < s.hall.s
  small : s.hall.s ≤ 1
  low : Low (entryWidth s.y) s.hall.s
  X : s.p.y.X = mon (-s.p.y.x)
  toric (x) : AxK.ToricAt s.tank x
  strike {u t} : Ext.Round s.p.y.time.inherited s.p.y.time.slow u t → s.τ u t
  tank (x) : 0.38 ≤ |Hall.radius x - 3| → s.tank x = V x
  sun (v x) : 0.38 ≤ |Hall.radius x - 3| → s.p.sun v x = V x

omit [Block] [Relay.Press] [T.Disk.Engine] [D.Geo.Widget] [Inset] [Pen.Press] [Pen.Chief]
  [Relay.Loom] [Relay.Facia] [Relay.Grain] in
theorem Venue.grey [ElemTheory] {s : Series} {V} (r : s.Venue V) (i) :
    Shutter.Grey (entryWidth s.y) (Lantern.mask s.hall i) :=
  Lantern.mask_grey i ((sweep_pos s.y).le.trans (sweep_w _)) r.scale r.small r.low

namespace Live
variable [Sweep.Theory] [AxK.Theory] {s} {V : Cloth K}
variable (h : s.Live) (r : s.Venue V) (i : Bool)
include h r

theorem wage : Wash.Wage (entryWidth s.y) s.hall s.p.y V (slice (s.sheet i)) := by
  refine Wash.Wage.mono ((results h.good).wage r.mz r.X V ?_ ?_) (sweep_w _)
  · intro v x hx
    have m : 0.38 ≤ |Hall.radius x - 3| :=
      le_trans (by linarith only [hx,tiny s.p.y r.X]) (le_abs_self _)
    cases i
    · exact r.tank _ m
    · exact r.sun _ _ m
  · intro f inv u t p
    exact shift_bed (s.shift_hours i (r.strike p)) inv

omit [Sweep.Theory] in
theorem turns : (s.second false).Rotary (Set.range rotate) := by
  constructor
  · apply (h.license (reserve_regular false)).kicker.rotary
    rintro _ ⟨z,rfl⟩ v
    exact .inl ⟨0,z,⟨nofun,nofun⟩,rfl,(add_zero _).symm⟩
  · rintro _ ⟨z,rfl⟩ x
    change s.tank ((AxK.rotM z).mulVec x.2 + Pi.single 0 0) = _
    rw [AxK.rotM_mulVec, Pi.single_zero, add_zero]
    exact (r.toric x.2).axial z

variable [Warden.LowTheory] [RawTheory] [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]

theorem ready :
    Wash.Ready (entryWidth s.y) s.hall s.p.y (s.first i).light :=
  (h.first i).clear.ready (regular_fee (s.first i).d.toRoster) r.mz
    (fun _ _ p => h.hours i (r.strike p))

theorem guard_ready :
    Wash.Ready (entryWidth s.y) s.hall s.p.y (s.second i).light :=
  (h.second i).clear.ready (regular_fee (s.second i).d.toRoster) r.mz
    (fun _ _ p => h.guard_hours i (r.strike p))

theorem shine [ElemTheory] :
    Wash.Ready (entryWidth s.y) s.hall s.p.y (s.shine i) :=
  Lantern.shine_ready r.mz (r.grey i) (h.ready r i) (h.guard_ready r i)

theorem axial (v) {z} (hz : z ∈ Plate.slit) (lo : s.hall.R z.1 ≤ 0.112) :
    Plate.AxialAt (s.shine false v) z :=
  Lantern.lower_axial r.scale lo ((h.second false).clear.axial
    ((h.second false).axial (h.turns r) (fun _ => ⟨_,rfl⟩) v) hz)

end Live

/-! ## Working zones -/

abbrev today (i : Bool) : Brochure := leaf i s.p.now
abbrev scope := s.score.scope
abbrev fridge := s.score.fridge

theorem zone (i v a) :
    atSlice ((s.score.face i).zone a) v = seat i (s.today i) v a := by
  cases i <;> rfl

theorem place (i v) : s.scope i v = seat i (s.today i) v 8.5 := s.zone ..

theorem here {i v a} (ha : a ≤ 8.5) :
    seat i (s.today i) v a ⊆ s.scope i v :=
  (seat.mono ha).trans (s.place i v).ge

/-- Hot edges need not touch the axis strip or the top
strip respectively. -/
structure Temperate : Prop where
  above (x) : x ∈ s.score.c.face.hot 10 → 0.113 < s.hall.R x.2
  below (x) : x ∈ s.score.b.face.hot 10 → s.hall.R x.2 < 0.239

theorem Temperate.fits {s : Series} (h : s.Temperate) (i v) (x)
    (hx : x ∈ s.scope i v) (g : Lantern.strip s.hall i x) :
    x ∈ s.fridge i v := by
  refine ⟨hx, Zones.capped.mono (s:=0.10) ?_ (by norm_num)⟩
  by_contra hn
  have m : (v,x) ∈ (s.score.face i).hot 10 :=
    ⟨show x ∈ atSlice _ v from
      (s.zone i v 10).ge (seat.mono (by norm_num) ((s.place i v).le hx)), hn⟩
  cases i
  · exact (h.above _ m).not_ge g
  · exact (h.below _ m).not_ge g

/-! ## Archive image -/

section
variable [Warden.LowTheory] [RawTheory] [Sweep.Theory]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Brief] [Broadside] [Relay.Peaks]

structure Stamp (p : Hy Stage.Input) (t b : Hy Bus) : Prop where
  book (i) : Relay.Wallet.FrameSafe (s.today i)
  picture : s.p.Picture p t b
  prints : s.score.Prints 0 (Broadside.score p t b)
  link : s.p.y.toAlmanac.Link p.almanac
  X : s.p.y.X = mon (-s.p.y.x)

variable {s} {p : Hy Stage.Input} {t b : Hy Bus}
variable (h : s.Live) (a : s.Stamp p t b)
include h a
theorem Live.image (i) : Image (s.first i) i p t b ((s.today i).atlas 0) 0 := by
  let l : Hy (Relay.Ledger ℝ) :=
    bif i then Brief.hiLedger p t b else Brief.loLedger p t b
  have link : ((s.today i).ledger 0).Link l := by
    cases i
    · exact a.picture.lo
    · exact a.picture.hi
  refine (h.ordinary i).image h.good _ _ _ _ a.prints _ ?_ (a.picture.link (primary_regular i))
  suffices e : (fun [UIdx] => scorebook i p t b) =
      (fun [UIdx] => Relay.Loom.atlasRaw (s.today i).print l) from
    e.symm ▸ ((a.book i).link link).atlas
  funext _
  exact congrArg (Relay.Loom.atlasRaw · l) a.picture.print.symm

variable [Marshal.Theory] [Marshal.Display] [Foyer.FrameTheory] [Plate.ShellTheory]

theorem Live.price (i) : PriceList (s.offer i 0) (ask i p t b) :=
  (h.image a i).fee (h.first i) _ rfl a.link a.X

end

/-! ## Comparison horizontal in schedule -/

structure Meets (z : Series) (v : K) : Prop where
  hall : s.p.hall = z.p.hall
  wall : s.p.wall = z.p.wall
  meet : s.score.Meets z.score v
  pass : Passbook s.p z.p z.score v

variable {s} {z : Series} {v : K}

theorem Meets.link (m : s.Meets z v) (i) :
    (s.first i).Linkage (z.first i) (z.scope i v) (20*z.y.farPay)
      s.y.crewWin s.y.crewTax v v := by
  constructor
  · cases i
    · exact m.pass.C
    · exact m.pass.B
  · intro x hx
    refine ⟨?_,Or.inr (congrArg (fun f => f v x) m.wall)⟩
    cases i <;> exact congrArg (fun hall => ramp hall x) m.hall

variable [Sweep.Theory] [Warden.LowTheory] [RawTheory] [ElemTheory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]

structure Sound (s : Series) (V : Cloth K) : Prop extends s.Live, s.Venue V, s.Temperate

namespace Sound

variable {V : Cloth K} (g : s.Sound V)
include g

theorem canUse (i) (v) :
    s.score.CanUse s.hall i (s.view i).lamps v :=
  (g.valid i).canUse g.good g.scale (g.grey i) v (g.fits i v)

theorem price (i) (v) :
    Fare.Close (12*s.score.credit) (s.scope i v) (s.proposal i v) (s.offer i v) :=
  g.canUse i v

theorem carry (m : z.Meets s v) (h : z.Live) (i) :
    Fare.Close (12*s.y.farPay) (s.scope i v) (s.proposal i v) (z.offer i v) :=
  (g.valid i).carry (h.ordinary i) g.good h.good (g.canUse i v) m.meet (m.link i)

theorem advance (m : s.Meets z v) (h : z.Live) (i) :
    Fare.Close (12*z.y.farPay) (z.scope i v) (s.proposal i v) (z.offer i v) :=
  (g.valid i).advance (h.ordinary i) g.good h.good (g.canUse i v) m.meet (m.link i)

end Sound
end Series
end

/-! ## The actual runs -/

section
open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [T.Glide.Early] [RSky.Lamp]
variable [Harbor.Morn] [Harbor.Shed] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset] [Pen.Press] [Pen.Chief]
variable [Relay.Loom] [Relay.Grain] [Relay.Facia]
variable [Script] [Cast]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def run (p : Packet) (tank : Cloth K) : Series :=
  ⟨p, Calendar.dw, Harbor.scenario.slow, ground.a, Era.strike p.y.age, tank⟩

def introRun [NomNow] := run singlePacket twinMist
def fullRun [NomNow] [NomNext] [Station.NewStock] := run doublePacket newMist
def reprise [NomNext] [Station.NewStock] := run tomorrowPacket newMist

end

variable [Relay.Peaks] [NomNow] [Shade]

/-- The solo geometry, solver and archive compatibility. -/
class Preparation [Brief] [Sweep.Broadside] : Prop where
  front [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Front
  sound [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → introRun.Sound venue
  stamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (y).age ≠ 0 → introRun.Stamp point Cast.token Hand.old

variable [TrayBed] [TrayPlate]

/-- Exposure clearance at startup. -/
class Audition : Prop where
  clear [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (y).age = 0 → ∀ i v, Survives i v (introRun.offer i v)

/-- Entry findings from the single year. -/
structure Debut [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Prop extends Front, introRun.Sound venue where
  clear (i v) : Survives i v (introRun.offer i v)

class Opened : Prop where
  debut [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Debut
  tray [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Plate.Ready hall y TrayPlate.p

section

variable [Brief] [Sweep.Broadside] [Forecast.Ready] [Warden.Home] [Plate.Gallery]
variable [D.Tail.PBFeeds] [Plate.Portal] [Warden.Tray] [Room.Stamp]
variable [Warden.LowTheory] [RawTheory] [AxK.Theory] [Sweep.Theory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory] [Marshal.Display]
variable [exposures.Read]

theorem positive [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (f : Front)
    (h : introRun.Sound venue) (a : introRun.Stamp point Cast.token Hand.old)
    (pos : (y).age ≠ 0) (i v) :
    Survives i v (introRun.offer i v) := by
  obtain ⟨_,_,tag,image⟩ := Plate.Portal.tagged pos
  unfold Survives
  rw [Warden.Tray.const pos v,Plate.Portal.static pos v]
  apply overnight _ (h.first i) (h.rotary i)
  · refine ⟨v,0,?_,rfl⟩
    change Era.strike (y).age _ _
    rw [Era.strike, ite_eq_right pos]
    exact ⟨0,.zero,.inl (zero_mul _).symm⟩
  · refine arrives pos Plate.Portal.ready tag image (h.wage h.toVenue i)
      (h.ready h.toVenue i) (h.toLive.price a i) ?_ (exposures.get f.main pos i)
    intro x hx
    exact (h.image a i).inZone x (seat.cost.le (f.charted 0 hx))

theorem makeOpened [Preparation] [Audition] : Opened where
  tray := Plate.Portal.ready
  debut m := by
    have f := Preparation.front m
    have h := Preparation.sound m
    refine ⟨f,h,?_⟩
    by_cases p : (y).age = 0
    · exact Audition.clear m p
    · exact positive f h (Preparation.stamp m p) p

end

theorem makeListener [Opened] [AxK.Theory] [Sweep.Theory] [Harbor.Legacy]
    [Harbor.Stable] : Listener where
  listen m := by
    have d := Opened.debut m
    exact
      { upper := fun v => ⟨_,d.clear true _,fun x => (Sweep.results d.good).upper.close (v,x)⟩
        lower := fun v => ⟨_,d.clear false _,fun x => (Sweep.results d.good).lower.close (v,x)⟩
        rim := fun _ => d.rim
        lap := fun _ => d.lap
        beyond := beyond (Harbor.Stable.safe m) }

/-! ## Two years -/

variable [NomNext] [Station.NewStock]

/-- The paired run pays for readings to splice. -/
class Returns : Prop where
  back [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Back
  sound [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → fullRun.Sound venue
  meets [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → ∀ v, introRun.Meets fullRun v

variable [Warden.LowTheory] [RawTheory] [AxK.Theory] [Sweep.Theory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory] [ElemTheory]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def develop (p : fullRun.Sound venue) (d : Debut) (m : ∀ v, introRun.Meets fullRun v) (i) :
    Voice i where
  g v x := fullRun.sheet i (v,x)
  H := fullRun.shine i
  off := d.off
  circle := d.circle
  wage := p.wage p.toVenue i
  ready := p.shine p.toVenue i
  axial v u hu lo mask := by
    cases i
    · exact p.axial p.toVenue v hu (lo.trans (by norm_num))
    · exact absurd (le_trans (d.upper mask) lo) (by norm_num)
  clear v := by
    apply (d.clear i v).update Set.Subset.rfl
    refine (p.carry (m v) d.toLive i).mono ?_ ?_
    · change 4 * (y).year.farPay ≤ 12 * (y).year.farPay
      have := (Sweep.fees (y).year).pay_pos
      gcongr; norm_num
    · intro x hx
      exact fullRun.here (by norm_num) (d.charted v hx)

end

variable [Opened] [Returns]

@[instance_reducible] def makeDuet : Duet where
  tray := Opened.tray
  voice m := develop (Returns.sound m) (Opened.debut m) (Returns.meets m)

class Developed [Duet] : Prop where
  uses [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) (i v) :
    (Duet.voice m i).g v = (fullRun.proposal i v).g ∧
    (Duet.voice m i).H v = (fullRun.proposal i v).lamp

theorem makeDeveloped : letI := makeDuet; Developed := by
  let := makeDuet
  exact ⟨fun _ _ _ => ⟨rfl,rfl⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.makeOpened SmoothBranching.ADS.Ext.Room.Palace.makeListener
  SmoothBranching.ADS.Ext.Room.Palace.makeDuet SmoothBranching.ADS.Ext.Room.Palace.makeDeveloped

/-! ## Crossing to the new years -/

open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [T.Glide.Early] [RSky.Lamp]
variable [Harbor.Morn] [Harbor.Shed] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset] [Pen.Press] [Pen.Chief]
variable [Relay.Loom] [Relay.Grain] [Relay.Facia]
variable [Script] [Cast]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [NomNow] [NomNext] [Station.NewStock] [Relay.Peaks]

class Finale [Written] [Brief] [Sweep.Broadside] : Prop where
  live [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → reprise.Live
  meets [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → fullRun.Meets reprise 0
  stamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → reprise.Stamp point.next Hand.incoming Written.new

variable [OutBed] [OutPlate] [FarMark]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- The full proposal remains untouched in a retreat zone, tagged. -/
structure Retains : Prop where
  bed (i x) : x ∈ seat i current 0 (-9) →
    OutBed.g x = (fullRun.proposal i 0).g x
  lamp (i) (u : Plate.Pt K) : u ∈ Plate.band → u.1 ∈ seat i current 0 (-9) →
    Hall.radius u.1 ≤ 7 + 0.5 / (y).X →
    OutPlate.p.H u = (fullRun.proposal i 0).lamp u
  mark (i) (u : Plate.Pt K) : u ∈ Plate.band → u.1 ∈ seat i current 0 (-9) → FarMark.far u = 0

variable [Shade] [Returns] [Written] [Brief] [Sweep.Broadside] [Finale]
variable [Warden.LowTheory] [RawTheory] [Sweep.Theory] [ElemTheory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Forecast.Ready]

local notation "z" => Calendar.slip 1
omit [Forecast.Ready] in
theorem Retains.leave (r : Retains) (m : lane = .main) (i) :
    Fare.Leave z (seat i (reprise.today i) 0 8)
      (Fare.enter OutBed.g OutPlate.p FarMark.far) (reprise.offer i 0) := by
  have retreat : seat i (reprise.today i) 0 8 ⊆ seat i current 0 (-9) := by
    suffices e : seat i (reprise.today i) 0 8 = seat i (leaf i nextOffice) 0 8 from
      fun _ hx => (Returns.back m).positioned (e.le hx)
    exact seat_pin i nextOffice 0 8
  refine Fare.Leave.attach
    (((Returns.sound m).advance (Finale.meets m) (Finale.live m) i).mono ?_
      (reprise.here (by norm_num)))
    (fun _ hx => r.bed _ _ (retreat hx))
    (fun _ hu hx hr => r.lamp _ _ hu (retreat hx) (hr.trans taper_gap))
    (fun _ hu hx => r.mark _ _ hu (retreat hx))
  change 6 * (z).year.farPay ≤ 12 * (z).year.farPay
  have := (Sweep.fees (z).year).pay_pos
  gcongr; norm_num

variable [Warden.Home] [Plate.Gallery] [Marshal.Display]

theorem egress (kept : lane = .main → Retains) {sky}
    (bed : Models OutBed.g (Warden.Home.bed point.next Written.new))
    (image : Plate.Image (date point.next) Written.new OutPlate.p FarMark.far sky) :
    Ev (exposures point.next Hand.incoming Written.new) := by
  refine exposures.suffices (fun m i =>
    departs bed image ((Finale.live m).price (Finale.stamp m) i) ?_ ((kept m).leave m i))
  rw [seat.cost]
  exact ((Finale.live m).image (Finale.stamp m) i).covers

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
