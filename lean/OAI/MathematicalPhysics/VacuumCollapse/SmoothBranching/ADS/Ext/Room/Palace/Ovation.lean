module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSpliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Festival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Etiquette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Iris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeSunray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Morning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Polish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Released
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Peter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Invitation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Carrying renewal earnings and optics through the step

ADS `rattach`, `roptic`. Here:

* Vaulting: splice earnings in the annual program;
* Parterre: optical openness through upper aperture of renewal;
* Ovation: verifying end-of-step exposure checkpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Vaulting: Splice earnings in the annual program

ADS renewal of compact equations. The two-year splice is only useful
if the earnings are valid for the **actual mixed call**. This includes
the coat being used (at first it already carries the polar reservation's
solution); the fast program is lite, and there is also a guest.

Use horizontal erasure for a pair of stands on the wide renewal zones
and compare locally accurate fields, including energies. This gives a
year of advance: even where the intervening activation might not help.
-/

section

open Ultra ZoomCalc Stage Silo

/-! ## Even with a guest -/

section
variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory]
variable [Zoom]
variable {b : Bundle} {ν : K → K} {e : Spacing K} {U : Set (KV 4)}

theorem remote_guest [D.G.Head.Flute] [D.G.Company] [D.G.Broker]
    (q : b.Quote ν e b.mile.z) (d : Disjoint U b.issue.area)
    (wide : Avg.Wide b.year.B0 U) :
    Ignore b U (extra b) := by
  unfold extra
  split
  next h =>
    have yes : b.plan.visits := by rw [Call.plan,h]; rfl
    have prices : b.issue.PriceList := by
      obtain ⟨_,_,_,p⟩ := q.practice
      exact (p.credible yes).priceList

    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    refine .gated (prices.firm ?_ ?_ (D.Scope.Room.mono wide ?_) ?_)
      (prices.above _ _ d _)
    · refine b.issue.fee_le.trans ?_
      change b.year.f ≤ b.mile.z.x * c 191
      rw [show b.mile.z.x = b.year.f from (q.dossier.long yes).2]
      eprice [b.year.pos]
    · obtain ⟨_,h⟩ := q.dossier.ready
      exact h.lambda.ofK
    · eprice [b.year.pos]
    · intro x y m hx
      exact (Set.disjoint_left.mp d hx (b.issue.move_area m)).elim
  next => simp [Ignore]

end

variable [Request] [Design] [Forecast]

theorem stop_le (z : Year) (j) : z.stop j ≤ z.farPay := by
  unfold Year.stop
  split <;> eprice [z.pos,j.isLt]

/-! ## In the current step -/

open Relay Stage.Scenario

variable [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [T.Glide.Early] [RSky.Lamp]
variable [Harbor.Morn] [Harbor.Shed] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Loom] [Grain] [Facia] [Peaks]
variable [Script] [Cast] [NomNow] [NomNext]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Licenses at this splice, with weather and both geometries
(annual and synthetic). -/
class Admission [Rider] : Prop where
  home [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    Province.actual.OK ∧ Globe current ∧ Globe ahead
  actual [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    Licensed Province.actual current ahead
  auxiliary [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    ∀ i, Licensed Province.actual (leaf i nowOffice) (leaf i nextOffice)
  now [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    ∀ v, UniformZ (y).year.B0 (current.nom v)
  after [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    ∀ v, UniformZ (y).year.B0 (ahead.nom v)

variable [TrayCoat]

/-- On each exposure a coating projecting to zero through annual
relay cells. -/
class Vacancy : Prop where
  silent [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    ∀ i v a, Relays a →
      Silent (Pen.Print.staff current.slip.page) (TrayCoat.f v a) (blocking i v)

variable [Inset] [Pen.Press] [Pen.Chief] [Shade] [Station.NewStock]
variable [TrayBed] [TrayPlate] [MixBed] [MixPlate] [Duet]
variable [Returns] [Developed] [Mosaic]

section Step
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable (m : lane = .main)

abbrev tandemRun (i) := runOf i (fullRun.sheet i) TrayCoat.f MixBed.g

include m

omit [TrayCoat] in
theorem mix_bed (i v) :
    Set.EqOn (fun x => fullRun.sheet i (v,x)) (MixBed.g v) (blocking i v) :=
  fun x hx => (((Mosaic.display m).bed _ _ _ ((Returns.back m).full hx)).trans
    (congrFun (Developed.uses m i v).1 x)).symm

section
variable [Rider] [Keel] [Meridian] [Lock] [Silver] [Admission] [Vacancy]

theorem actual_pair (i v) :
    (tandemRun i).Paired v (blocking i v) := by
  obtain ⟨p,g,d⟩ := Admission.home m
  have deep : ∀ x ∈ blocking i v, Gulf.collar current ≤ current.hall.level x :=
    fun _ hx => ((Returns.back m).plays.depth (by norm_num) hx).le
  exact (Returns.back m).for_pair p Calendar.stamp_scale.pos (Admission.actual m)
    (Admission.auxiliary m i) (g.remote deep _) (d.remote deep _)
    ((Returns.sound m).license (primary_regular i)).ready
    (mix_bed m i v) (Vacancy.silent m i v)

end

section
variable [ListOK] [Rider] [Keel] [Meridian] [Lock] [Silver] [Admission] [Vacancy]
variable [Stave.Theory] [CouponTheory] [Rotate.GlassTheory]
variable [D.E.Size] [D.G.Maker] [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory]
variable [D.G.Head.Flute] [D.G.Company] [D.G.Broker]
variable [TwoTable] [Bowl.MixTab]

theorem actual_tandem (i v) :
    Tandem Bowl.mixBundle (fullRun.first i) v (blocking i v) ∧
    Tandem.Accounts Bowl.mixBundle (fullRun.first i).d.cells v (blocking i v) := by
  have pair := actual_pair m i v
  suffices t : Tandem.Accounts Bowl.mixBundle (fullRun.first i).d.cells v (blocking i v)
    from ⟨pair.tandem t,t⟩
  have form : Bowl.mixBundle.Form id current ahead :=
    ⟨.inl rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  refine accounts Bowl.MixTab.ready Bowl.MixTab.offer
    (TwoTable.duo (cut_form form) rfl (cut_ready Bowl.MixTab.ready pair.sub))
    (mapped form (Admission.now m) (Admission.after m))
    (remote_guest Bowl.MixTab.offer ?_ pair.wide)
  exact (Admission.home m).2.1.separates
    (fun _ hx => ((Returns.back m).plays.depth (by norm_num) hx).le)

end

variable [Sweep.Theory] [Warden.LowTheory] [RawTheory] [ElemTheory] [Crew.Theory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]

omit [TrayCoat] in
theorem paid_at {i v x} (hx : x ∈ blocking i v) (f : hall.floor x ≤ 0.2)
    (o : (fullRun.first i).Open v x) (j) :
    Lantern.Paid ((z).year.stop j) ((fullRun.first i).movie v) (MixPlate.p v).H x ∧
      (z).year.stop j ≤ (y).year.crewCut := by
  have b := Returns.back m
  have full := b.full hx
  have here : x ∈ fullRun.scope i v :=
    fullRun.here (by norm_num) ((b.address (by norm_num)).le hx)
  have t := Returns.sound m
  have pos := (Sweep.fees (z).year).pay_pos
  have le (q : ℝ) (hq : 1 ≤ q) : (z).year.stop j ≤ q * fullRun.score.credit := by
    refine (stop_le _ _).trans ?_
    change _ ≤ q * (1000 * (z).year.farPay)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left pos.le (by linarith only [hq])
  refine ⟨⟨?_,?_⟩,(le _ (by norm_num)).trans t.good.budget.covers⟩
  · have earned := (Sweep.results t.good).solved i
    rw [← fullRun.desk] at earned
    exact o.earn ((earned.residual _ ⟨here,f⟩).mono (le _ (by norm_num)))
  · intro ξ hz
    have posY : 0 < (y).X := mon_pos _
    have bound : Hall.radius x ≤ 7 + 0.5 / (y).X := by
      linarith only [(abs_le.mp (floor_radius f)).2,show 0 ≤ 0.5 / (y).X from by positivity]

    rw [(Mosaic.display m).lamp i _ _ full (Plate.band_subset_slit hz) bound,
      (Developed.uses m i v).2]
    exact ((t.price i v).lamp (x,ξ) hz here).mono (le _ (by norm_num))

end Step

variable [ListOK] [Rider] [Keel] [Meridian] [Lock] [Silver] [Admission] [Vacancy]
variable [Stave.Theory] [CouponTheory] [Rotate.GlassTheory]
variable [D.E.Size] [D.G.Maker] [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory]
variable [D.G.Head.Flute] [D.G.Company] [D.G.Broker]
variable [TwoTable] [Bowl.MixTab]
variable [Sweep.Theory] [Warden.LowTheory] [RawTheory] [ElemTheory] [Crew.Theory]
variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Invoice.Guarantee] [Plate.Theory] [D.Tail.CapeHands] [Room.Far] [Plate.Loom]

theorem spliced : Spliced where
  far := by
    intro _ _ _ _ _ v j x scan quiet _ far
    change Bowl.Far _ _ at far
    have m : lane = .main := far.1
    have b := Returns.back m
    obtain ⟨i,hx⟩ := b.plays.covers b.main far.2 quiet
    obtain ⟨t,a⟩ := actual_tandem m i v
    obtain ⟨p,q⟩ := paid_at m hx (floor_scan m y rfl (by norm_num) scan)
      (Booth.open_of_wide t.wide t.openAt hx) j
    exact t.fits ((Returns.sound m).first i) a hx (Plate.Loom.clad.works.valid _)
      (fun ξ ne => (Mosaic.display m).quiet i v (x,ξ) (b.full hx) ne) q p _ _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Palace.spliced

/-!
# Parterre: Reading through the upper aperture

On probes near the equatorial marker, the wide wave docket admits
varying position, momentum, even spectator on the probes —
using geometry of the staves, the glass direction test and
the sweep solution in weather. We use this curved test to get
the optical openness in ADS `roptic`.
-/

section

open Ultra ZoomCalc Silo Relay Zones Marshal Crown RSky Sweep

private theorem four : (4:ℝ) ∈ levels := by norm_num [levels]
private theorem two : (0.2:ℝ) ∈ thresholds := by norm_num [thresholds]
private theorem end_wide (b) : span b ∈ levels := by cases b <;> norm_num [span, levels]
private theorem end_le (b) : (4:ℝ) ≤ span b := by cases b <;> norm_num [span]
variable [Request] [Design] [Forecast] [Block]
variable [Press] [ListOK] [T.Disk.Engine]

theorem wide_selection {pair} {j : Stand} {a : Year.Cell} (ha : a ∈ Case.wide.selection pair j) :
    Relays a ∧ (a.rank = 6 ∨ a.rank = 8) := by
  have cell : a ∈ Case.wide.cells := by
    cases j
    · cases pair
      · exact (Finset.notMem_empty _ ha).elim
      · exact ha
    · exact ha
  obtain ⟨p,q,_⟩ := Case.mem_cells.mp cell
  simp only [Case.hasRank,Bool.or_eq_true,beq_iff_eq] at q
  exact ⟨relays_of_main p (by rcases q with q|q <;> rw [q] <;> decide),q⟩

variable [Zoom] [D.Geo.Widget] [Inset]
namespace Series

variable (s : Series)

abbrev coupon : Relay.Coupon :=
  ⟨s.p.now.hi,s.p.next.hi,s.p.pair,s.dw⟩

abbrev day (j : Stand) := s.p.brochure .wide j

abbrev deck := s.p.docket .wide

omit [Block] [Press] [ListOK] [T.Disk.Engine] [D.Geo.Widget] [Inset] in
theorem exists_day (j : Stand) : ∃ d, s.coupon.day d = s.day j := by
  cases j
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem glass {j : Stand} {a} (ha : a ∈ s.deck.cells j) (m : (s.day j).hall.lane = .main) (v) :
    let b := s.day j
    s.deck.glass j a v = Pen.Glass.make (b.slip.leaflet.tau a) (b.nom v)
      (Press.staveK b.print (b.ledger v) .full a)
      (Press.bandK b.print (b.ledger v) .full a) := by
  have rel := (wide_selection ha).1
  dsimp only
  exact congr (congrArg (Pen.Glass.make ((s.day j).slip.leaflet.tau a) ((s.day j).nom v))
     (rel.stave (q:=.full) (v:=v) m)) (rel.band (q:=.full) (v:=v) m)

variable [Loom] [Facia] [Grain]
abbrev aperture := s.coupon.face s.μ .wide
abbrev wind : Weather := ⟨fun _ => s.aperture.probes 4⟩

structure Equator : Prop where
  main (j) : (s.day j).hall.lane = .main
  goes : s.coupon.Goes s.μ
  shines : s.coupon.Shines s.μ .wide
  windy : s.deck.Windy s.wind
  unpatch : ∀ a ∈ s.aperture.probes 4, ∀ t ∈ delta, s.deck.alpha (a t) = 1

namespace Equator
variable {s} (h : s.Equator)
include h

theorem glides [Pen.Glass.Theory] {a} (ha : a ∈ s.aperture.probes 4)
    (roost : ∀ t ∈ delta, a t ∈ s.aperture.roost)
    (p : K → KV 4) (arc : Arc p)
    (through : ∀ t ∈ delta, ExactPrice 0 (p t) ∧ Iris.Cone (a t).2 (p t)) :
    s.deck.Glides a p := by
  intro j i hi n
  obtain ⟨r,k⟩ := wide_selection hi
  obtain ⟨d,e⟩ := s.exists_day j
  have wk := h.goes a ha roost p arc through d i r k
  rw [e] at wk
  simp only [s.glass hi (h.main j)]
  exact wk.mono fun _ t => Pen.Glass.Theory.probe t n

abbrev shadow (s : Series) (v) := Sweep.atSlice (s.aperture.cold 4 0.2) v

theorem dead (v) (j : Stand) (a) (ha : a ∈ s.deck.cells j) :
    Dead (s.deck.stave j a v) (shadow s v) := by
  obtain ⟨r,k⟩ := wide_selection ha
  obtain ⟨d,e⟩ := s.exists_day j
  apply r.dead (q:=.full) (h.main j)
  rw [← e]
  exact h.shines.expires d v k _ four _ two

variable [Pen.Press] [Pen.Chief] (l : s.Live)
include l

theorem clearing [FaceTheory] [Stave.Theory] [CouponTheory] {v x}
    (hx : (v,x) ∈ s.aperture.cold 4 0.2) :
    Iris.Clearing s.deck v x := by
  have w : Avg.Wide s.deck.top (shadow s v) := by
    intro u hu z hz
    have le : Wage.Wx s.p.y ≤ s.p.y.year.B0 := by eprice [s.p.y.year.pos]
    exact (FaceTheory.valid h.shines.ok _ four).coldDisc _ two _ hu
      (slice_disc (disc_anti le hz) v)
  have r := (l.license (reserve_regular true)).ready
  exact ⟨_,hx,w,fun j a ha => r.black ha w (h.dead v j a ha)⟩

variable [Sweep.Theory]

omit [ListOK] h in
theorem vacant {v x} (hx : (v,x) ∈ s.aperture.cold 4 0.2) :
    (s.second true).g (v,x) = s.score.sun (v,x) := by
  exact (results l.good).staysA
    ⟨capped.mono hx.1 (end_le _),capped.mono hx.2 (by norm_num)⟩

omit [ListOK] in
theorem onProbe : On (s.wind.probes 0) (s.second true).g :=
  fun a ha => (results l.good).wide.probe a
    (Face.probes_mono h.shines.ok four (end_wide _) (end_le _) ha)

theorem wind [Marshal.Theory] [Pen.Glass.Theory] [Warden.LowTheory] [RawTheory]
    {a} (ha : a ∈ s.aperture.probes 4)
    (roost : ∀ t ∈ delta, a t ∈ s.aperture.roost) :
    Iris.Wind (s.second true) a where
  probe := h.onProbe l _ ha
  breeze := by
    have shell : s.deck.Sheltered (s.wind.probes 0) :=
      fun _ g => .inl (h.unpatch _ g)
    exact ⟨_,ha,(l.second true).paid.breeze h.windy (.zero _ _) (shell.patch (h.onProbe l))⟩
  glides := h.glides ha roost

end Equator
end Series
end

section

open Ultra ZoomCalc Stage Silo Stage.Scenario Relay Harbor RSky AxK

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

/-- The far region is beyond spill. -/
class Cliff : Prop where
  depth [Zoom] [Desk] [Desk.Compact] [Scenario] (x : KV 4) : lane = .main →
    0.088 ≤ hall.R x → hall.d ^ s 630 < hall.level x

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

omit [Bell] [AlmanacTables] in
theorem spills [Cliff] (m : lane = .main) : Spill :=
  fun x hx => sep.trans (Cliff.depth x m ((by norm_num : (0.088:K) ≤ 0.091).trans hx.1)).le

omit [Bell] [AlmanacTables] in
theorem over [Cliff] (m : lane = .main) {x : KV 4} (hx : 0.2395 ≤ hall.R x) :
    Room.ramp hall x = 1 := by
  have p : 0 < hall.d := Calendar.stamp_scale.pos
  apply Room.ramp.outer p
  exact (mul_le_of_le_one_left (pow_pos p _).le (by norm_num)).trans
    (Cliff.depth _ m ((by norm_num : (0.088:K) ≤ 0.2395).trans hx)).le

end

variable [T.Glide.Early] [Lamp] [Morn] [Shed] [Cast]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond] [Station.NewStock]
variable [NomNow] [NomNext]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Loom] [Grain] [Facia]

local notation "voucher" => (Series.coupon fullRun)

variable [Rider]

/-- Credentials for the top calculation. -/
structure Summit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Prop where
  main : lane = .main
  province : Province.actual.OK
  annual : ∃ f : Stagebill, f.OK Province.actual ∧ f.b = current
  cash : fullRun.p.Cash .wide 0 Province.actual fullRun.τ
  upper : (voucher).Upper Calendar.slow
  windy : fullRun.deck.Windy fullRun.wind
  unpatch : ∀ a ∈ fullRun.wind.probes 0, ∀ t ∈ delta, fullRun.deck.alpha (a t) = 1

class Ascent : Prop where
  summit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Summit

namespace Summit
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

omit [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Loom] [Grain] [Facia] [Rider] in
theorem strike {t} (ht : scenario.Time t) : fullRun.τ 0 t := by
  change Era.strike _ _ _
  simpa [Era.strike]

variable (h : Summit)
include h

theorem tick {t} (ht : scenario.Time t) (j v) : Wallet.Tick (fullRun.day j) v v t := by
  have h₁ := h.cash.nom_time rfl j _ _ (strike ht) v
  have h₂ := h.cash.graze_time rfl j _ _ (strike ht) v
  rw [add_zero] at h₁ h₂
  exact ⟨h₁,fun u r φ => (h₂ u r φ).1,fun u r φ => (h₂ u r φ).2.1,
    fun u φ => (h₂ u 0 φ).2.2⟩

theorem tolls : (voucher).tolls (Vane.tick scenario y) :=
  fun _ hj v => h.tick (Iris.tick hj) .ahead v

theorem equator [Keel] [Range] [SunGlass] : fullRun.Equator where
  main j := by cases j <;> exact h.main
  goes := by
    rw [show (voucher) = (fullRun.p.ensemble .wide 0).coupon from rfl,
      show fullRun.μ = Calendar.slow from rfl]
    exact SunGlass.goes h.province h.cash.ensemble h.upper rfl
  shines := (Range.high h.province h.cash.ensemble h.upper).wide
  windy := h.windy
  unpatch := h.unpatch

theorem sunray [Sunray] : ∃ b,
    (voucher).Points scenario.slow (Vane.tick scenario y) b ∧
    (voucher).Leads scenario.slow b ∧
    (voucher).Reroutes Province.actual b :=
  Sunray.leads h.province h.cash.ensemble h.upper rfl _ h.tolls

theorem launch [Cliff] [AxK.Theory] [Legacy] [Stable] {b}
    (p : (voucher).Points scenario.slow (Vane.tick scenario y) b) :
    b.Launches scenario y (Calendar.slip 1) where
  hub v := by
    rw [p.hub]
    change (if lane = .main then _ else _) = _
    rw [ite_eq_left h.main]
    rfl
  d := p.d
  dw := p.dw.trans Iris.scenario_dw.symm
  μ := p.mu
  τ := p.period
  now := p.now
  next := p.next
  quality := p.quality
  rule := Iris.rule p.d p.rule
    (fun v x high => by
      change inkpatch hall _ (sun v) x = _
      rw [inkpatch,over h.main high,one_smul,add_sub_cancel])
    (Stable.safe h.main)

variable [Peaks] [Pen.Press] [Pen.Chief] [Shade] [Returns]

theorem awash {b} (r : (voucher).Reroutes Province.actual b)
    (v z) (a : b.Awash v z) :
    0.96 < current.through 31 v (Iris.world z) := by
  obtain ⟨f,ok,e⟩ := h.annual
  have w := Returns.back h.main
  rw [w.plays.counts h.main]
  refine lt_of_lt_of_le ?_ (le_max_right ..)
  rw [← e]
  apply r f ok _ v z a
  intro v'
  rw [e]
  exact (w.toFront.address (i:=true) (by norm_num)).le

theorem green [Lock] {v x}
    (seatX : x ∈ seat true (voucher).y v 4)
    (t) (ht : scenario.Time t) :
    Full true (shiftT t x) := by
  have f : Wallet.FrameSafe (voucher).y := Lock.frame h.province h.cash.ensemble.y
  apply (Returns.back h.main).developed (v:=v)
  change Zones.capped ((Wallet.chart (voucher).y v).hi _) _
  rw [(f.echo (h.tick ht .now v) x).hi]
  exact seatX

variable [Lock] [Sweep.Theory] [Marshal.Theory] [AxK.Theory]
variable [Foyer.FrameTheory] [Plate.ShellTheory] [Warden.LowTheory] [RawTheory]
variable [TrayBed] [TrayPlate] [MixBed] [MixPlate] [Duet] [Mosaic] [Developed]

theorem see {v x} (seatX : x ∈ seat true (voucher).y v 4)
    (rad : hall.R x ∈ Set.Icc 0.2395 1.3) (t) (ht : scenario.Time t) (k) (hk : ExactPrice 0 k) :
    (MixPlate.p v).H (shiftT t x,k) = (fullRun.second true).light v (x,k) := by
  have s : 0 < hall.s := spin_small.1
  have r : hall.R (shiftT t x) ∈ Set.Icc 0.2395 1.3 := by
    rw [Hall.R,show Hall.radius (shiftT t x) = Hall.radius x from srad_shiftT t x]
    exact rad
  have lo : Hall.radius (shiftT t x) ≤ 7 + 0.5 / (y).X := by
    have hi := (div_le_iff₀ s).mp r.2
    have hi' : hall.s ≤ 1e-3 := spin_small.2
    apply le_add_of_le_of_nonneg _ (div_nonneg (by norm_num) (mon_pos _).le)
    linarith only [hi,hi']
  refine ((Mosaic.display h.main).lamp true v (shiftT t x,k) (h.green seatX t ht) hk.ne_zero lo).trans ?_
  refine (congrFun (Developed.uses h.main true v).2 _).trans ?_
  have l := (Returns.sound h.main).toLive
  refine (congrFun (show (fullRun.proposal true v).lamp = Lantern.shine hall true
    (fullRun.first true).roll (fullRun.second true).roll v from rfl) _).trans ?_
  refine (Lantern.upper_exact (z := (shiftT t x,k)) s r.1).trans ?_
  have e := ((l.second true).clear.hours (l.guard_hours true (strike ht))) v
    (z:=(x,k)) hk.ne_zero
  simpa [Plate.shift,← Wash.shift_eq] using e

variable [Cliff] [Legacy] [Stable] [Keel] [Range] [SunGlass]
variable [Pen.Glass.Theory] [Stave.Theory] [Zones.FaceTheory] [ListOK] [CouponTheory]

theorem portrait {b} (p : (voucher).Points scenario.slow (Vane.tick scenario y) b)
    (leads : (voucher).Leads scenario.slow b) :
    Iris.Portrait b (fullRun.second true) (fun v => (MixPlate.p v).H) where
  toLaunches := h.launch p
  main := h.main
  eligible := ⟨_, (Returns.sound h.main).second true⟩
  year := rfl
  close := (Sweep.results (Returns.sound h.main).good).wide.close
  see need :=
    let rad := Iris.needed_radius p.d need
    ⟨over h.main rad.1,h.see (leads.needed need).1.1 rad⟩
  vacant need := by
    have t := leads.safe need
    have l := (Returns.sound h.main).toLive
    exact ⟨Series.Equator.vacant l t, h.equator.clearing l t⟩
  wind f hf :=
    let t := leads.probes f hf
    h.equator.wind (Returns.sound h.main).toLive t.1 t.2

end Summit

variable [Peaks] [Pen.Press] [Pen.Chief] [Shade] [Returns] [Lock] [Sweep.Theory] [Marshal.Theory]
variable [AxK.Theory] [Foyer.FrameTheory] [Plate.ShellTheory] [Warden.LowTheory] [RawTheory]
variable [TrayBed] [TrayPlate] [MixBed] [MixPlate] [Duet] [Mosaic] [Developed]
variable [Cliff] [Legacy] [Stable] [Keel] [Range] [SunGlass]
variable [Pen.Glass.Theory] [Stave.Theory] [Zones.FaceTheory] [ListOK] [CouponTheory]
variable [CartTheory] [SunTheory] [KerrK.Theory] [GenericTheory] [ArcTheory] [Forecast.Ready]

theorem makeLight [Sunray] [Ascent] [Morning.Fires] : Light where
  gain m _ := gain m (spills m)
  broad m p := by
    obtain ⟨le,d,a⟩ := Morning.Fires.fuel m p
    exact a.broad (spills m) m le
  vane m := by
    have h := Ascent.summit m
    obtain ⟨b,p,q,r⟩ := h.sunray
    exact ⟨b,(h.portrait p q).clear,h.awash r⟩
  blank m v z hz _ lo _ q := by
    have b := Returns.back m
    obtain ⟨i,h⟩ := b.plays.covers m (Cliff.depth _ m lo).le q
    exact (Mosaic.display m).quiet i v z (b.full h) hz

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Palace.makeLight

/-!
# Ovation: Beyond renewal

On leaving the year, verifying the exposure checkpoint.
See ADS `rattach`, also `roptic`. We start with a paired sweep from
the step and end with a solo sweep for the following step. We've
reserved a zone for this maneuver, quiet throughout activation; on
the zone we need the small-change estimate between sweeps, not just
between fields on offer. We also retain a sharp optical marker.

Here we also verify the support and regularity of the marker, so
it is available for passing to real fields with sharp support.
-/

section

open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [T.Glide.Early] [RSky.Lamp]
variable [Harbor.Morn] [Harbor.Shed] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Relay.Loom] [Script] [Cast] [NomNow]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def Printed (f : Plate.Fn K) : Prop :=
  ∃ m : KV 4 → K, Shade.Fit ((y).x * c 92) (y).time.inherited m ∧
    (lane ≠ .main → ∀ x, m x = 1) ∧ (lane = .main → Mail.Shutter current m) ∧
    f = fun u => m u.1

theorem print [Shade] [Postage] : ∃ f, Printed f := by
  by_cases h : lane = .main
  · obtain ⟨m,t⟩ := (Postage.now h).shutter
    exact ⟨_,m,t.toFit,fun k => absurd h k,fun _ => t,rfl⟩
  · exact ⟨_,fun _ => 1,⟨fun _ => by norm_num, UniformZ.const _, fun _ _ => rfl⟩,
      fun _ _ => rfl,fun k => absurd k h,rfl⟩

end

class Stampede [FarMark] : Prop where
  printed [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Printed FarMark.far

section
variable [Shade] [Postage]

@[instance_reducible] def makeFarMark : FarMark where far := print.choose

attribute [local instance] makeFarMark

theorem makeStampede : Stampede where printed := print.choose_spec

end

variable [OutBed] [OutPlate]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset] [Pen.Press] [Pen.Chief]
variable [Relay.Grain] [Relay.Facia]
variable [NomNext] [Station.NewStock]

abbrev aisleSeat [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (i : Bool) :=
  seat i current 0 (-8.1)

/-- After activation and year closing. -/
class Remains : Prop where
  stays [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main →
    ∀ i x, x ∈ aisleSeat i →
      OutBed.g x = (fullRun.proposal i 0).g x ∧
      (∀ ξ, ξ ≠ 0 → OutPlate.p.S (x,ξ) = 0) ∧
      (Hall.radius x ≤ 7 + 0.5 / (y).X →
        ∀ ξ, ξ ≠ 0 → OutPlate.p.H (x,ξ) = (fullRun.proposal i 0).lamp (x,ξ))

section
variable [Shade] [TrayBed] [TrayPlate] [MixBed] [MixPlate] [Duet] [Mosaic] [Developed]
variable [Relay.Peaks] [Returns] [Relay.Head]

variable [Passport.Still] [Passport.Cover]
variable [PassPlate] [RSky.Mark] [RSky.Polish]
variable [D.E.Size] [D.G.Maker] [TrayCoat] [LastBed] [LastPlate] [Bowl.Serve]
variable [Plate.Rules] [OutCoat] [D.Tail.Canopy]

theorem makeRemains : Remains where
  stays m i x hx := by
    have b := Returns.back m
    have d := Mosaic.display m
    have cap : Bowl.Far hall x := ⟨m,(b.plays.depth (by norm_num) hx).le⟩
    have calm : x ∈ Passport.Still.calm 0 :=
      Passport.Cover.get.no_relay m _ _ (b.plays.quiet b.beyond hx)
    have hx' := seat.mono (a' := 4) (by norm_num) hx
    have f := b.full hx'
    refine ⟨?_,?_,?_⟩
    · rw [D.Tail.Canopy.far x cap,Bowl.Serve.stays 0 x calm,d.bed i 0 x f,
        (Developed.uses m i 0).1]
    · intro ξ hξ
      rw [D.Tail.Canopy.phase (x,ξ) hξ cap]
      refine Bowl.Serve.quiet 0 x calm ?_ ξ hξ
      rw [RSky.Polish.passage.polished.mix]
      filter_upwards [disc_mem_nhdsZ ((y).x * c 92)] with x' n
      have g := b.full (b.plays.wide (by norm_num [Relay.Wallet.bids]) x hx' n)
      exact fun η hη => eq_of_eventuallyEq_nhdsZ (d.quiet i 0 (x',η) g hη)
    · intro r ξ hξ
      rw [D.Tail.Canopy.graph (x,ξ) hξ cap,Bowl.Serve.peeled.graph,
        RSky.Polish.passage.exactH 0 (x,ξ) hξ (b.plays.reserved b.beyond hx),
        d.lamp i 0 (x,ξ) f hξ r,(Developed.uses m i 0).2]

end

variable [FarMark] [Stampede] [Remains]

theorem makeLatter [Forecast.Ready] [AxK.Theory] : Latter where
  tag := by
    intro _ _ _ _ _
    obtain ⟨_,fit,disk,shutter,eq⟩ := Stampede.printed
    rw [eq]
    refine tag fit disk (fun u hu ne => ?_)
    have m : lane = .main := of_not_not (fun h => ne (disk h _))
    obtain ⟨i,h⟩ : ∃ i, u.1 ∈ aisleSeat i := by
      by_contra! k
      exact ne ((shutter m).opened (v := 0) (fun i => by rw [← seat.mail]; exact k i))
    exact (Remains.stays m i _ h).2.1 _ hu

theorem retains [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) : Retains where
  bed i x h := (Remains.stays m i x (seat.mono (by norm_num) h)).1
  lamp i u hu h r := (Remains.stays m i _ (seat.mono (by norm_num) h)).2.2 r _ (Plate.band_subset_slit hu)
  mark i u _ h := by
    obtain ⟨_,_,_,shutter,eq⟩ := Stampede.printed
    rw [eq]
    exact (shutter m).closed (seat.mail.le h)

variable [Relay.Peaks] [Shade] [Returns] [Written] [Brief] [Sweep.Broadside] [Finale]
variable [Warden.LowTheory] [RawTheory] [Sweep.Theory] [ElemTheory] [Marshal.Theory]
variable [Foyer.FrameTheory] [Plate.ShellTheory] [Forecast.Ready]
variable [Warden.Home] [Plate.Gallery] [Marshal.Display]
variable [TrayBed] [Warden.Archive] [Warden.Keep] [RSky.Mark] [Plate.Released]

theorem write : exposures.Write where
  done := egress retains Warden.Keep.mount.models Plate.Released.image

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.makeFarMark SmoothBranching.ADS.Ext.Room.Palace.makeStampede
  SmoothBranching.ADS.Ext.Room.Palace.makeRemains SmoothBranching.ADS.Ext.Room.Palace.makeLatter
  SmoothBranching.ADS.Ext.Room.Palace.write

/-! ## Corresponding egress at startup -/

section

open Ultra ZoomCalc Stage Silo Stage.Scenario Relay Harbor RSky AxK

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

open Morning D.Tail D.Coat
variable [T.Glide.Early] [Lamp] [Cast] [NomNow] [Banner]
variable [D.Geo.Widget] [Press] [Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [Plate.Rules]
variable [TrayCoat] [Tender] [Invitation]

variable [TrayBed] [TrayPlate]

theorem makeWalkway [Forecast.Ready] [Peter] : Walkway where
  links m a := by
    obtain ⟨g,p,_⟩ := Invitation.main m a
    have le : 3 * (1e7 * (y).dial.a) ≤ hall.d ^ s 640 := by
      rw [← mul_assoc, show (3:K) * 1e7 = 30000000 by norm_num]
      exact (spill_limit m (Price.ofNat _)).le
    exact {
      metric := fun v x h => by rw [← g]; exact Peter.far a v x (le.trans h)
      phase := fun v x hx h => by rw [← p]; exact Peter.phase a v x hx (le.trans h)
      graph := fun v x hx h => by rw [← p]; exact Peter.graph a v x (Plate.band_subset_slit hx) (le.trans h) }

variable [Morn] [Shed] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond] [Inset]
variable [Grain] [Facia] [Peaks] [Shade] [Opened] [Keel] [Revealed]
variable [AxK.Theory] [CoatStore] [Later] [Cravat] [ListOK]

theorem makeVacancy [Warden.Archive] [NowTheory] : Vacancy where
  silent := by
    intro z _ _ _ _ m i v j hj
    by_cases a : (y).age = 0
    · have := Calendar.zoom (Calendar.today.early (a ▸ by decide))
      subst z
      obtain ⟨_,_,t⟩ := Revealed.shows m a
      have c := NowTheory.current_dawn a m
      rw [blocking,c,Cravat.f_pb a,(Invitation.main m a).2.2,t.coat]
      exact t.matins.silent (c ▸ (Opened.debut m).plays) i v (by norm_num) hj
    · rw [Cravat.f_later a]
      change Silent _ (Later.f j) _
      rw [Later.silk.sparse.cell (.inl (ne_of_gt (lt_of_lt_of_le (by decide) hj.lo)))]
      exact .zero ..

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.makeVacancy SmoothBranching.ADS.Ext.Room.Palace.makeWalkway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
