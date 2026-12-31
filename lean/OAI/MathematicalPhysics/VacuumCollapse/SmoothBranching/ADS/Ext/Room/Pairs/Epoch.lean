module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PairReservation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.DawnHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Booking at dawn

For ADS `rell` (reserve and power). Put together the right to
book a symmetric pressure and steer both polar moments. Uses the
voice game and the readout budget.

* Set the scene: ice docket, geometry agrees with venue for present
  purposes, legality of voice markers, comparison to earlier docket.
* `Treaty`: agreement for the voice game and its performance.
  Obtainable from a `Seed` (geometry, polar slot, some bank credentials).
* Thus we can book: `Registry`, `Reservation`.
* Prepare from actual ice geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith
open Ultra ZoomCalc Polaris Marshal Silo

open Radial Crown

variable [Request] [Design] [Forecast] [Block] [Bell]

abbrev y : Year := (Dawn.slip .main).year

theorem opening : y = Station.openingYear := by
  unfold y Slip.year Station.openingYear
  congr 1
  · exact Dawn.page_eq _
  · exact Dawn.x_eq _

variable [Aperture] [Vista] [T.Glide.Early]

abbrev lead : Sheet := fun x => dawnNom x.2

/-! ## The ice docket -/

section
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]

abbrev ice := morningPacket.docket .ice

theorem ice_nom : lead = ice.nom .now := rfl
theorem pivot (x) : ice.pivot x = dawnVenueK x.2 := rfl

theorem no_ahead : ice.cells .ahead = ∅ := rfl

theorem solo {f} (h : ice.occupied f) : f = .now := by
  cases f
  · exact False.elim (Finset.not_nonempty_empty h)
  · rfl

variable [Warden.DawnHub]

theorem trusted : ice.Trusted lead :=
  let b := Warden.DawnHub.budget
  have hw : Warden.stipend (Dawn.slip .main) ≤ y.B0 :=
    b.stipend_le.trans ((le_mul_of_one_le_left y.pos.le (by norm_num)).trans (x_gap y))
  have h (x) : Healthy (lead x) := b.paid.healthy x.1 x.2
  {
    width := ⟨b.paid.width.lifts, fun x =>
      (b.paid.width.hol x).mono (fun _ hd => High.mono hd hw)⟩
    symm x := (h x).symm
    bound x := (h x).price
    det_neg x := (h x).det_neg
    det_price x := ⟨by simpa only [mul_zero] using (h x).price.detZ, (h x).det_low⟩
    close _ ho := by rw [solo ho, ice_nom, sub_self]; exact Price.zero
  }

theorem price_lead {g} (hg : Price y.crewRadius (g - ice.pivot)) :
    Price (chip y) (g - lead) := by
  have e : Price (1.71 * y.f * y.menu.K) (lead - ice.pivot) :=
    fun _ => Warden.DawnHub.budget.price (Dawn.age _) _
  rw [← sub_sub_sub_cancel_right g lead ice.pivot]
  exact (hg.mono (bed_gap y).2).sub (e.mono (bed_gap y).1)

end

/-! ## Qualifying the ideal steering problem -/

section
omit [Bell]
open Cal Filter

structure Dock (P : Pier) : Prop where
  spin : P.s = dawnHallK.s
  wc : s 274.1 ≤ P.T
  budget : P.T ≤ s 320
  grain : ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 10^120 ∧ p ≤ Two.radius / 100 ∧
    P.p = K.real p ∧ P.ep = K.real (Real.sqrt p * p)

namespace Dock
variable {P : Pier} (d : Dock P)
include d

theorem value : (0 < P.s ∧ High 0 P.s) ∧ Low (s 410) P.s := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  have c : dawnHallK.Coins Calendar.dw := arenaK_coins .main T.Glide.Early.ann
  rw [Calendar.dw_early (Calendar.early_of_le (i := 0) 0 (.of_forall le_rfl))] at c
  rw [d.spin]
  exact ⟨⟨c.s.pos, _, by eprice [], c.s.price⟩, c.s.low.mono (by eprice [])⟩

theorem width [AxK.Theory] : Width P (s 420) :=
  opening_width d.value.2 d.budget

theorem scale : 0 < rates.w ∧ rates.w ≤ P.T ∧
    1e8 * rates.w ≤ P.T ∧ 1e8 * P.T ≤ rates.gain ∧
    1e8 * rates.gain ≤ rates.extra ∧ 1e8 * rates.extra ≤ rates.model :=
  rates_gap _ d.wc d.budget

theorem ep : P.ep ≤ 0.01 := by
  obtain ⟨p, p₀, p₁, _, _, eq⟩ := d.grain
  have he : Real.sqrt p * p ≤ 1 / 100 :=
    (mul_le_of_le_one_left p₀.le (Real.sqrt_le_one.mpr (p₁.trans (by norm_num)))).trans
      (p₁.trans (by norm_num))
  rw [eq]
  refine (K.real_strictMono.monotone he).trans ?_
  rw [map_div₀, map_one, map_ofNat]
  norm_num

theorem away {x} (hx : x ∈ band P) : 0.1 ≤ P.R x := by
  by_contra! f
  apply hx.1
  refine ⟨1 / 100, by norm_num, ?_⟩
  rw [map_div₀, map_one, map_ofNat, rp]
  karith [d.ep, f, neg_le_abs (P.R x - 0.116)]

theorem annulus [AxK.Theory] {x} (hx : x ∈ band P) :
    ∀ᶠ y in hood x, 0.07 ≤ dawnHallK.R y := by
  refine ⟨s 420, fun y hy => ?_⟩
  have e : High 0 (P.R y - P.R x) :=
    (d.width x hy).2.mono (d.scale.1.le.trans d.scale.2.1)
  have h := e.abs_lt (ExactPrice.real (c := 1 / 100) (by norm_num)).low
  rw [map_div₀, map_one, map_ofNat, abs_of_pos (show (0:K) < 1/100 by norm_num)] at h
  change (0.07 ≤ dawnHallK.R y)
  have eg : P.R y = dawnHallK.R y := by rw [Pier.R, d.spin]; rfl
  rw [← eg]
  karith [d.away hx, (abs_lt.mp h).1]

variable [T.Fill.DawnHub]

theorem clear [Warden.RepairTheory] [AxK.Theory] {x} (hx : x ∈ band P) :
    dawnVenueK =ᶠ[hood x] dawnNom := by
  let h := T.Fill.DawnHub.holds
  filter_upwards [d.annulus hx] with y hy
  symm
  apply (Warden.RepairTheory.law h.regular.toRegular _).outer
  intro hq
  karith [hy, (abs_le.mp (h.reef y (h.regular.quiet_near hq))).2]

theorem qualify [ZoomTheory] [Warden.RepairTheory] [AxK.Theory]
    {V : Vega P} {w t} (v : V.Good dawnNom w t) :
    V.Good dawnVenueK w t := by
  refine { v with ruled := ?_ }
  intro b x hx i
  let a := V.addr b x
  have h := tendsto_hood (v.chart hx).nice
  rw [v.forward hx] at h
  let F (g : Layer) := EE.Spot.pull (V.pos b) g
  have e : F dawnVenueK =ᶠ[hood a] F dawnNom :=
    (h.eventually (d.clear hx.1.1)).mono fun y hy =>
      congrArg (EE.pull (EE.Spot.jac K (V.pos b) y)) hy
  have dm : EE.Spot.dm (F dawnVenueK) a = EE.Spot.dm (F dawnNom) a := by
    ext i j k
    exact difZ_congr (e.mono (fun _ hy => congrArg (· j k) hy)) _
  change EE.Spot.christ (F dawnVenueK) a i 3 3 = _
  rw [EE.Spot.christ, dm, hood_self e]
  exact v.ruled hx i

theorem climate : Climate P rates dawnVenueK :=
  let h := T.Fill.DawnHub.holds
  {
    pos := d.scale.1
    wide := d.scale.2.2.1
    medium := d.scale.2.2.2.1
    large := d.scale.2.2.2.2.1
    fine := d.scale.2.2.2.2.2
    spin := d.value.1
    grain := d.grain
    metric x := ⟨niceM_zoom.mpr ⟨_, h.width.hol x⟩, .of_forall h.symm,
      ((h.wholes x).det.trans_lt (by karith)).ne⟩
    toric := h.toric rfl
    rev := h.rev rfl
  }

end Dock

end

/-! ## Reusable marker

The same marker can be projected onto the full geometry: clean pale
test for either range, and coherence of year-zero programs.
-/

private theorem spin_round (θ : K)
    (h : IntK (dawn.hall.mz * θ / (2 * K.pi))) (x) :
    AxK.rot θ x = x := by
  have e : dawn.hall.mz = 1 := by
    change dawnHallK.mz = _
    simp [dawnHallK, arenaK]
  rw [e, one_mul] at h
  have n : 2 * K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  rw [← div_mul_cancel₀ θ n, AxK.rot, K.sin_int_mul_two_pi h,
    K.cos_int_mul_two_pi h, one_mul, zero_mul, zero_mul, one_mul, sub_zero, zero_add]
  ext i
  fin_cases i <;> rfl

variable {P : Pier} {V : Vega P} {m : Marker}

theorem xwidth [AxK.Theory] (d : Dock P) : Width P y.x := by
  rw [opening]; exact d.width.mono opening_gap.2

variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]

/-- Qualifications for the marker on either range. -/
structure Seal {P : Pier} (V : Vega P) (m : Marker) : Prop extends Marker.Suited m y where
  color : m.cell.color.val = 0
  width : Width P y.x
  page (v) : ∃ r, Page V (dawn.stave .full m.cell v) r
  edge {x} : x ∈ tip P → ∀ v, 0.96 < dawn.through 8 v x

namespace Seal
variable (s : Seal V m) {h : ℝ} {w : Voice} (hw : Vocal V h w)
include s hw

theorem clasp [AxK.Theory] : PreClasp dawn id (fun v => m.mark w v .now) where
  ready _ _ _ := m.coat hw _ s.width.coat
    (s.fee.mono ((coat_gap _).trans (cash _).2)) _ _ _ _
  round i _ v dv t _ l b n z x := by
    have q := m.shift hw v (v+dv) .now i l b n z x t
    rwa [AxK.shiftT_eq_add_smul, AxK.dt_eq, ← Pi.single_smul, smul_eq_mul, mul_one] at q
  spin _ _ _ _ hr _ _ _ _ _ := by rw [spin_round _ hr]

theorem drive [ArcTheory] : PreDrive dawn (fun v => m.mark w v .now) where
  reserve i _ v l _ hi := by
    exact m.mute _ _ fun hn => by
      change ((Pen.Print.staff y.menu).batch l).2.val < 30 * y.steps at hi
      have hl : l = row y := Fin.ext (hn.2.2.trans s.row_eq)
      subst l
      rw [batch_row] at hi
      change Pen.Print.size y.menu - 1 < 30 * y.steps at hi
      exact hi.not_ge (by eprice [])
  silent i _ v e z q := by
    intro stave wing x hf _ safe _ l _ n
    by_cases he : i = m.cell
    · subst i
      rw [s.rank] at safe
      have hx : x ∉ tip P := fun h => (s.edge h v).not_ge safe
      obtain ⟨_, hp⟩ := s.page v
      exact (m.calm hw hp hf hx v l n).2
    · rw [Marker.mark, Marker.blank _ _ _ (fun h => he h.2)]
      exact difZ_const 0 _ _

theorem pale [ArcTheory] {v f a x} {t : Pen.Staff} (q : Pen.Snap t K)
    (eq : f = Stand.now → a = m.cell → q.stave = dawn.stave .full m.cell v)
    (hx : x ∉ tip P) (hc : q.Clean x) (r drum) :
    q.Pale r (m.mark w v f a) drum x := by
  refine ⟨hc, ?_⟩
  rintro b z i rfl hi l _ n
  by_cases h : f = Stand.now ∧ a = m.cell
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, hp⟩ := s.page v
    rw [← eq rfl rfl] at hp
    have p : let g := q.drive (m.mark w v .now m.cell) l b n z i.1
        HolAt g i.2 ∧ difZ g i.2 1 = 0 :=
      m.calm hw hp hi hx v l n
    exact ⟨p.1, by rw [p.2, mul_zero]; exact Price.zero⟩
  · rw [Marker.mark, Marker.blank _ _ _ h]
    rw [show q.drive 0 l b n z i.1 = fun _ => 0 from rfl, difZ_const, mul_zero]
    exact ⟨HolAt.const _, Price.zero⟩

end Seal

/-! ## Early and late -/

section
omit [Relay.Loom]
variable [Inset]

abbrev frost := morningPacket.docket .crisp

variable [Pen.Press] [Pen.Chief]

/-- Same beds, same effective call. Toll etc. irrelevant. -/
theorem unchanged (g : Sheet) :
    frost.estate 0 g = (ice.sparse frost.cells).estate 0 g := rfl

omit [Pen.Press] [Pen.Chief] in
theorem early : Early ice frost.cells := by
  have rank : ∀ r, Case.crisp.hasRank r ↔ Case.ice.hasRank r ∧ r ≠ 9 := by decide
  have mem (j) : j ∈ frost.cells .now ↔ j ∈ ice.cells .now ∧ j.rank ≠ 9 := by
    change j ∈ Case.crisp.cells ↔ j ∈ Case.ice.cells ∧ _
    rw [Case.mem_cells, Case.mem_cells, rank]
    exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨⟨a, b, d⟩, c⟩, fun ⟨⟨a, b, d⟩, c⟩ => ⟨a, ⟨b, c⟩, d⟩⟩
  refine ⟨?_, ?_⟩
  · intro f
    cases f
    · exact le_refl (∅ : Finset Year.Cell)
    · exact fun _ hj => ((mem _).mp hj).1
  · intro i j hj no
    obtain rfl := solo (f := i) ⟨_, hj⟩
    exact ⟨rfl, by_contra fun h => no ((mem _).mpr ⟨hj, h⟩)⟩

theorem earlier_eq (g) :
    slice ((frost.office 0).eff g) 0 = past ice frost.cells g := by
  rw [Docket.eff_eq, Docket.load, show frost.patch g = g from
    morningPacket.patch_morning .crisp rfl g, add_sub_cancel, unchanged]

theorem answer_eq (m : Marker) (u g) :
    slice ((ice.office (m.mark u)).eff g) 0 = present ice m g u := by
  rw [Docket.eff_eq, Docket.load, show ice.patch g = g from
    morningPacket.patch_morning .ice rfl g, add_sub_cancel]

end

/-! ## Treaty

Preparing for reservation: what to assemble from the geometry,
then the full bond. We can jointly guarantee a table (voice game)
and precision on the effective equation. -/

variable [Inset]

/-- Setup entirely in the ice geometry. -/
structure Seed (V : Vega P) (j : Year.Cell) : Prop where
  dock : Dock P
  good : V.Good dawnNom rates.w rates.model
  ready : ice.Ready
  bedside : ice.Bedside
  active : j ∈ ice.cells .now
  ninth : j.rank = 9
  hue : j.color.val = 0
  stave (v) : V.Ready (dawn.stave .full j v)
  edge {x} : x ∈ tip P → ∀ v, 0.96 < dawn.through 8 v x

abbrev price := 4 * coin Station.openingYear

variable [Pen.Press] [Pen.Chief]

abbrev take (g : Sheet) : Layer := slice ((frost.office 0).eff g) 0

abbrev play (m : Marker) (g : Sheet) (u : Voice) : Layer :=
  slice ((ice.office (m.mark u)).eff g) 0

def Apert (P : Pier) : Prop :=
  ∀ x ∈ P.hall 17, ∀ f, ∀ a ∈ ice.cells f, (ice.snap 0 f a).Clean x

structure Treaty (V : Vega P) (m : Marker) (J : Layer) (S : Set Voice) : Prop where
  table : Table V rates dawnVenueK price J S
  stamp : Seal V m
  dock : Dock P
  showtime {g} : Apert P → (ice.office 0).Standing g →
    Output V price (2 * rates.extra) (take g) (play m g)

namespace Seed

variable {j : Year.Cell} (k : Seed V j)
include k

variable [T.Fill.DawnHub] [Warden.RepairTheory] [Cal.ZoomTheory] [AxK.Theory]

omit [Pen.Press] [Pen.Chief] in
theorem venue : V.Good dawnVenueK rates.w rates.model :=
  k.dock.qualify k.good

variable [Play.SafeTheory] [Stave.Theory]

omit [Pen.Press] [Pen.Chief] in
theorem pages (v) :
    ∃ r, Page V (dawn.stave .full j v) r ∧ r.offset = 0 ∧ y.x ≤ r.pitch / 4 := by
  let i : ice.plan.Leaf := Cells.leaf k.active
  have rich := Stave.Theory.rich ((k.ready.firm.soil i).stave ()) (fun _ => v)
  refine ⟨ice.map.gear ice.m ice.toll i, ?_, ?_, ?_⟩
  · exact
      { rich := ⟨_, rich⟩
        width := (xwidth k.dock).pen j 20000
        forward := k.good.forward
        toReady := k.stave v
        toSafe := Play.SafeTheory.safe k.dock.climate k.venue }
  · rfl
  · change y.x ≤ y.pen j 20000 / 4
    karith [pen_gap y j 20000]

variable [Warden.DawnHub]

omit [Pen.Chief] in
theorem concert : Concert V ice frost.cells j where
  ready := k.ready
  bills := k.ready.toValid.bills
  active := k.active
  today :=
    { page := k.pages 0
      grade := k.ninth
      leaf := k.ready.firm.leaflet (Cells.leaf k.active)
      mill := rfl
      price := k.ready.lam.ofK }
  width := xwidth k.dock
  early := early
  nominal := trusted

variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [Dict.Theory]

theorem stamped : Seal V (stripe ice j) where
  toSuited := k.concert.suited
  color := k.hue
  width := xwidth k.dock
  page v := Exists.imp (fun _ => And.left) (k.pages v)
  edge := k.edge

variable [ArcTheory] [TransferTheory] [FilterTheory] [WZ.BuyerTheory]
  [ReceiptTheory] [Crown.Theory] [Pay] [Performance]
  [CouponTheory] [Marshal.Theory]

theorem showtime (clean : Apert P) {g} (hg : (ice.office 0).Standing g) :
    Output V price (2 * rates.extra) (take g) (play (stripe ice j) g) := by
  have t := k.bedside.patch hg
  rw [show ice.patch g = g from morningPacket.patch_morning .ice rfl g] at t
  have e : play (stripe ice j) g = present ice (stripe ice j) g := funext (fun u => answer_eq _ u g)
  rw [e, take, earlier_eq, price, ← opening]
  have pay : 2 * rates.extra ≤ y.x := by rw [opening]; exact opening_gap.1.trans opening_gap.2
  exact k.concert.perform t (price_lead hg.close) (fun x hx => clean x hx _ _ k.active) pay

variable [Pairs.Theory] [Book]

theorem treaty : ∃ m J S, Treaty V m J S := by
  have air := k.dock.climate
  obtain ⟨J, S, game⟩ := Pairs.Theory.play air k.venue price
  have table : Table V rates dawnVenueK price J S :=
    ⟨Window.open_of_climate air, k.venue, rates_pos, game⟩
  exact ⟨_, _, _, table, k.stamped, k.dock, fun c g => k.showtime c g⟩

end Seed

/-! ## Reservation -/

variable [Relay.Keel]

namespace Treaty
variable [AxK.Theory] [ArcTheory] {V : Vega pier} {J S} (t : Treaty V m J S)
include t

theorem permit {u} (hu : Vocal V price u) (k : Case)
    (same : ∀ v,
      ((morningPacket.docket k).snap v .now m.cell).stave = dawn.stave .full m.cell v) :
    Permit (morningPacket.docket k) (m.mark u) where
  charged := (t.stamp.toSuited.valid t.stamp.width).charged hu
  thin := m.thin hu t.dock.width _
  worn := m.worn hu _
  pale v _ _ _ _ hx hc := t.stamp.pale hu _ (by rintro rfl rfl; exact same v) hx hc

theorem warranty {u} (hu : u ∈ S) : Warranty (m.mark u) :=
  let voice := t.table.game.vocal hu
  {
    ice := t.permit voice _ (fun _ => rfl)
    pole := t.permit voice _ (fun _ => rfl)
    rank := by
      intro _ f a hn
      have : f = .now ∧ a = m.cell := by_contra fun h => hn (m.blank _ _ h)
      rcases this with ⟨rfl, rfl⟩
      exact ⟨rfl, t.stamp.rank, t.stamp.color⟩
    shift := m.shift voice
    support := m.band voice
    clasp := t.stamp.clasp voice
    drive := t.stamp.drive voice
  }

theorem booking : ∃ _reg : Registry, Reservation := by
  let : Registry := ⟨J, m.mark '' S⟩
  refine ⟨inferInstance, ?_⟩
  let j := t.table.game.reserved
  let gaps := schedule Station.openingYear
  let width := (t.dock.width.mono opening_gap.2).dawn
  constructor
  · exact j
  · exact ⟨j.symm, j.toric, j.rev⟩
  · exact j.uniform width t.dock.scale.2.1
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 5)
      (coin_pos Station.openingYear).le).trans gaps.2.1
  · exact gaps.1
  · rintro _ ⟨w, hw, rfl⟩
    exact t.warranty hw
  · intro g clean hg
    obtain ⟨w, hw, gain⟩ := t.table.init (t.showtime clean hg)
    exact ⟨_, ⟨w, hw, rfl⟩, gain⟩
  · rintro g clean hg _ k ⟨w, hw, rfl⟩ hk o fit
    obtain ⟨w', hw', gain⟩ := t.table.step (t.showtime clean hg) hw hk o fit
    exact ⟨_, ⟨w', hw', rfl⟩, gain⟩

end Treaty

open Relay

variable [Grain]

section
omit [Pen.Press] [Pen.Chief]

/-- Prepare from the pier geometry. -/
theorem prepare (d : Wallet.PierSafe dawn pier)
    (tiny : Grain.p ≤ Two.radius / 100) (r : ice.Ready) (b : ice.Bedside) :
    ∃ (V : Vega pier) (j : Year.Cell), Seed V j := by
  obtain ⟨V, i, zero, good, active, stave⟩ := d.vega
  have lane : dawn.hall.lane = .main := rfl
  have sec : sector .main ⟨9, i⟩ = .relay := sector_relay.mpr ⟨by change 3 ≤ 9; decide, rfl⟩
  refine ⟨V, ⟨9, i⟩, ?_, ?_, r, b, ?_, rfl, zero, ?_, ?_⟩
  · exact ⟨d.s_eq, by rw [d.T_eq]; eprice [], by rw [d.T_eq]; eprice [],
      Grain.p, Grain.pos, Grain.tiny, tiny, d.grains⟩
  · exact { good with target := fun b _ hy =>
      (good.target b hy).mono (by dsimp [rates]; eprice []) }
  · change _ ∈ Case.ice.cells
    refine Case.mem_cells.mpr ⟨(mem_cells_relay sec).mpr active, by rfl, ?_⟩
    simp [D.Geo.isLip]
  · intro v
    rw [Brochure.stave, Ticket.stave, lane, sec]
    exact stave _
  · intro x hx v
    rw [Brochure.through, Ticket.through, mergeScore, ite_eq_right (by decide), ite_eq_left lane]
    exact (lt_of_lt_of_le (by norm_num) (d.tip v x hx)).trans_le (le_max_right _ _)

end

variable [T.Fill.DawnHub] [Warden.RepairTheory] [Warden.DawnHub]
  [Cal.ZoomTheory] [AxK.Theory] [Play.SafeTheory] [Stave.Theory]
  [ElemTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [dict : ∀ [Zoom], Dict.Theory] [WZ.BuyerTheory]
  [ReceiptTheory] [Crown.Theory] [Pay] [Performance] [CouponTheory] [Marshal.Theory]
  [Pairs.Theory] [Book]

theorem hasRegistry (d : Wallet.PierSafe dawn pier)
    (tiny : Grain.p ≤ Two.radius / 100) (r : ice.Ready) (b : ice.Bedside) :
    ∃ _reg : Registry, Reservation := by
  obtain ⟨_, _, s⟩ := prepare d tiny r b
  obtain ⟨_, _, _, t⟩ := s.treaty
  exact t.booking

variable [Rider] [Peaks] [Facia] [Grain.Bite]
  [Meridian] [MorningBank]

theorem appoint : ∃ _reg : Registry, Reservation := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  let purse := MorningBank.purse (k := .ice) rfl
  refine hasRegistry (dict := @dict) ?_ Grain.Bite.le purse.license.ready purse.license.bedside
  refine Meridian.pier purse.province purse.cash.ensemble.y ?_
  exact ⟨Dawn.age .main, fun _ => rfl, fun _ => rfl, MorningBank.agrees⟩

@[instance_reducible] def register : Registry := (appoint (dict := @dict)).choose

theorem reserve :
    letI := register (dict := @dict)
    Reservation :=
  (appoint (dict := @dict)).choose_spec

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Pairs.Epoch.register
  SmoothBranching.ADS.Ext.Room.Pairs.Epoch.reserve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Epoch
