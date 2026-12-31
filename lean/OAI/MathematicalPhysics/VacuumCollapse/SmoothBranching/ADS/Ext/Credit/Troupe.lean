module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Factory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Era credentials for the planner

`Troupe` records the remaining witnesses for an era solver, at a
fixed lease on widths, before specifying individual programs.
These include a book for the tone engine at the slow end, admitting
the faster pens' ink signals on suitable stamps.

The book serves several purposes:

* for the terminal grammar, read off **charges** and a narrow
  spatial width (without restricting packet count);
* for the pre-tone grammar, know spatial width of demodulated fields,
  selection rules, and silence propagation;
* replay over a countable auxiliary dial (in particular the grammar
  itself guarantees dial independence at the slow end).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Crown

variable [Request] [Design] [Forecast] [Zoom]

abbrev Venue.agent (e : Venue) (b : Board e.toParcel) (l : Lease) :=
  b.agency e.j l (e.ether l)

variable {e : Venue} {b : Board e.toParcel} {l : Lease}

structure Cast.Legal (f : Cast e b) (l : Lease) : Prop where
  ok : e.OK
  board : b.Plays e.j
  lease : l.Good e.y e.j
  ready (h) : (f.guest h).Ready

variable {f : Cast e b}

namespace Cast.Legal

theorem basic (h : f.Legal l) : (e.agent b l).Basic where
  meter := b.good h.ok.toHorizon h.lease
  stamps := b.stamps_good
  down := MI.down_size _
  depth _ hn := hn
  lambda := h.ok.lambda.ofK
  one := ⟨fun _ _ => rfl, fun _ => ⟨LiftsOn.const _, fun _ => Hol.const _⟩⟩
  firm := h.board.ok.firm h.ok.firm

theorem aura (h : f.Legal l) : b.terrain.Aura e.toll :=
  h.board.ok.aura h.ok.aura

theorem licensed [ArcTheory] [TransferTheory] [FilterTheory] (h : f.Legal l) :
    (e.agent b l).Licensed where
  toBasic := h.basic
  aperture := h.board.aperture h.ok _
  frugal hx := False.elim hx
  missing _ hn := False.elim hn

theorem film (h : f.Legal l) :
    (e.film b l).Licensed (e.agent b l).D where
  slow := fun _ =>
    Set.mem_Iic.mp (by
      change _ ∈ Set.Iic (b.plan.toneSeat b.rings).packet
      rw [b.plan.tone_end]; exact Set.mem_univ _)
  suit := h.ok.suit
  badge := h.ok.badge.good
  add _ := e.charge_add ..
  air _ := h.lease.open_compl _

end Cast.Legal

theorem Venue.see (e : Venue) : Tuning.See e.page zone :=
  ⟨wide_zone (by yearprice []), fun _ hz => hz⟩

namespace Cast.Legal

theorem hall (h : f.Legal l) (ha : (e.agent b l).Licensed)
    (hh : (e.agent b l).hall.OK) :
    (e.film b l).Hall (e.agent b l).hall where
  licensed := h.film
  ok := hh
  see _ := e.see
  covers := ha.aperture.bandwidth.covers
  factors := ⟨e.angularTip l, angular_lo .., h.ok.aperture l, fun _ => Venue.factor⟩
  w := b.meter_w h.ok.toHorizon ..
  ow := (b.meter_w h.ok.toHorizon ..).trans (b.meter_ow _)
  gain := by change e.y.η ≤ e.y.aim _ _; yearprice []
  lambda _ := h.basic.lambda

end Cast.Legal

/-- The root grammar before restricting by tone charge. -/
structure Cellar (e : Venue) (b : Board e.toParcel) (l : Lease) where
  ground : (e.agent b l).Root

namespace Cellar

variable (d : Cellar e b l)

/-- The widths here are important - we can admit the given
width on the programs (in particular the bed),
at the expense of a very small charge on final spatial width. -/
structure Fine : Prop extends (e.agent b l).Porch d.ground (l.width e.y) where
  mem (t n) {g} : UniformZ l.S g → d.ground t n (fun _ => g)
  fixed {t n g} : d.ground t n g → ∀ i j, g i = g j

theorem make [CupTheory] (h : f.Legal l) : ∃ d : Cellar e b l, d.Fine := by
  obtain ⟨G,hg⟩ := h.basic.cup h.aura (r := l.S) (w := l.width e.y)
    (le_trans (by
      change 16 * e.y.charge ≤ _
      yearprice []) h.lease.S_lo)
    (add_le_add_right (by
      change sip e.y ≤ tiny e.y
      unfold tiny; yearprice []) _)
  exact ⟨⟨fun t n g => G t n g ∧ ∀ i j, g i = g j⟩,
    ⟨hg.ground.with_fixed (b.palette_fixed true),
      fun hn h => hg.width hn h.1⟩,
    fun _ _ _ hu => ⟨hg.mem _ _ (fun _ => hu), fun _ _ => rfl⟩,
    fun hx => hx.2⟩

abbrev root : (e.agent b l).Root := fun t => (e.film b l).silent (d.ground t)
abbrev pre : (e.agent b l).board.Page := fun t => (e.film b l).hum (d.ground t)
abbrev book : Score.Gr b.plan.tune (Stamp e.toParcel) ℕ Unit := d.pre 0

abbrev tone (h) : (e.agent b l).Tone h where
  room := (e.film b l).room
  part := (e.film b l).part
  bonus P _ := P = d.pre

variable {d}

theorem Fine.width_at (hd : d.Fine) {n t g}
    (hn : n ∈ (e.agent b l).D) (hg : d.ground t n g) :
    ∀ i, UniformZ (l.width e.y) (g i) :=
  hd.width hn (hd.ground.mono le_top hn hg)

theorem Fine.foundation (hd : d.Fine) (hl : l.Good e.y e.j) (t) :
    Tuning.Foundation e.page (e.agent b l).D (d.ground t) where
  alg := hd.ground.alg t
  dx := hd.ground.dx
  uniform hn hg i := wider (hd.width_at hn hg i) hl.width_hi
  admit _ hg := hd.mem _ _ (wider hg (le_trans (e.y.width_mono _ (by decide)) hl.S_lo))

theorem Fine.machine [ChartTheory] [Stave.Theory]
    (hd : d.Fine) (h : f.Legal l) (ha : (e.agent b l).Licensed)
    (hh : (e.agent b l).hall.OK) :
    (e.film b l).Machine (e.agent b l).board (e.agent b l).palette d.ground where
  hall := h.hall ha hh
  theory := hd.ground
  foundation := hd.foundation h.lease
  edges _ := rfl
  smooth := Tuning.smooth ha.firm h.lease.toll (b.palette_fixed _)
    (b.near_nom h.ok) (b.guest_glide h.ok)

theorem Fine.porch [Tuning.Theory] (hd : d.Fine) (h : f.Legal l) :
    (e.agent b l).Porch d.root (l.width e.y) where
  ground := Tuning.Theory.silence h.film hd.ground
  width hn hg := hd.width hn hg.1

theorem tone_ready [Tuning.Theory] (h : f.Legal l)
    (hm : (e.film b l).Machine (e.agent b l).board (e.agent b l).palette d.ground)
    (r) : (d.tone r).Ready d.root d.book where
  inserts := Tuning.Theory.inserts hm
  fee := b.meter_w h.ok.toHorizon ..
  pen i := Or.inl (h.board.entry h.ok.toHorizon i _)

theorem Fine.inert (hd : d.Fine) {g n}
    (hu : UniformZ l.S g) (hn : e.charge n = 0) :
    d.book n (Ground.inert fun _ => g) where
  good := fun _ => hu.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)
  reconstruct := rfl
  ground _ := hd.mem _ _ hu
  play i z :=
    ⟨fun _ _ _ => rfl, fun _ => Hol.const (g z),
      by
        change Tuning.Song _ _ _ _ (e.charge n) _ _
        rw [hn]
        exact Tuning.Song.const (g z)⟩

theorem Fine.one (hd : d.Fine) {k : Stamp e.toParcel} (hk : k.rate = 0) :
    d.book (MI.basis k) 1 :=
  hd.inert (g := fun _ => 1) ⟨LiftsOn.const _,fun _ => Hol.const _⟩
    ((e.charge_basis _).trans hk)

theorem Fine.booked (hd : d.Fine) (hl : l.Good e.y e.j) :
    (e.agent b l).Booked d.book where
  air g hg := by
    have hw : UniformZ l.S (g 0) := wider (hg.2 0) ((e.toll_small ..).trans hl.S_lo)
    exact (show (fun _ => g 0) = g from funext fun _ => hg.1 ..) ▸ hd.inert hw e.charge_zero
  wave i k hk _ := hd.one (by
    rcases i with ⟨_|_,c,hc⟩
    · cases b with
      | long => rfl
      | short => exact (Finset.notMem_empty _ hc).elim
    · change (if k.Wave then 0 else _) = _
      rw [ite_eq_left hk])

theorem Fine.admit (hd : d.Fine) (h : f.Legal l) (ha : (e.agent b l).Licensed) :
    b.Admit e.j l (e.ether l) d.book where
  horizon := h.ok.toHorizon
  ok := h.board.ok
  lease := h.lease
  licensed := ha
  vapor := fun _ => Venue.vapor
  booked := hd.booked h.lease
  birth _ := hd.one rfl

end Cellar

/-- Witnesses used for all runs on a board at a given lease. -/
structure Troupe (e : Venue) (b : Board e.toParcel) (l : Lease)
    extends Cellar e b l where
  guest : (h : b.plan.visits) → (e.agent b l).Guest h

namespace Troupe

abbrev user (t : Troupe e b l) : User (e.agent b l) where
  root := t.root
  book := t.book
  guest := t.guest
  tone := t.tone

/-- The solver credential. -/
structure Badge (t : Troupe e b l) (f : Cast e b) : Prop extends f.Legal l where
  fine : t.Fine
  licensed : (e.agent b l).Licensed
  machine : (e.film b l).Machine (e.agent b l).board (e.agent b l).palette t.ground
  assigned : f.Assigned t.user
  booking : t.user.Booking
  accepts (h g) : e.Sound l.S g → (t.guest h).line.accepts (fun z => g.cx (z.2 ()))

private theorem find_guest {d : Cellar e b l}
    (h : f.Legal l) (ha : b.Admit e.j l (e.ether l) d.book) (hv : b.plan.visits) :
    ∃ r : (e.agent b l).Guest hv,
      r.Ready d.book ∧
      e.y.x * c 160 ≤ r.room.entry ∧
      (∀ z, r.single z = f.single (z.2 ()) hv) ∧
      (∀ z θ, r.line.pilot z θ = f.pilot (z.2 ()) hv) ∧
      (∀ g, e.Sound l.S g → r.line.accepts (fun z => g.cx (z.2 ()))) := by
  cases b with
  | short => cases hv
  | long => exact (h.ready hv).work _ _ _ _ _ _ ha

theorem make [CupTheory] [Tuning.Theory] [ChartTheory] [Stave.Theory]
    (h : f.Legal l) (ha : (e.agent b l).Licensed) (hh : (e.agent b l).hall.OK) :
    ∃ t : Troupe e b l, t.Badge f := by
  obtain ⟨d,hd⟩ := Cellar.make h
  choose g hg hw hs hp ac using find_guest h (hd.admit h ha)
  have hm := hd.machine h ha hh
  have hc := hd.porch h
  have hi := h.lease.width_hi
  have hgw v n : e.y.aim e.j n ≤ (g v).room.entry :=
    le_trans (by yearprice []) (hw v)
  exact ⟨⟨d,g⟩,h,hd,ha,hm,⟨fun _ => rfl,hs,hp⟩,
    { terminal := hc.terminal (hi.trans (b.meter_w h.ok.toHorizon ..))
        (fun i => hi.trans (h.board.entry h.ok.toHorizon i _))
      booked := hd.booked h.lease
      holds := fun hn => (hn b.rings).elim
      guest := hg
      tone := Cellar.tone_ready h hm
      guest_stays := fun v => hc.stays (hi.trans (hgw v _))
      tone_stays := fun _ => hc.stays hi
      pair := fun v _ => Or.inl (hgw v _) }, ac⟩

end Troupe

namespace Board

/-- Requirements on programs.

*w* only bounds the sticker prices; we always require full
payment on soft changes to the bed. -/
structure Buys (e : Venue) (b : Board e.toParcel) (l : Lease) (w : ℝ)
    (s : OrderSheet e.y) : Prop where
  now : e.SoundNow l.S s.root
  sound : b.plan.visits → e.Sound l.S s.root
  soft (i) : Soft e.group l.S (minimum e.y) (s.soft i)
  ink : ∀ c ∈ b.plan.now, Panel.Eligible e.desk l (e.gear c).tiled c w (s.ink c)

def Reflects (e : Venue) (b : Board e.toParcel) (s : OrderSheet e.y) : Prop :=
  ∀ c ∈ b.plan.now, Panel.Mirror e.y e.group (s.ink c)

end Board

variable {s : OrderSheet e.y} {w : ℝ}

namespace Venue

theorem Campaign.buys {g} (h : e.Campaign g l s) (hb : b.Plays e.j) :
    b.Buys e l (minimum e.y) s :=
  ⟨h.sound.toSoundNow, fun _ => h.sound, h.paying.soft,
    fun _ hc => h.paying.ink _ (hb.now hc)⟩

theorem Campaign.reflects {g} (h : e.Campaign g l s) (hb : b.Plays e.j) :
    b.Reflects e s :=
  fun _ hc => h.paying.mirror _ (hb.now hc)

theorem standing_legal (he : e.OK) {g} (hr : g.Ready) (hl : l.Good e.y e.j) :
    (e.playCast g).Legal l :=
  ⟨he, Board.standing e, hl, fun _ => hr⟩

variable {c : Year.Cell} {a : Addr e.y} {F : Item e.y}

theorem trial_legal (he : e.OK) (hc : c ∈ e.through e.j)
    (hl : l.Good e.y e.j) :
    (e.trialCast c).Legal l :=
  ⟨he, Board.trial e hc, hl, fun h => by cases h⟩

theorem test_buys {g} (hg : e.SoundNow l.S g)
    (hf : Item.Eligible e.desk l (e.gear c).tiled c a w F) :
    (e.trial c).Buys e l w (e.test g a F) :=
  ⟨hg, (fun h => by cases h), (fun _ => Soft.zero), fun _ h => by
    obtain rfl := Finset.mem_singleton.mp h
    exact hf.ink⟩

theorem sample_buys (he : e.OK) (hl : l.Good e.y e.j)
    (hf : Item.Eligible e.desk l (e.gear c).tiled c a w F) :
    (e.trial c).Buys e l w (e.sample a F) :=
  test_buys (he.nom.mono (le_trans (by yearprice []) hl.S_lo)) hf

theorem test_reflects (g a) (hf : Item.Mirror e.group F) :
    (e.trial c).Reflects e (e.test g a F) :=
  fun _ _ => hf.ink a

end Venue

namespace Film

omit [Request] [Design] [Forecast]

theorem lift_price {m} (h : Price w m) : Price w (lift m) :=
  price_matrix_iff.mpr fun i j => (price_matrix_iff.mp h i j).ofK

theorem lift_close {m m'} (h : Price w (m-m')) : Price w (lift m - lift m') := by
  rw [← map_sub]; exact lift_price h

theorem lift_background {m} (h : Healthy m) : Logic.Background 0 (lift m) := by
  have hed : (m.det : KC) = (lift m).det := (algebraMap K KC).map_det m
  have he : m.det = (lift m).det.re := by rw [← hed]; simp
  exact ⟨h.symm.map _, by rw [neg_zero]; exact lift_price h.price,
    he ▸ h.det_neg, he ▸ h.det_low⟩

abbrev family (g : Film) (z : Parcel.Case) : MF := g.cx (z.2 ())

end Film

theorem Parcel.SoundNow.clear [RawTheory] {p : Parcel} {g} (h : p.SoundNow w g) :
    ClearBed g.family w where
  wide _ := (spec h.width).linear Film.lift
  good _ _ := Film.lift_background (h.healthy ..)

namespace Troupe.Badge

variable {t : Troupe e b l}
variable [RawTheory] [ArcTheory] [ElemTheory]

omit [RawTheory] [ArcTheory] [ElemTheory] in
theorem read_in (ht : t.Badge f) {g} (hg : UniformZ l.S g) {n} (hn : e.charge n = 0) :
    (e.agent b l).read t.user.root n (fun _ => g) :=
  ⟨ht.fine.mem _ _ hg, fun he => (he hn).elim⟩

theorem header (ht : t.Badge f) {g} (hg : e.SoundNow l.S g) :
    (e.agent b l).Header t.user.root g.family := by
  have c := hg.clear
  have hw : 0 ≤ (b.meter l).w :=
    le_trans (by yearprice []) (b.min_meter ht.ok.toHorizon l)
  have how := hw.trans (b.meter_ow l)
  exact ⟨fun i j => ht.read_in ((c.wide 0).entry i j) e.charge_zero,
    ht.read_in (c.det 0) e.charge_zero, ht.read_in (c.vol 0) e.charge_zero,
    fun _ _ => background_mono (c.good ..) hw,
    fun _ _ _ => background_mono (c.good ..) (div_nonneg how (by norm_num))⟩

theorem through (ht : t.Badge f) (hs : b.Buys e l w s) :
    (e.agent b l).Through t.user.root (b.plays s).bed where
  header := by
    convert ht.header hs.now using 1
    exact funext fun _ => Parcel.series_zero ..
  ok {n} hn i j := by
    change (e.agent b l).read _ n (fun _ z => e.series s (z.1 ()) n z.2 i j)
    by_cases h : n = 0
    · subst n; simp only [Parcel.series_zero]
      exact (ht.header hs.now).ok i j
    by_cases hi : ∃ i, n = MI.basis (.soft i)
    · obtain ⟨a,rfl⟩ := hi
      simp only [Parcel.series_soft]
      exact ht.read_in (((spec (hs.soft a).uniform).linear Film.lift).entry i j)
        ((e.charge_basis _).trans rfl)
    simp only [fun v => e.series_off s v h (not_exists.mp hi)]
    exact (((ht.booking.terminal.ground.alg _).stable hn).zero)
  bound {n} _ := by
    change ∃ r, ∀ z : Parcel.Case, Price r (e.series s (z.2 ()) n)
    by_cases h : n = 0
    · subst n; simp only [Parcel.series_zero]
      exact ⟨0, fun _ _ => Film.lift_price (hs.now.healthy ..).price⟩
    by_cases hi : ∃ i, n = MI.basis (.soft i)
    · obtain ⟨a,rfl⟩ := hi
      simp only [Parcel.series_soft]
      exact ⟨_, fun _ _ => Film.lift_price ((hs.soft a).price _ _)⟩
    simp only [fun v => e.series_off s v h (not_exists.mp hi)]
    exact ⟨0,fun _ => Price.zero⟩

omit [RawTheory] [ArcTheory] [ElemTheory] in
theorem accepted [Pen.Press] (ht : t.Badge f) (hs : b.Buys e l w s) :
    t.user.Accepts (b.plays s).lead := by
  have he : (b.plays s).lead = s.root.family := funext fun _ => Parcel.series_zero ..
  rw [he]
  refine ⟨?_, fun v => ht.accepts v _ (hs.sound v), ?_⟩
  · rintro ⟨_|_,c,hc⟩ v x _
    · cases b with
      | short => exact (Finset.notMem_empty _ hc).elim
      | long =>
        exact (Film.lift_close ((hs.sound rfl).ahead (v.2 ()) x)).mono
          (show e.z.pen c 800000 ≤ _ from by yearprice [])
    · exact (Film.lift_close (hs.now.now (v.2 ()) x)).mono
        (show e.y.pen c 800000 ≤ _ from by yearprice [])
  · intro _ _ v x
    exact (Film.lift_close (hs.now.now (v.2 ()) x)).mono
      (show e.y.aim _ 100000 ≤ _ from by yearprice [])

end Troupe.Badge

open Pen

/-! ### The sticker inlet

We insert pen pigment from the demodulated sticker. Inserting it
in the tone book does not require spatial-width estimates on the
remodulated carrier; one just needs lifts. We *also* need to prove
the full joint arc estimate of legibility, which does require the
remodulation step; but here we are paid the pen's spatial wage.
Neither needs to overspend on the pose-offset width. -/

def pipeIn (b : Board e.toParcel) (F : Signal)
    (y : K × DSL.Site b.plan.tune.key Unit) : KC :=
  F (y.2.2.1 ()) (y.2.1 b.note) (y.1, y.2.2.2)

namespace Venue

variable {F : Signal} {tiled} {r : Rate e.y}

theorem sticker_book [Tuning.Theory] {d : Cellar e b l}
    (he : e.OK) (hd : d.Fine) {n}
    (hf : Sticker e.desk l tiled (e.charge n) w F)
    (z) : d.book n (fun _ x => pipeIn b F (z,x)) := by
  let c := e.film b l
  let U : Dials → Ground ℕ Unit :=
    fun X _ y => demod e.tone F (y.1 (), X, z, y.2)
  have eq : c.modulate U = fun _ x => pipeIn b F (z,x) := by
    funext i x
    unfold Tuning.Film.modulate
    change F _ ((show Dials from x.1 b.note) + c.shift x.2 - c.shift x.2) _ = _
    rw [add_sub_cancel_right]
    rfl
  have us : Lifts c.shift := (Tuning.Theory.shift he.suit).lifts
  rw [← eq]
  refine Tuning.Film.modulate_mem (Tuning.Film.good_modulate us ?_) ?_ ?_
  · intro i
    exact hf.lifts.comp ((LiftsOn.id.snd.fst.apply ()).pair
      (LiftsOn.id.fst.pair ((LiftsOn.const z).pair LiftsOn.id.snd.snd)))
      (Set.mapsTo_univ ..)
  · intro X
    refine hd.mem _ _ ⟨?_, ?_⟩
    · exact hf.lifts.comp ((LiftsOn.id.fst.apply ()).pair
        ((LiftsOn.const X).pair ((LiftsOn.const z).pair LiftsOn.id.snd)))
        (Set.mapsTo_univ ..)
    · intro y γ ha h
      rw [← disc_eq (h zero_mem_delta)] at h
      refine hf.arc ⟨(ha.fst.apply ()).pair ((Arc.const X).pair
        ((Arc.const z).pair ha.snd)), ?_, fun _ _ => mem_disc_self,
        fun _ _ => mem_disc_self, ?_⟩
      · intro t ht; exact (High.fst (h ht)).apply ()
      · intro t ht; exact High.snd (h ht)
  · intro i x
    let v := x.1 ()
    refine ⟨?_, ?_, hf.song v z x.2⟩
    · intro X k hk
      change F v (X+k-c.shift x) _ = F v (X-c.shift x) _
      rw [add_sub_right_comm]
      exact hf.dials _ _ _ k hk
    · intro X γ ha h
      rw [← disc_eq (h zero_mem_delta)] at h
      exact hf.arc ⟨(Arc.const v).pair (ha.pair (Arc.const (z,x.2))),
        fun _ _ => mem_disc_self, h, fun _ _ => mem_disc_self, fun _ _ => mem_disc_self⟩

private theorem feed_eq :
    pipeIn b F = demod e.tone F ∘ fun zx =>
      (zx.2.2.1 (), (e.film b l).total zx.2, zx.1, zx.2.2.2) := by
  funext zx
  let c := e.film b l
  let X : Dials := zx.2.1 b.note
  let u := c.shift zx.2.2
  change F _ X _ = F _ (X + u - u) _
  rw [add_sub_cancel_right]

theorem pipe_lifts [Tuning.Theory] (he : e.OK) (hf : Sticker e.desk l tiled r w F) :
    Lifts (pipeIn b F) := by
  rw [feed_eq (l := l)]
  have h : Lifts (e.film b l).total :=
    Tuning.Film.lifts_total (Tuning.Theory.shift he.suit).lifts
  exact hf.lifts.comp ((LiftsOn.id.snd.snd.fst.apply ()).pair
    ((h.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).pair
      (LiftsOn.id.fst.pair LiftsOn.id.snd.snd.snd))) (Set.mapsTo_univ ..)

theorem pipe_hol [Tuning.Theory] (he : e.OK) (hl : l.Good e.y e.j)
    (hf : Sticker e.desk l tiled r w F) (z x)
    {m} (hm : e.y.aim e.j 800000 ≤ m) :
    Hol (pipeIn b F) (disc l.u z ×ˢ disc m x) := by
  rw [feed_eq (l := l)]
  intro γ ha h
  rw [← disc_eq (h zero_mem_delta).1, ← disc_eq (h zero_mem_delta).2] at h
  have hd t (ht : t ∈ delta) := High.mono (h ht).2 hm
  let c := e.film b l
  have hu : UniformZ (e.y.aim e.j 800000) c.shift :=
    wider (Tuning.Theory.shift he.suit) (e.y.width_mono _ (by decide))
  have hs t (ht : t ∈ delta) : High l.S ((γ t).2.2 - (γ 0).2.2) :=
    (hd t ht).snd.mono (hl.S_hi.trans (e.y.width_mono _ (by decide)))
  have ht : Arc (fun t => c.total (γ t).2) :=
    (ha.snd.fst.apply b.note).add (hu.hol _ ha.snd.snd (fun _ ht => (hd _ ht).snd))
  refine hf.arc ⟨(ha.snd.snd.fst.apply ()).pair (ht.pair (ha.fst.pair ha.snd.snd.snd)),
    fun t ht => (hs t ht).fst.apply (), ?_, fun _ ht => (h ht).1, fun t ht => (hs t ht).snd⟩
  intro t ht
  change High _ (c.total _ - c.total _)
  unfold Tuning.Film.total
  rw [add_sub_add_comm]
  exact (((hd t ht).fst.apply c.note).mono (e.y.width_mono _ (by decide))).add
    (Tuning.Theory.shift_move he.suit (hd t ht).snd)

end Venue

namespace Board.Buys

theorem rate_marker {q : Parcel} (c : Year.Cell) (u : Batch q.y) (n : Bool) :
    (Stamp.now (p := q) c (Coin.marker u n)).rate = batchRate q.y c u n := by
  rcases u with ⟨_|_,_⟩ <;> rfl

variable [Press]

theorem channel (hs : b.Buys e l w s) (i : b.plan.Leaf) (a) (wing n) :
    Sticker e.desk l (b.terrain.soil i).tiled
      (e.charge (((e.agent b l).rig 0 i).mark a n)) w
      (Credit.channel (b.panel s i) a wing n) := by
  rcases i with ⟨_|_,c,h⟩
  · exact Sticker.zero
  · change Sticker _ _ _ (e.charge (MI.basis
      (Stamp.now c (Coin.marker (laneBatch e.y a) n)))) _ _
    rw [Parcel.charge_basis, rate_marker]
    exact hs.ink c h a wing n

theorem pays (hs : b.Buys e l w s) (i : b.plan.Leaf) :
    ((b.plays s).pen i).Pays (i.staff b.mileage) w :=
  fun v θ a wing n => (hs.channel i a wing n).price (v.2 ()) (θ b.note)

theorem legible [Tuning.Theory] (hs : b.Buys e l w s) (hf : f.Legal l)
    (i : b.plan.Leaf) :
    ((e.agent b l).rig 0 i).Legible l.u ((b.plays s).pen i) where
  periodic z θ := {
    periodic a wing n x := (hs.channel i a wing n).offset (z.2 ()) (θ b.note) x
    plain a wing n u x hh := by
      have ht := ((hf.basic.firm.soil i).stave z.1).legal z.2
      exact (hs.channel i a wing n).untiled (ht.tiled.symm.trans hh)
        (z.2 ()) (θ b.note) u x }
  skip z θ note hn x := by
    have ne : b.note ≠ note := by
      rintro rfl
      exact b.plan.bare_pen i b.rings hn
    change Ink.Same _ (b.panel s i _ ((Function.update θ note x) b.note)) _
    rw [Function.update_of_ne ne]
    exact fun _ _ _ => rfl
  lifts a wing n _ := Venue.pipe_lifts hf.ok (hs.channel i a wing n)
  hol a wing n _ z x := Venue.pipe_hol hf.ok hf.lease (hs.channel i a wing n) z x
    ((hf.board.entry hf.ok.toHorizon i _).trans
      ((i.key b.mileage).mono (Nat.zero_le 200)))

theorem permits [Tuning.Theory] {t : Troupe e b l} (hs : b.Buys e l w s)
    (ht : t.Badge f) (i : b.plan.Leaf) :
    (e.agent b l).Permits t.user.book i ((b.plays s).pen i) where
  permit := {
    legible := hs.legible ht.toLegal i
    booked a wing n _ := Venue.sticker_book ht.ok ht.fine (hs.channel i a wing n)
    guards _ _ _ _ _ _ := fun _ _ _ _ _ _ => ⟨rfl,rfl⟩
    dry _ _ _ _ _ h := False.elim h }
  bound := ⟨_, hs.pays i⟩

end Board.Buys

theorem Troupe.Badge.use [ArcTheory] [ElemTheory] [RawTheory] [Tuning.Theory] [Press]
    {t : Troupe e b l} (ht : t.Badge f) (hs : b.Buys e l w s) :
    t.user.Use (b.plays s) where
  bed := ht.through hs
  accepts := ht.accepted hs
  pen := hs.permits ht
  tone _ _ _ _ := rfl
  bound _ _ _ _ := ⟨0, fun _ => Price.zero⟩

/-! ### Reading the slow end -/

namespace Troupe

abbrev post (t : Troupe e b l) := (e.agent b l).last t.user.root

variable {t : Troupe e b l}

theorem post_zero {i n g} (hg : t.post i n g) (hn : e.charge n ≠ 0) : g = 0 := by
  obtain ⟨_,⟨-,h⟩,rfl⟩ := hg
  rw [h hn]; rfl

namespace Badge

theorem post_fixed (ht : t.Badge f) {i n g} (hg : t.post i n g) (j k) : g j = g k := by
  obtain ⟨_,⟨h,-⟩,rfl⟩ := hg
  exact funext fun z => congrFun (ht.fine.fixed h j k) z.2

theorem post_width (ht : t.Badge f) {i n g} (hn : n ∈ (e.agent b l).D)
    (hg : t.post i n g) (j) :
    UniformZ (l.width e.y) (g j) := by
  obtain ⟨_,⟨h,-⟩,rfl⟩ := hg
  exact ht.fine.last hn ⟨_,ht.fine.ground.mono le_top hn h,rfl⟩ j

theorem pre_fixed (ht : t.Badge f) {i n g} (hg : t.pre i n g) (j k) : g j = g k := by
  funext z
  exact hg.agree (fun _ h => congrFun (ht.fine.fixed h j k) _) _

end Badge

theorem Badge.pre_width [Tuning.Theory] (ht : t.Badge f) {i n g}
    (hn : n ∈ (e.agent b l).D) (hg : t.pre i n g) (j) :
    UniformZ (e.y.aim e.j 800000) (g j) :=
  (Tuning.Theory.single ht.machine.hall (ht.machine.foundation i)).uniform hn hg j

variable [Press] [Chief]

theorem pre_eq {plus f G} (h : t.user.Installed plus f G) :
    G (Set.Iio b.seat.packet) = t.pre :=
  h.tone b.rings

theorem post_eq {plus f G} (h : t.user.Installed plus f G) :
    G Set.univ = t.post :=
  h.last

end Troupe

/-- Extra guest criterion for dilations. -/
def Visitor.Sun {p : Parcel} (g : Visitor p) : Prop :=
  ∀ v (c : K), 0 < c → ExactPrice 0 c →
    Rotate.PilotMatch .ident Set.univ zone c false zone zone (g.pilot v) (g.pilot v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
