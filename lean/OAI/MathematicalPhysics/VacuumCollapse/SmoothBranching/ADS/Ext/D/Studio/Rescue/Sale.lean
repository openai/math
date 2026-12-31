module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueBroker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue.Port
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueIncome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Buyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Operations at a rescue desk

A customer for rescue has a demand over all seats, with geometry
related via the cabinet and customer's tape. The ordinary customer
may require a drive; the special hard-patch customer won't.

First we check geometry for prescription via the physical dictionary,
in particular the port guarantees (for issuing on the tape).
This accounts for all the operations at the broker except the actual
check on receipts, afforded by the pen calculus.

* `Desk.Valid.ready`: port geometry
* `Desk.Authorized.hold`: the broker, given receipts
* `Desk.Provider.hard`, `Desk.Provider.apron`: serving the customer
* `close`: hence providing cards

Then we check the receipts and conclude: `sell`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
section
open ZoomCalc Rotate Dict.Mint DSL Hull

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Zoom]

/-- A customer and a desk. -/
structure Desk (b : Cabinet) (β ρ : Type) where
  R : Sky → Sky → Iso → Prop
  l : Year.Cell
  e : Bool
  t : Fin b.staff.size
  iso : Bool
  o : Order β ρ
  q : ℝ
  need : Seat β ρ → MF
  U : Set K4
  pin : K4 → K

namespace Desk
variable {b : Cabinet} {β ρ : Type} (d : Desk b β ρ)
local notation "ι" => Seat β ρ

abbrev booth := b.booth d.R d.l d.e d.t d.iso

/-- A legitimate customer. -/
structure Valid [Finite ρ] : Prop where
  live : b.Open
  sync {a a' i} : d.R a a' i → b.Facing a a' i
  enable : b.enabled d.l (false,d.t)
  plain : (b.scene.aux d.l).tiled = false
  drive : d.iso = true → b.enabled d.l (true,d.t)
  mute : d.iso = true → Pen.muted (true,d.t) = false
  rank : d.iso = true → d.l.rank.val < 4

  demand : Demand b.y d.booth d.o d.q d.need d.U d.pin
  floor : 38 * b.y.p d.l.rank ≤ d.q
  patch : d.iso = false → ∀ {f}, d.o.P f → ∀ t v x,
    f t (v,x) ≠ 0 → Hard (d.booth.wing (d.o.sky (t,v))) x

/-- Coefficient class. -/
def A (f : Strip β ρ) : Prop :=
  d.o.tape 0 f ∧ ∀ t, UniformZ (1000 * b.toll.charge) (f t)

/-- The geometry port. -/
def p : Port b.staff β ρ where
  snap i := b.snap (d.o.sky i) d.l
  gear := b.gear d.l
  e := d.e
  α := (b.scene.leaflet.mill b.y.menu d.l).α
  band := 0
  probe := b.toll.wide
  P := d.o.P
  A := d.A
  width := b.y.x * c 75
  budget := b.y.pen d.l 2
  pair := d.o.pair
  pin := d.pin

variable [Finite ρ]
namespace Valid
variable {d} (h : d.Valid)
include h

theorem armor : Armor b.y d.booth d.o := h.demand.armor

theorem face {i j φ} (hφ : d.p.pair i j φ) :
    b.Facing (d.o.sky i) (d.o.sky j) φ :=
  h.sync (h.armor.sync hφ)

theorem mem : d.l ∈ b.cells := h.enable.1

theorem leaflet : b.scene.leaflet.Good b.y := by
  have t := h.live.firm.leaflet (b.leaf d.l h.mem)
  rw [b.year_leaf] at t
  exact t

theorem basis [TapeTheory] [HullTheory] [RawTheory] : BasisSet d.p.A where
  toStable := (h.armor.sound.stable (Set.mem_univ 0)).and (stable_uniform _)
  one := ⟨h.armor.sound.one, fun _ => .of_const 1⟩
  mul hf hg := ⟨h.armor.sound.coeffs.mul hf.1 hg.1, fun t => (hf.2 t).mul (hg.2 t)⟩
  dx hf i :=
    ⟨h.armor.sound.dx (Set.mem_univ _) hf.1 hf.2 i, fun t => (hf.2 t).dx i⟩
  hol hf t z := (hf.2 t).holAt z

theorem chem [ArcTheory] [RawTheory] {f} (hf : b.chem d.o.sky f) : d.p.A f := by
  obtain ⟨g,⟨ug,hg⟩,rfl⟩ := hf
  refine ⟨h.armor.sound.signal hg, fun n => ?_⟩
  refine ug.comp (.pair (.pi ?_) (.snd .id)) ?_
  · intro i
    obtain ⟨c,v,_,eq⟩ := h.armor.mild n i
    simp only [eq]
    refine .add (.of_const _) ?_
    simp only [← Finset.sum_fn]
    refine .sum fun j _ => ?_
    exact UniformZ.linear UniformZ.id (C := K) ⟨⟨fun a : Perch ρ => a.1 j * v j, fun _ _ => add_mul ..⟩,
      fun _ _ => mul_assoc ..⟩
  · rintro x y ⟨p,hp,hxy⟩
    refine ⟨p,hp,fun i => ?_, hxy.2⟩
    change Price p (d.o.sky (n,y.1) i - d.o.sky (n,x.1) i)
    obtain ⟨c,v,hv,eq⟩ := h.armor.mild n i
    rw [eq, eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Price.sum fun j _ => ?_
    rw [← sub_mul]
    simpa only [add_zero] using! (hxy.1 j).mul (hv j)

/-- Soil reindexed to all seats. -/
theorem soil [CrewTheory] [ArcTheory] [RawTheory] :
    ((b.land d.o.sky).soil (b.leaf d.l h.mem)).Firm b.toll b.y b.scene.leaflet d.l d.p.A := by
  obtain ⟨G,hG⟩ := h.live.event (b.fit_narrow (σ := Unit) h.armor.mild)
  have hs := hG.license.firm.soil (b.leaf d.l h.mem)
  change Counter.Soil.Firm _ _ ((b.leaf d.l h.mem).year b.m) _ _ (b.chem d.o.sky) at hs
  rw [b.year_leaf] at hs
  exact ⟨hs.valid, hs.stave, hs.mast, hs.stocked.mono (fun _ => h.chem),
    fun e => (hs.installed e).mono (fun _ => h.chem)⟩

theorem alpha_ne : d.p.α ≠ 0 :=
  (h.leaflet.knob_pos d.l 400000).ne'

section
variable [CrewTheory] [ArcTheory] [RawTheory]

theorem wing {i j φ} (hφ : d.p.pair i j φ) :
    WingMatch d.p.gear.pitch d.p.gear.ratio Set.univ Set.univ φ false (d.p.wing i) (d.p.wing j) := by
  have ht : ((b.lobby (d.o.sky i)).stave d.l).tiled = false :=
    ((h.soil.stave i.1).legal i.2).tiled.trans h.plain
  have hw := ((h.face hφ).cell d.l h.mem).stave.wing d.e
  rw [offsets, ht, Bool.xor_false] at hw
  exact hw.weak

theorem quality : d.p.palette.Quality d.p.gear.b d.p.gear.b d.p.gear.cost :=
  let hn := h.soil.valid.cost_nonneg.trans h.soil.valid.cost_le
  ⟨le_rfl, hn, hn, h.soil.valid.cost_nonneg,
    fun n => ((h.soil.stave n).wing d.e).chart,
    fun n => ((h.soil.stave n).wing d.e).warp⟩

end

theorem probe : d.p.gear.cost ≤ d.p.probe := by
  change b.toll.fee ≤ b.toll.wide
  exact le_mul_of_one_le_right h.live.valid.fee_nonneg (Nat.one_le_cast.mpr (c_pos (by decide)))

theorem width : d.p.gear.b ≤ d.p.width := by
  change b.toll.charge ≤ b.y.x * c 75
  rw [h.live.charge]; eprice [b.y.pos]

theorem budget : d.p.width + d.p.gear.b ≤ d.p.budget := by
  apply le_trans _ (b.y.width_bounds (Year.penPage d.l) 2).1
  change b.y.x * c 75 + b.toll.charge ≤ b.y.x * c 100
  rw [h.live.charge]; eprice [b.y.pos]

theorem buys {m} (hm : d.o.tape 0 m) : d.p.Buys m := by
  intro F hF
  have h1 := h.armor.sound.mul (Set.mem_univ _) hm hF
  rwa [zero_add] at h1

theorem act [RawTheory] {F} (hF : d.p.P F) (m : Move) (hm : m.Legal d.p.band) :
    d.p.P (d.p.palette.act m F) := by
  refine h.armor.sound.echo (E := fun a => m.op (b.rule d.l d.e a))
    ⟨d.l,h.mem,d.e,m,⟨hm.scale,?_⟩,rfl⟩
    (Set.mem_univ _) hF
  exact { hm.kernel with uniform := hm.kernel.uniform.mono (h.live.valid.fee_nonneg.trans h.probe) }

theorem ready [RawTheory] [ArcTheory] [CrewTheory] [HullTheory] [TapeTheory]
    [Stave.Theory] [ChartTheory] : d.p.Ready where
  plain := h.plain
  rich i := ((h.soil.stave i.1).rich i.2).pen d.e
  alpha _ := rfl
  alpha_ne := h.alpha_ne
  quality := h.quality
  stock := h.soil.stocked.wing d.e
  volume := h.soil.stocked.vol_inv
  basis := h.basis
  probe := h.probe
  installed := h.soil.installed d.e
  stable := h.armor.sound.stable (Set.mem_univ _)
  dx hF := h.armor.sound.dx (Set.mem_univ _) hF (h.armor.wide hF)
  mul hm := h.buys hm.1
  act := h.act
  wide _ hf i := (h.armor.wide hf i.1).freeze i.2
  width := h.width
  budget := h.budget
  wing := h.wing
  nom hφ := (h.face hφ).nom
  pin := h.demand.porch.wide
  range := h.demand.porch.range
  sync := h.demand.porch.rotate
  shape hχ := h.buys (h.demand.porch.band.apply_band (h.armor.sound.stable (Set.mem_univ _))
    le_rfl hχ)
  trail i a ha := h.demand.porch.preserves i a ha.1.high

end Valid

/-! ## Setting up the dictionary -/

/-- Positive-sign slots for the call of the given kind. -/
def spends (k : Bool) (m : b.Slot) : Prop :=
  m ∈ b.slots d.l d.e (k,d.t) ∧ m.neg = false

/-- Painting as a positive-sign program: positive denotes which marker;
complex and not yet made real. -/
def program (k : Bool) (f : Paint b.y ι) (i : ι) (m : b.Slot) : K4 → KC := by
  classical
  exact if d.spends k m then d.p.emit (f m.lane) i else 0

def shop : Shop b.y ι where
  toSleeve := d.p.sleeve
  cell := d.l
  Λ := b.Λ
  venue i := b.venue (d.o.sky i)
  drum _ := b.scene.leaflet.drum b.y.menu d.l
  useIso := d.iso
  batch _ := d.t
  p k := b.y.batchFare d.l (k,d.t)
  q := d.q
  gain := b.y.x * c 178
  P _ := d.p.Q
  bond m := still (d.p.bond m)
  buy k f i _ := b.studio.head b.drive (d.o.sky i) (d.program k f i)

namespace Valid
variable {d} (h : d.Valid)
include h

theorem unmuted {k} (ho : d.shop.Open k) : Pen.muted (d.shop.ticket k) = false := by
  cases k
  · rfl
  · exact h.mute (ho rfl)

theorem wages : d.shop.Wages := by
  rintro k _ l ⟨hl,_⟩ j neg _ _
  refine ⟨_, ?_, fun _ => rfl⟩
  change ExactPrice (b.y.batchFare d.l (d.shop.ticket k)) _
  rw [← hl]; exact h.leaflet.drum b.y.menu d.l l d.e j neg

end Valid
end Desk

section Support
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
open Stave SlotAperture

theorem zone {w : Wing K} {a} (s : 0.99 ≤ w.shine a.1) (v : 0.9 ≤ w.canvas a) :
    Zone w a :=
  ⟨ShadeLE.of_le (le_trans (by norm_num) s), ShadeLE.of_le (le_trans (by norm_num) v)⟩

theorem There.here {w : Wing K} {x} (h : There w x) : Here w x := by
  obtain ⟨a,rfl,s,v⟩ := h
  exact (zone s v).here

theorem Hard.binary {w : Wing K} {a} (h : Hard w (w.chart.pos a))
    (z : Zone w a) {gear nom} (rich : w.Rich gear nom) :
    w.hinge a = 0 ∨ w.hinge a = 1 := by
  obtain ⟨a',eq,s,v,bin⟩ := h
  have z' : Zone w a' := zone s (le_trans (by norm_num) v)
  have m : w.Mate a a' := ⟨z.lit rich,z'.lit rich,
    by rw [z.light rich]; norm_num, by rw [z'.light rich]; norm_num, eq⟩
  rwa [(rich.twins m).hinge]

end Support

namespace Desk
variable {b : Cabinet} {β ρ : Type} [Finite ρ]
local notation "ι" => Seat β ρ

structure Authorized (d : Desk b β ρ) : Prop extends d.Valid where
  ready : d.p.Ready

namespace Authorized
variable {d : Desk b β ρ} (h : d.Authorized)
include h

theorem binary (hiso : d.shop.useIso = false) : d.p.Binary := by
  intro F hF i a z nz
  exact (h.patch hiso hF i.1 i.2 _ nz).binary z (h.ready.rich i)

theorem apron {r t} (v : d.shop.Apron 0.4 r t) :
    InApron (d.p.wing r.i) d.pin (d.shop.hit r t) := by
  rw [show d.shop.hit r t = d.p.pos r.i (r.l,t) from h.ready.hit r t]
  exact ⟨le_trans (by norm_num) v.2.2, (r.l,t), rfl, Glow.high v.1, le_trans (by norm_num) v.2.1⟩

omit [Finite ρ] h in
private theorem gain_total (d : Desk b β ρ) : d.shop.gain + toll b.y ≤ b.y.x * c 190 := by
  change b.y.x * c 178 + b.y.x * c 152 ≤ _
  eprice [b.y.pos]

theorem target : d.p.Lien d.need where
  rows := h.demand.tensor.rows
  pair := h.demand.tensor.rotate
  quiet := by
    intro i x hx
    exact of_not_not fun nz => hx (h.demand.support i x nz).here

theorem setup [SepTheory] [ArcTheory] [IntegrationTheory] [HullTheory] [ElemTheory]
    [ChartTheory] : d.shop.Setup where
  unmuted _ := h.unmuted
  wages := h.wages
  floor := by change _ ≤ b.y.x * c 178; eprice [b.y.pos]
  gain_le := le_rfl
  shade := h.ready.shade
  decor := h.ready.decor
  ledger := h.ready.ledger _
  austere hi := h.ready.austere (h.binary hi) _
  background _ _ v := (h.demand.porch.reserve _ _ (h.apron v)).mono (gain_total _)

theorem aim [ChartTheory] [ArcTheory] : d.shop.Demand (still d.need) where
  nice := h.ready.nice h.target h.demand.tensor.symm
  price _ _ _ := h.demand.price _ _
  entries := h.ready.record h.target
  compatible v _ := by
    rw [add_assoc]
    exact (h.demand.compatible _ _ (h.apron v)).mono (add_le_add le_rfl (gain_total d))

end Authorized

/-! ## Running the metric part; tape sales -/

section
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable {s : Studio} [RawTheory]

private theorem rotate_lin [Logic.Theory] (ws : s.Works) {a a' φ} (hs : s.Sync a a' φ)
    {g g' : MF} (hg : Stock s g) (hg' : Stock s g')
    (r : ∀ x, g' (φ.pos x) = φ.mat (g x)) :
    ∀ x, Raw.L s.Λ (s.venue a') g' (φ.pos x) = φ.mat (Raw.L s.Λ (s.venue a) g x) := by
  have hz (a : Sky) : (s.single a 0 0).Fine := Leads.zero.fine ws.toSpecs Stock.zero
  have f : (s.single a g 0).Fine := Leads.zero.fine ws.toSpecs hg
  have f' : (s.single a' g' 0).Fine := Leads.zero.fine ws.toSpecs hg'
  have eq := ws.left f (hz _); have eq' := ws.left f' (hz _)
  rw [sub_zero] at eq eq'
  have hd : (MI.basis (Sum.inl () : s.Tag Unit)).size ≤ s.cap :=
    by rw [MI.size_basis]; exact ws.cap_pos
  rw [← eq, ← eq',
    (hs.single f f' ((φ.pull_eq_iff ..).mpr r).symm (fun _ _ => rfl)).eff hd,
    (hs.single (hz _) (hz _) (by funext; simp [Iso.pull, Iso.unmat]) (fun _ _ => rfl)).eff hd]
  apply (φ.pull_eq_iff ..).mp
  funext; simp only [Iso.pull, Iso.unmat, Pi.sub_apply, mul_sub, sub_mul]

private theorem rotate_head (ws : s.Specs) {a a' φ} (hs : s.Sync a a' φ)
    {f f' : s.Program} (h : Leads f) (h' : Leads f')
    (r : ∀ l x, f' l (φ.pos x) = f l x) (drive) :
    ∀ x, s.head drive a' f' (φ.pos x) = φ.mat (s.head drive a f x) := by
  apply (φ.pull_eq_iff ..).mp
  classical
  funext x
  simp only [Iso.pull, Iso.unmat, head, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := (hs.single (h.fine_venue ws) (h'.fine_venue ws) hs.venue
    (fun l x => (r l x).symm)).eff (MI.mem_cap.mp (Finset.mem_filter.mp hd).1)
  rw [e]; rfl

end

section
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable {s : Studio} [RawTheory]
open Filter

private theorem L_quiet (ws : s.Specs) (a : Sky) {g : MF} (hg : Stock s g)
    {x} (hx : ∀ᶠ y in nhdsZ x, g y = 0) : Raw.L s.Λ (s.venue a) g x = 0 := by
  have bg := ws.venue_background a
  have patch : Raw.Patch s.w (s.venue a) x :=
    ⟨ws.w_pos.le, ((ws.venue_uniform a).mono ws.room_le).hol _,
      fun z _ => (bg z).price, fun z _ => (bg z).symmetric,
      by simpa using (bg x).negative, by simpa using (bg x).lower.neg⟩
  obtain ⟨p,hp⟩ := eventually_nhdsZ_iff.mp hx
  let w := max s.w p
  have hw : s.w ≤ w := le_max_left ..
  apply zero_of_price
  intro q
  rw [← add_sub_cancel_right q (10000*w)]
  apply Raw.L_price (patch.mono hw) (ws.price_Λ.mono (neg_le_neg hw))
    ((hg.wide.mono (ws.room_le.trans hw)).hol x)
  intro z hz
  rw [hp z (hz.price.mono (le_max_right ..))]
  exact .zero

end

namespace Authorized
variable [CrewTheory] {d : Desk b β ρ} (h : d.Authorized)
include h

theorem takes (a) : Takes b.studio a :=
  ⟨h.live.mint.toWorks, h.live.mint.toRecordable, h.live.mint.clearTriangle a⟩

theorem room : b.y.x * c 75 ≤ b.studio.room := by
  rw [h.live.mint.room]; eprice [b.y.pos]

theorem paired {i j φ} (hφ : d.o.pair i j φ) :
    b.studio.Sync (d.o.sky i) (d.o.sky j) φ :=
  h.live.sync (h.face hφ)

theorem lien_L [RawTheory] [Logic.Theory] [HullTheory] [ArcTheory]
    {T : ι → MF} (k : d.p.Lien T) (cost : ∃ p, Price p T) :
    d.p.Lien (fun i => Raw.L b.Λ (b.venue (d.o.sky i)) (T i)) := by
  have z := h.live.mint
  have st i : Stock b.studio (T i) := by
    obtain ⟨p,hp⟩ := cost
    exact h.armor.stock h.room k.rows i (hp i)
  refine ⟨?_, fun hφ => rotate_lin z.toWorks (h.paired hφ) (st _) (st _) (k.pair hφ), ?_⟩
  · have r := h.armor.response (drive := b.drive) (F := fun _ => 0) z.toSpecs h.room cost
      (fun _ => h.ready.stable.zero) (fun _ => ⟨0,fun _ => .zero⟩) z.toRecordable k.rows
    simp only [Studio.response, fun a => (h.takes a).head_zero (drive := b.drive), add_zero] at r
    exact r
  · intro i x hx
    exact L_quiet z.toSpecs _ (st i) ((closed (h.ready.rich i) hx).mono fun _ h' => k.quiet h')

end Authorized

section Program
variable (d : Desk b β ρ) {k : Bool} {f : Paint b.y (Seat β ρ)}

omit [Finite ρ] in
theorem program_price {n} (hf : d.shop.CanPay n k f) (i m) :
    Price (d.shop.floors k) (d.program k f i m) := by
  rw [program]
  split
  · exact Port.emit_price (hf.price _) i
  · exact .zero

omit [Finite ρ] [Pen.Chief] in
theorem program_add (k f g i) :
    d.program k (f+g) i = d.program k f i + d.program k g i := by
  funext m
  simp only [program, Pi.add_apply, Port.emit_add]
  split
  · rfl
  · exact (zero_add _).symm

omit [Finite ρ] [Pen.Chief] in
theorem program_zero (k i) : d.program k 0 i = 0 := by
  funext m
  rw [program, Pi.zero_apply, Port.emit_zero, Pi.zero_apply, ite_self]
  rfl

namespace Authorized
variable {d} (h : d.Authorized) {n} (hf : d.shop.CanPay n k f)
include h hf

theorem program_pair {i j φ} (p : d.o.pair i j φ) (m x) :
    d.program k f j m (φ.pos x) = d.program k f i m x := by
  simp only [program]
  split
  · exact h.ready.emit_sync (hf.entries _) p x
  · rfl

variable [ChartTheory] [ElemTheory]

theorem program_field (m) : d.p.P (joint fun i => d.program k f i m) := by
  unfold program
  by_cases hz : d.spends k m
  · simp only [ite_eq_left hz]
    exact h.ready.release (hf.entries _).1 (hf.guard _)
  · simp only [ite_eq_right hz]
    exact h.ready.stable.zero

variable [CrewTheory] [RawTheory]

theorem program_leads (i) : Leads (s := b.studio) (d.program k f i) :=
  fun m => ⟨h.armor.slice h.room (h.program_field hf m) i, _, d.program_price hf i m⟩

theorem sale (quiet : d.p.Local (fun i => d.shop.buy k f i 0)) :
    d.p.Lien (fun i => d.shop.buy k f i 0) where
  rows :=
    h.armor.head h.live.mint.toSpecs h.room (F := d.program k f)
      (h.program_field hf) (fun m => ⟨_,fun i => d.program_price hf i m⟩)
      h.live.mint.toRecordable
  pair p :=
    rotate_head h.live.mint.toSpecs (h.paired p)
      (h.program_leads hf _) (h.program_leads hf _) (h.program_pair hf p) _
  quiet := quiet

end Authorized
end Program

/-- Receipt with quiet. -/
structure Bought (d : Desk b β ρ) (receipt : Bool → ι → K → Pen.Ink K KC → MF → Prop)
    (k : Bool) (f : Paint b.y ι) : Prop where
  quiet : d.p.Local (fun i => d.shop.buy k f i 0)
  posted (i z) : ∃ ink, d.shop.Posted (d.shop.ticket k) i f ink ∧
    receipt k i z ink (d.shop.buy k f i z)

omit [Finite ρ] in
private theorem shop_lin (d : Desk b β ρ) (M) :
    d.shop.lin (d.shop.bond M) =
    still (fun i => Raw.L b.Λ (b.venue (d.o.sky i)) (d.p.bond M i)) :=
  rfl

namespace Authorized

variable [CrewTheory] [RawTheory] [Logic.Theory] [HullTheory]
variable [ArcTheory] [ChartTheory] [ElemTheory]
variable {d : Desk b β ρ} (h : d.Authorized)
include h

theorem hold {receipt}
    (buy : ∀ {n k f}, d.shop.Open k → d.shop.CanPay n k f → d.Bought receipt k f) :
    d.shop.Holds receipt where
  regular _ m := h.ready.nice (h.ready.bond_lien m.entries m.guard)
    (h.ready.bond_symm m.entries m.symm)
  metric _ m _ _ := h.ready.bond_metric m.entries
  record _ m := by
    rw [shop_lin]
    exact h.ready.record (h.lien_L (h.ready.bond_lien m.entries m.guard)
      (h.ready.bond_bound m.entries m.price))
  sales _ o f := h.ready.record (h.sale f (buy o f).quiet)
  show_receipt _ o f := (buy o f).posted
  add {_ k f g} _ _ hf hg := by
    funext i z
    change b.studio.head _ _ (d.program _ _ i) = _
    rw [program_add]
    exact (h.takes _).head_add (h.program_leads hf _) (h.program_leads hg _)

end Authorized

/-! ## Exploiting the reply

A broker has the coupons and now also the dictionary prescription.
We don't need any more properties of coupons here: just that the
dictionary could be run, and that the head was quiet off the zone.
-/

/-- Quiet sale. -/
structure Provider (d : Desk b β ρ) : Prop extends d.Authorized where
  quiet {n k f} : d.shop.Open k → d.shop.CanPay n k f →
    d.p.Local (fun i => d.shop.buy k f i 0)
  serves : d.shop.Serves

def signal (d : Desk b β ρ) (f g : Paint b.y ι) (i : ι) : b.studio.Program :=
  d.program false f i + d.program true g i

namespace Valid

variable {d : Desk b β ρ} (h : d.Valid)
include h

theorem balance [CrewTheory] : Balance b.drive d.booth where
  flip := h.live.mint.flip_drive
  slots (m : b.Slot) := by
    change (_ ∨ _ ∧ _) ↔ (_ ∨ _ ∧ _)
    exact or_congr (m.flip_slots ..) (and_congr Iff.rfl (m.flip_slots ..))

theorem rate {k} (o : d.shop.Open k) {m} (hm : d.spends k m) :
    charge (s := b.studio) b.drive b.y d.l.rank m = d.shop.rate k := by
  erw [charge]
  have test : b.studio.stamp m ∈ b.drive ↔ k = true := by
    refine m.stamp_drive_iff.trans ?_
    rw [show m.batch = _ from hm.1.2.2]
  change _ = _ * b.y.fare _ _ k
  rw [Year.fare]
  cases k
  · erw [ite_eq_right (test.not.mpr Bool.false_ne_true)]
    rfl
  · erw [ite_eq_left (test.mpr rfl), ite_eq_left (Or.inr (h.rank (o rfl)))]
    rfl

theorem draft_price {n k f} (hf : d.shop.CanPay n k f) (z : ¬d.shop.Open k → f = 0) (i m) :
    Price (d.q - b.y.x * c 194 - charge (s := b.studio) b.drive b.y d.l.rank m)
      (d.program k f i m) := by
  by_cases o : d.shop.Open k
  · by_cases hm : d.spends k m
    · rw [h.rate o hm]
      refine (d.program_price hf i m).mono ?_
      unfold Shop.floors
      change _ ≤ d.q - b.y.x * c 152 - _
      eprice [b.y.pos]
    · erw [program, ite_eq_right hm]
      exact .zero
  · rw [z o, program_zero]; exact .zero

end Valid

omit [Finite ρ] in
theorem program_outside (d : Desk b β ρ) {k f} (z : ¬d.shop.Open k → f = 0)
    (i) {m} (hm : m ∉ d.booth.slots) : d.program k f i m = 0 := by
  by_cases o : d.shop.Open k
  · erw [program, ite_eq_right]
    intro hz
    apply hm
    cases k
    · exact Or.inl hz.1
    · exact Or.inr ⟨o rfl,hz.1⟩
  · rw [z o, program_zero]; rfl

namespace Provider
variable {d : Desk b β ρ} (h : d.Provider)
variable {n} {M} {f g} (r : d.shop.Reply (still d.need) n M f g)

include r
omit [Finite ρ] in
private theorem z (closed : ¬d.shop.Open true) : g = 0 :=
  r.empty (Bool.eq_false_iff.mpr fun t => closed (fun _ => t))

variable [ChartTheory]
include h

omit [ChartTheory] in
theorem bond_price (i) : Price (d.q - b.y.x * c 194) (d.p.bond M i) := by
  refine (h.ready.paid Port.bond_local r.price i).mono ?_
  change _ ≤ d.q - 2 * (b.y.x * c 152)
  eprice [b.y.pos]

variable [ArcTheory] [ElemTheory]

theorem lien : d.p.Lien (d.p.bond M) :=
  h.ready.bond_lien r.note.entries r.note.guard

theorem draft : Draft b.drive b.y d.l.rank d.booth d.o d.q (d.p.bond M) (d.signal f g) where
  symm := h.ready.bond_symm r.note.entries r.note.symm
  outside i _ hm := Eq.trans (congrArg₂ (· + ·)
    (d.program_outside (fun c => (c d.shop.open_tx).elim) i hm)
    (d.program_outside (z r) i hm)) (zero_add _)
  rows := (h.lien r).rows
  fields _ := h.ready.stable.add (h.program_field r.tx _) (h.program_field r.iso _)
  matrix := (h.lien r).pair
  rotate t _ _ := congrArg₂ (·+·) (h.program_pair r.tx t _ _) (h.program_pair r.iso t _ _)
  cost i := ⟨h.bond_price r i, fun _ =>
    (h.draft_price r.tx (fun c => (c d.shop.open_tx).elim) _ _).add
      (h.draft_price r.iso (z r) _ _)⟩

section
variable [CrewTheory] [RawTheory] [HullTheory]

omit [ArcTheory] in
theorem reply (i clk) : d.shop.response M f g i clk =
    b.studio.response b.drive (d.o.sky i) (d.p.bond M i) (d.signal f g i) := by
  erw [Studio.response, signal]
  erw [(h.takes _).head_add (h.program_leads r.tx i) (h.program_leads r.iso i),
    Shop.response, shop_lin]
  simp only [Pi.add_apply]
  rw [add_assoc]
  congr 2
  split
  · rfl
  · rename_i ne
    rw [r.empty (Bool.eq_false_iff.mpr ne), program_zero]
    exact (h.takes _).head_zero.symm

omit [ArcTheory] in
theorem fit {i} {a} (s : Glow (d.p.wing i) a.1)
    (v : 0.65 ≤ (d.p.wing i).canvas a) (pin : 0.65 ≤ d.pin (d.p.pos i a)) :
    Price (d.q + b.y.x * c 176) (b.studio.response b.drive (d.o.sky i)
      (d.p.bond M i) (d.signal f g i) (d.p.pos i a) - d.need i (d.p.pos i a)) := by
  obtain ⟨l,t⟩ := a
  let m : Ray ι := ⟨i,0,l⟩
  have k := r.fit (r := m) (t := t) ⟨s,v,pin⟩
  rw [Sleeve.here, Sleeve.here, h.reply r,
    show d.shop.hit m t = _ from h.ready.hit m t] at k
  refine k.mono ?_
  change _ ≤ d.q + b.y.x * c 178
  eprice [b.y.pos]

variable [Logic.Theory]

theorem miss {i x} (hx : ¬ Here (d.p.wing i) x) :
    b.studio.response b.drive (d.o.sky i)
      (d.p.bond M i) (d.signal f g i) x - d.need i x = 0 := by
  rw [← h.reply r i 0, h.target.quiet hx, sub_zero, Shop.response, shop_lin]
  simp only [Pi.add_apply, still]
  have hl := h.lien_L (h.lien r) ⟨_,h.bond_price r⟩
  have l := hl.quiet hx
  have y := h.quiet d.shop.open_tx r.tx hx
  dsimp only at l y
  rw [l,y, zero_add, zero_add]
  split
  · exact h.quiet (d.shop.open_iso ‹_›) r.iso hx
  · rfl

theorem on (i x) (hx : x ∈ d.U) :
    Price (d.q + b.y.x * c 176) (b.studio.response b.drive (d.o.sky i)
      (d.p.bond M i) (d.signal f g i) x - d.need i x) := by
  by_cases hz : Here (d.p.wing i) x
  · obtain ⟨a,z,rfl⟩ := hz
    obtain ⟨v,pin⟩ := h.demand.porch.covers i a hx z.1.high (le_trans (by norm_num) z.canvas)
    exact h.fit r z.1 (le_trans (by norm_num) v) (le_trans (by norm_num) pin)
  · rw [h.miss r hz]
    exact .zero

end

open Filter

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Finite ρ] [ChartTheory] [ElemTheory]
  h r in
/-- Local constancy along the clean direction.
Compare O.Symp.Calculus (one-dimensional argument). -/
private theorem along {a v : Coord K} {u : Coord K → KC} (pv : Price 0 v) (hu : HolAt u a)
    (e : ∀ᶠ x in nhdsZ a, difZ u x v = 0) :
    ∀ᶠ t : K in nhdsZ 0, u (a + t • v) = u a := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := eventually_nhdsZ_iff.mp e
  let w := max p q
  have hd : Price w (mon w • v) := by simpa using (Price.mon w).smul pv
  have hw : Hol u (disc w a) := hp.mono (fun _ x => x.mono (le_max_left ..))
  have de (s) (hs : s ∈ delta) : difZ (fun t : K => u (a + t • mon w • v)) s 1 = 0 := by
    have z := mapsTo_line_disc a hd hs
    have k := hw.at_disc z
    rw [← difZ_line]
    simp only [smul_eq_mul, mul_one, add_smul, ← add_assoc]
    rw [difZ_line, k.difZ_dir_smul, hq _ (z.price.mono (le_max_right ..)), smul_zero]
  filter_upwards [disc_mem_nhdsZ w] with t ht
  have hi : t * (mon w)⁻¹ ∈ delta := by
    have z := ht.mul_price (ExactPrice.mon w).low.inv
    rwa [sub_zero, add_neg_cancel] at z
  have z := (hw.line hd).eq_of_difZ_zero de hi
  rwa [zero_smul, add_zero, ← mul_smul, inv_mul_cancel_right₀ (mon_pos w).ne'] at z

omit [ChartTheory] [ElemTheory] in
theorem clean {m} (drive : b.studio.stamp m ∈ b.drive) (i a)
    (high : 0.4 ≤ (d.p.wing i).canvas a) :
    difZ (fun a' => d.signal f g i m (d.p.pos i a')) a (0,1) = 0 := by
  have off : ¬d.spends false m := by
    intro hm
    have eq := (show (m : b.Slot).batch.1 = true from
      (m : b.Slot).stamp_drive_iff.mp drive)
    rw [show (m : b.Slot).batch = _ from hm.1.2.2] at eq
    contradiction
  have atSlot : d.signal f g i m = d.program true g i m := by
    change d.program false f i m + d.program true g i m = _
    erw [program, ite_eq_right off, zero_add]
  erw [atSlot, program]
  by_cases t : d.spends true m
  · simp only [ite_eq_left t]
    refine h.ready.emit_clean (r.iso.entries _).1 ?_ high
    intro _ _ v c
    exact r.iso.clean _ rfl v c (by change (0:K) ≤ _; norm_num)
  · simp only [ite_eq_right t, Pi.zero_apply]
    exact difZ_const ..

variable [CrewTheory] [RawTheory] [HullTheory]

open Stave SlotAperture

omit [RawTheory] [HullTheory] in
theorem clean_fix {m} (drive : b.studio.stamp m ∈ b.drive) (i a)
    (high : 0.45 ≤ (d.p.wing i).canvas a) :
    difZ (fun a' => Draft.fixSignal (d.signal f g) i m (d.p.pos i a')) a (0,1) = 0 := by
  have w := h.ready.rich i
  have near : ∀ᶠ x in nhdsZ a, 0.4 ≤ (d.p.wing i).canvas x := by
    filter_upwards [(w.smooth.canvas.holAt a).contAtZ.tendsto.eventually
      (disc_mem_nhdsZ 0)] with x hx
    have z := (ShadeLE.of_le high).of_high_right hx
    exact (z.gt (.milli (by norm_num))).le
  have ev m' (t : b.studio.stamp m' ∈ b.drive) :=
    along (u := fun a' => d.signal f g i m' (d.p.pos i a')) (a := a) (v := (0,1))
      ⟨.zero,Price.one⟩
      (((h.ready.wide (fun i => d.signal f g i m') ((h.draft r).fields m') i).holAt _).comp (w.smooth.chart_pos.holAt a))
      (near.mono (fun _ => h.clean r t i _))
  refine (difZ_congr_line ?_).trans (difZ_const (Draft.fixSignal (d.signal f g) i m
    (d.p.pos i a)) a (0,1))
  filter_upwards [ev _ drive, ev _ ((h.balance.stamp h.live.mint.toSpecs _).mpr drive)] with t u v
  exact Draft.fixSignal_eq u v

omit r in
theorem hard (hd : HardDemand b.y d.booth d.o d.q d.need) (pin : d.pin = 1) :
    ∃ g u, HardReply b.drive b.y d.l.rank d.booth d.o d.q d.need g u := by
  obtain ⟨n,M,f,g,r⟩ := h.serves _ h.aim
  have w := h.live.mint
  refine ⟨_,_,(h.draft r).hard w.toWorks w.toRecordable (fun _ => w.clearTriangle _)
    h.balance h.room hd ?_⟩
  rintro i x ⟨a,rfl,s,v,_⟩
  refine h.fit r (ShadeLE.of_le (le_trans (by norm_num) s)) (le_trans (by norm_num) v) ?_
  rw [pin]; change (0.65 : K) ≤ 1; norm_num

omit r in
theorem apron [Logic.Theory] :
    ∃ g u, ApronReply b.drive b.y d.l.rank d.booth d.o d.q d.need g u d.U := by
  obtain ⟨n,M,f,g,r⟩ := h.serves _ h.aim
  refine ⟨_, _, (h.draft r).realize h.live.mint.toSpecs h.balance h.armor, ?_, ?_⟩
  · intro i x hx
    exact (h.draft r).fit_realize h.balance h.armor h.room (h.takes _)
      (h.demand.tensor.real i x) (h.on r i x hx)
  · exact fun i _ drive a _ => h.clean_fix r drive i a

end Provider
end Desk

omit [Pen.Press] [Pen.Chief] in
theorem HardDemand.demand [RawTheory] {s : Studio} {y : Year} {b : Booth s}
    {β ρ : Type} [Finite ρ] {o : Order β ρ} {q d} (h : HardDemand y b o q d)
    (hr : ∀ a x, InApron (b.wing a) 1 x → Price (y.x * c 190) (Raw.E s.Λ (s.venue a) x)) :
    Demand y b o q d ∅ 1 where
  armor := h.armor
  porch := {
    range := fun _ => ⟨zero_le_one,le_rfl⟩
    wide := .of_const 1
    band :=
      let coeff := h.armor.sound.coeffs
      ⟨coeff.const ((1:K) : KC),fun {ξ} _ => coeff.const (KC.phase (ξ*1))⟩
    rotate := fun _ _ => rfl
    preserves := fun _ _ _ _ _ _ _ => le_rfl
    covers := fun _ _ => False.elim
    reserve := fun _ => hr _
  }
  tensor := h.tensor
  price := h.price
  support i x nz := by
    have k : Hard (b.wing (o.sky i)) x := of_not_not fun hx => nz (h.zero h.tensor.rows hx)
    obtain ⟨a,rfl,s,v,_⟩ := k
    exact ⟨a,rfl,s,le_trans (by norm_num) v⟩
  compatible i x _ := h.compatible i x

end

section
open ZoomCalc DSL Hull

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

theorem close [CrewTheory] [RawTheory] [HullTheory] [Logic.Theory]
    [ArcTheory] [ChartTheory] [ElemTheory]
    (run : ∀ [Zoom] {b : Cabinet} {β ρ : Type} [Finite ρ] {d : Desk b β ρ},
      d.Valid → d.Provider) :
    RescueTheory where
  hardCard _ {b} h R l e t sync enable plain hr := by
    constructor
    intro β ρ _ o q D hq demand
    let d : Desk b β ρ := ⟨R,l,e,t,false,o,q,D,∅,1⟩
    have no : d.iso ≠ true := Bool.false_ne_true
    have ok : d.Valid :=
      ⟨h,fun hi => sync _ _ _ hi, enable, plain,
        fun z => (no z).elim, fun z => (no z).elim, fun z => (no z).elim,
        demand.demand hr, hq, fun _ {f} => demand.support (f := f)⟩
    exact (run ok).hard demand rfl
  card _ {b} h R l e t sync enable plain drive mute rank := by
    constructor
    intro β ρ _ o q D U pin hq demand
    let d : Desk b β ρ := ⟨R,l,e,t,true,o,q,D,U,pin⟩
    have ok : d.Valid :=
      ⟨h,fun hi => sync _ _ _ hi, enable, plain, fun _ => drive, fun _ => mute, fun _ => rank,
        demand,hq,fun z => (Bool.false_ne_true z.symm).elim⟩
    exact (run ok).apron

end

/-!
## The rescue sale

At the rescue desk we actually use the physical pen. The straight
purchase:

* Focus on a single head transaction/single.
* For a program here all front response is at that degree, by
  blanking and settlement.
* Inspect a studio event there. It's an isolated purchase, and we
  have its final vacuum coefficient at this degree, i.e. the
  front response, directly by playing a single program.
* Thus the WZ buyer's receipt witnesses the desk sale.
* Geometry, sleeve license and aperture support then finish the broker.

-/

section
namespace Desk
open ZoomCalc Rotate Dict.Mint DSL Hull

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Zoom]
  {b : Cabinet} {β ρ : Type} (d : Desk b β ρ)

def focus (k : Bool) (neg : Bool := false) : b.studio.Stamp :=
  (d.l, .marker (k,d.t) neg)

def stamp (c : b.Coin) : b.studio.Tag Unit :=
  .inr (d.l,c)

def bill (k : Bool) : MI (b.studio.Tag Unit) :=
  Pen.singleHead d.stamp (k,d.t) false

theorem inj : Function.Injective d.stamp :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

/-- No active marker outside this sale. -/
def HereOnly (k : Bool) (n : MI (b.studio.Tag Unit)) : Prop :=
  ∀ j ∈ b.studio.marker, n (.inr j) ≠ 0 → j = d.focus k

open scoped Classical in
theorem HereOnly.count {d : Desk b β ρ} {k n} (hn : d.HereOnly k n)
    {A} (ha : A ⊆ b.studio.marker) :
    b.studio.count A n = if d.focus k ∈ A then n (.inr (d.focus k)) else 0 := by
  rw [Studio.count, MI.weight, Finset.sum_eq_single_of_mem
    (Sum.inr (d.focus k)) (MI.mem_letters _)]
  · simp
  · rintro (_ | j) _ hne
    · simp
    · by_cases hj : j ∈ A
      · rw [show n (.inr j) = 0 from of_not_not fun h => hne (congrArg _ (hn j (ha hj) h)),
          zero_smul]
      · simp [hj]

namespace Valid
variable [Finite ρ] {d : Desk b β ρ} (h : d.Valid)
  {k : Bool} (o : d.shop.Open k)
include h o

theorem enabled : b.enabled d.l (k,d.t) := by
  cases k
  · exact h.enable
  · exact h.drive (o rfl)

theorem marker (t) : d.focus k t ∈ b.studio.marker :=
  Roster.marker_marc_iff.mpr (h.enabled o)

theorem unmute : Pen.muted (k,d.t) = false := h.unmuted o

theorem drive_iff : d.focus k ∈ b.drive ↔ k = true :=
  (and_iff_right (h.marker o false)).trans (by cases k <;> rfl)

/-- The front-degree test here. -/
theorem test {n} (hn : d.HereOnly k n) :
    b.studio.Front b.drive n ↔
      n (.inr (d.focus k)) = 1 ∧ n.size = if k then 3 else 25 := by
  classical
  let D : Set b.studio.Stamp := b.drive
  have u := hn.count (A := D) b.drive_marc
  erw [Front, hn.count (Set.Subset.refl _), ite_eq_left (h.marker o false)]
  apply and_congr_right
  intro hz
  have t : d.focus k ∈ D ↔ k = true := h.drive_iff o
  change (n.size = if b.studio.count D n = 0 then 25 else 3) ↔ _
  rw [u, hz]
  simp [t]
  cases k <;> rfl

theorem bill_size : (d.bill k).size = if k then 3 else 25 := by
  cases k
  · exact Pen.size_txnHead ..
  · rw [bill, Pen.singleHead, h.unmute o, ite_eq_right Bool.false_ne_true]
    exact Pen.size_soloHead ..

theorem cap : (d.bill k).size ≤ b.studio.cap := by
  rw [h.bill_size o]
  change _ ≤ b.y.depth
  split <;> eprice [b.y.pos]

theorem only_bill : d.HereOnly k (d.bill k) := by
  rintro _ ⟨m,rfl⟩ hn
  change b.Slot at m
  change d.bill k (.inr m.stamp) ≠ 0 at hn
  have he : m.cell = d.l := by
    by_contra hz
    apply hn
    refine Pen.singleHead_off _ _ _ ?_
    rintro ⟨c,ec⟩
    exact hz (congrArg Prod.fst (Sum.inr.inj ec.symm))
  change m.stamp = _
  rw [Roster.Slot.stamp, he] at hn ⊢
  change d.bill k (d.stamp (.marker m.batch m.neg)) ≠ 0 at hn
  simp [bill, Pen.singleHead_marker d.inj, h.unmute o] at hn
  rw [hn.1, hn.2]
  rfl

theorem front : b.studio.Front b.drive (d.bill k) := by
  refine (h.test o (h.only_bill o)).mpr ⟨?_,h.bill_size o⟩
  change d.bill k (d.stamp (.marker _ _)) = 1
  simp [bill, Pen.singleHead_marker d.inj]

theorem only_settled {n} (hn : d.HereOnly k n)
    (front : b.studio.Front b.drive n) (s : Pen.Settled (n ∘ d.stamp)) :
    n = d.bill k := by
  obtain ⟨hv,hsize⟩ := (h.test o hn).mp front
  refine (MI.eq_of_le_size (s.singleHead_le_of_two d.inj (by exact hv.symm ▸ one_ne_zero) ?_)
    ((hsize.trans (h.bill_size o).symm).le)).symm
  change n (.inr (d.focus k)) + n (.inr (d.focus k true)) ≤ 2
  by_cases v : n (.inr (d.focus k true)) = 0
  · rw [v, hv]; decide
  · rw [hn _ (h.marker o true) v, hv]

variable [CrewTheory] [Logic.Theory] [RawTheory]

/-- Collapse a purchase. -/
theorem head_eq {f i}
    (hf : (b.studio.single (d.o.sky i) (b.venue (d.o.sky i)) (d.program k f i)).Fine) :
    b.studio.head b.drive (d.o.sky i) (d.program k f i) =
      (b.studio.single (d.o.sky i) (b.venue (d.o.sky i)) (d.program k f i)).eff (d.bill k) := by
  classical
  erw [head]
  refine Finset.sum_eq_single_of_mem _
    (Finset.mem_filter.mpr ⟨MI.mem_cap.mpr (h.cap o), h.front o⟩) ?_
  intro n hn ne
  obtain ⟨cap,front⟩ := Finset.mem_filter.mp hn
  replace cap := MI.mem_cap.mp cap
  by_contra nz
  refine ne (h.only_settled o ?_ front (h.live.settled hf cap nz d.l h.mem))
  intro j hj v
  by_contra hm
  have live := h.live.mint
  apply nz
  refine live.eff_blank (A := {j}) hf
    (live.distinct.mono_right (Set.singleton_subset_iff.mpr hj)) ?_ cap
    ((count_pos ..).mpr ⟨_,rfl,Nat.pos_of_ne_zero v⟩)
  rintro m rfl
  change b.Slot at m
  rw [program, ite_eq_right]
  rintro ⟨⟨hc,-,t⟩,e⟩
  have t : m.batch = (k,d.t) := t
  apply hm
  change m.stamp = _
  rw [Roster.Slot.stamp,hc,t,e]
  rfl
end Valid

namespace Authorized
variable [Finite ρ] {d : Desk b β ρ} (h : d.Authorized) [CrewTheory]
include h

section
variable [Crown.Theory]

theorem built (i) : (d.shop.snap i).Built d.shop.key (d.shop.gear i) := by
  obtain ⟨G,hG⟩ := h.live.event (b.fit_solo (σ := Unit) (d.o.sky i))
  have mem : ∃ s, d.l ∈ b.plan.cells s := ⟨_,b.mem_plan.mpr ⟨rfl,h.mem⟩⟩
  obtain ⟨s,hs⟩ := mem
  have r := ((Crown.Theory.approved hG.license).prepared ⟨s,_,hs⟩ ()).built 0
  cases s <;> exact r

theorem licensed : d.shop.Licensed :=
  Shop.licensed_leaflet h.leaflet h.built (fun _ => rfl) (fun _ => rfl) h.live.price

theorem sleeve [ArcTheory] : d.shop.toSleeve.Licensed d.shop.key :=
  ⟨h.built,h.ready.shade⟩

end

variable {n k f} (o : d.shop.Open k) (hf : d.shop.CanPay n k f)
include o hf

theorem posted [RawTheory] [ChartTheory] [ElemTheory] (i) :
    d.shop.Posted (d.shop.ticket k) i f (b.ink (d.program k f i) d.l) := by
  intro l hl
  have w : b.enabled d.l (b.staff.batch l) := hl.symm ▸ h.enabled o
  let m (e) : b.Slot := ⟨_,l,e,false,w.1,w.2⟩
  have eq (e) : b.ink (d.program k f i) d.l l e false =
      fun x => d.program k f i (m e) x.2 := Roster.ink_slot _ (m e)
  refine ⟨?_,?_,?_,?_⟩
  · intro z l' t v
    rw [eq]
    dsimp only
    rw [program, ite_eq_left (show d.spends k (m (d.shop.e i)) from ⟨⟨rfl,rfl,hl⟩,rfl⟩)]
    exact (hf.entries l).1.emit v
  · intro e z x nz
    rw [eq] at nz
    dsimp only at nz
    rw [program] at nz
    split at nz
    · rename_i he
      refine ⟨he.1.2.1,?_⟩
      have v : Here (d.p.wing i) x := of_not_not fun hx => nz (Port.emit_local hx)
      obtain ⟨⟨_,_⟩,v,rfl⟩ := v
      exact ⟨_,_,v,rfl⟩
    · exact (nz rfl).elim
  · intro e
    rw [eq]
    refine ((h.program_leads hf i (m e)).wide.comp (w := b.studio.room) (.snd .id) ?_).lifts
    rintro x y ⟨p,hp,hxy⟩
    exact ⟨p,hp,hxy.2⟩
  · intro e _ _ _ _
    rw [eq]

theorem bought [RawTheory] [ChartTheory] [ElemTheory] [ArcTheory] [Crown.Theory]
    [Stave.Theory] [Pen.SpotTheory]
    (r : ∀ i z, d.shop.Receipt k i z (b.ink (d.program k f i) d.l) (d.shop.buy k f i z)) :
    d.Bought d.shop.Receipt k f where
  posted i z := ⟨_,h.posted o hf i, r i z⟩
  quiet := by
    intro i x hx
    obtain ⟨_,hc,eq⟩ := r i 0
    by_contra nz
    apply hx
    obtain ⟨z,l,t,v,-,t'⟩ := h.sleeve.support rfl rfl (h.posted o hf i) hc (x := x)
      (by rw [eq]; exact nz)
    exact ⟨(l,t),v,t'.symm.trans (h.ready.hit ⟨i,z,l⟩ t)⟩

end Authorized

namespace Authorized
variable [Finite ρ] [CrewTheory] [Logic.Theory] [RawTheory] [WZ.BuyerTheory]

theorem receipt {d : Desk b β ρ} (h : d.Authorized)
    {k f} (o : d.shop.Open k) (i z)
    (leads : Leads (s := b.studio) (d.program k f i)) :
    d.shop.Receipt k i z (b.ink (d.program k f i) d.l) (d.shop.buy k f i z) := by
  let a := d.o.sky i
  let t := b.studio.single a (b.studio.venue a) (d.program k f i)
  have fine : t.Fine := leads.fine_venue h.live.mint.toSpecs
  let e := b.solo Unit a
  have hr : e.Script t.solo := b.solo_script fine rfl
  obtain ⟨G,hG⟩ := h.live.event (b.fit_solo (σ := Unit) a)
  let p := b.plays t.solo
  let θ : Clocks b.plan.tune.key := fun _ _ => z
  -- Any order here for the isolated degree gives the right coupon.
  have purchase (u : WZ.Order (e.user G)) (deg : u.d = d.bill k)
      (plain : (e.agency.terrain.soil u.i).tiled = false) :
      ∃ c : WZ.Coupon { u.slip p θ with venue := b.studio.venue a },
        c.Good ∧ c.vac = d.shop.buy k f i z := by
    have venue : (u.slip p θ).venue = b.studio.venue a := single_head b.studio a _ (d.program k f i)
    rw [← venue]
    have isolated : u.Isolated p := by
      refine ⟨hG.play hr, ?_, fun _ _ _ _ => rfl⟩
      intro m _ ne
      change t.g m = 0
      simp [t, single, Series.single_ne ne]
    have sold := u.sold hG.license hG.booking (by rw [deg]; exact h.cap o)
    obtain ⟨c,hc,eq⟩ := sold.coupon isolated θ
    refine ⟨c,hc,eq.symm.trans ?_⟩
    rw [← sold.untiled isolated (fun _ _ _ => rfl) plain, WZ.Order.finalE,
      hr.score, hr.ink_at, deg]
    refine Eq.trans ?_ (h.head_eq o fine).symm
    exact (Clocks.free_before Set.univ (t.dens (d.bill k))).freeze_eq θ 0
  have mem : ∃ s, d.l ∈ b.plan.cells s := ⟨_,b.mem_plan.mpr ⟨rfl,h.mem⟩⟩
  obtain ⟨s,hs⟩ := mem
  cases s <;> exact purchase ⟨((),0),⟨_,_,hs⟩,(k,d.t),false⟩ rfl h.plain

end Authorized

end Desk
end

open ZoomCalc DSL Hull

theorem sell [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [SepTheory] [ArcTheory] [IntegrationTheory] [HullTheory] [ElemTheory] [ChartTheory]
    [RawTheory] [Logic.Theory] [Stave.Theory] [TapeTheory] [Pen.SpotTheory]
    [CrewTheory] [Crown.Theory] [WZ.BuyerTheory] [∀ [Zoom], Dict.Theory] : RescueTheory := by
  apply close
  intro _ _ _ _ _ d hd
  have h : d.Authorized := ⟨hd,hd.ready⟩
  have buy {n k f} (o : d.shop.Open k) (hf : d.shop.CanPay n k f) :
      d.Bought d.shop.Receipt k f :=
    h.bought o hf fun i z => h.receipt o i z (h.program_leads hf i)
  exact ⟨h, fun o f => (buy o f).quiet, Dict.Theory.serves h.setup h.licensed (h.hold buy)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Studio.Rescue.sell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue
