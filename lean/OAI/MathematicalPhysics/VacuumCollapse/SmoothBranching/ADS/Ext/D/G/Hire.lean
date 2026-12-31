module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Prize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIWash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellAgate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterFree
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Pier

/-!
# Proof of the hiring theorem

We prove the `Broker` contract. This makes a band of chord lengths
available as a guest packet in arbitrary compatible wave plans. The
waves are the recipe in `Prize`, with the transition seeds.

## Organization

This file has both halves.

* Static: the price list, including the compatibility of the
  receipt's operators with our motion budgets, vacuum comparisons
  and optical instruments.
* Dynamic: inserting. We only have to insert **one** packet into an
  ongoing grammar construction: reach, width and rules summarize
  what is needed from the slower packets, and we promise reach,
  width and rules so later steps work (also a spill estimate).
  We therefore work in the generality of the post grammar.
  1. `Deal`: insertion hypotheses and economics.
  2. `Hired`: what we want out of the grammar construction —
     inserting successfully, with good modes and widths that survive
     oscillator response. Solve the vacuum and optical obligations
     from these hypotheses (including the packet's own optical
     closure, for which we do need access to block multipliers).
  3. Carry out the construction using individual activation for the
     different colors. They come with different movement privileges
     on a given ticket. Use `Unary` for each, getting also the ability
     to emit markers, and the `Tensor` insertion theorem to combine
     the activations into one packet.

Compare ADS F.C12 (especially inserting a layer
ahead of which other packet movements are allowed, and control of
the pure frequencies).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped XPay

/-!
## The price list for a guest

At a receipt, we get all the properties for comparison on the
vacuum and geodesic sides, as well as the clearance criterion for
recovering vacuum where the seeds are not ramped down.
These results are independent of the choice of grammar; at this
point we don't need to know that the strict admission criterion
on the density in a vacuum answer can be met.
-/

section
namespace Issue

open ZoomCalc Score Lyre Lucid

variable [Request] [Design] [Forecast] [Zoom]
variable [E.Size] [Head.Flute]

variable (i : Issue)

/-! ### Data used for the estimates -/

structure Asset : Prop where
  armor : i.base.Armor i.ann
  ready : i.haze.Ready i
  legal : (Mic.Glocal i.base).Legal i i.base.cost

/-! ### Movement bounds -/

omit [E.Size] in section

theorem cost_fee : 1000 * i.base.cost ≤ i.fee := by
  change 1000 * (i.y.f * _) ≤ _
  xpay i.y.pos []

theorem cost_le : i.base.cost ≤ i.fee := by
  change i.y.f * _ ≤ _
  xpay i.y.pos []

theorem covers : 300 * i.base.cost ≤ i.fee := by
  change 300 * (i.y.f * _) ≤ _
  xpay i.y.pos []

end

omit [Request] [Design] [Forecast] [E.Size] [Head.Flute] in
private theorem contract_restrict {Θ} {u : Raw.Ops Θ} {z : Raw.Zone Θ}
    {good : MF → Prop} {Λ c g p w}
    (h : u.ContractsAt z Λ c g p w) (hr : ∀ {y}, good y → z.gw y) :
    u.ContractsAt {z with gw := good} Λ c g p w :=
  { h with
    linear := { h.linear with }
    sane hy := h.sane (hr hy)
    contract hy := h.contract (hr hy) }

namespace Asset
variable {i} (A : i.Asset)
include A

theorem issued : i.base.Issued := A.armor.issued

/-- Movement bound in a region. -/
theorem firm [Axis.Theory] [ClockTheory] {W : World} {U}
    (hw : i.fee ≤ W.w) (hp : Price 0 W.Λ)
    (hu : Avg.Wide i.priceTag U) (hh : i.base.Holds U) :
    i.captain.Firm W U :=
  have stable := A.issued.stable_above
    ⟨hu, fun e => (Bool.false_ne_true e).elim⟩ hh
  have h := A.issued.calibrated.contractsOn stable W.Λ hp
  have h' := h.weaken (i.covers.trans hw) le_rfl A.issued.fee
  ⟨_, _, contract_restrict h' A.armor.weather⟩

/-- Full movement bound and scalar linearity. -/
theorem ok [Axis.Theory] [ClockTheory] {Λ w g} (hp : Price 0 Λ)
    (hw : i.fee ≤ w) (hg : g ≤ i.base.fee) (pos : 0 < g) :
    i.captain.OK Λ w g where
  contracts :=
    have h := A.issued.calibrated.contracts A.issued.stable Λ hp
    contract_restrict (h.weaken (i.covers.trans hw) hg pos) A.armor.weather
  scaled := {
    smulY c hy := Axis.Plan.sane_smul (fun _ hf d k hk hm => by
      rw [Clock.mode_smul]
      exact (hf.extra k hk hm).smul d) hy c
    smulF c hf := Axis.Theory.basic_smul hf c
    C_smul c _ := (Axis.Kernel.play_linear A.issued.C.linear).map_smul c _
    T_smul c _ := (Axis.Kernel.play_linear A.issued.T.linear).map_smul c _
  }
  strict_zero := A.issued.calibrated.fineM_zero
  strict_add hf hg := by
    have c := A.issued.calibrated
    change i.base.plan.FineM _
    simpa only [zero_sub, sub_neg_eq_add] using
      c.fineM_sub hf (c.fineM_sub c.fineM_zero hg)
  symm hy := A.issued.calibrated.sane_symm hy
  shrinks _ _ hs _ hf := Scope.admit_mono hf hs

/-- No signal from an admissible field off the shutter area. -/
theorem off [ClockTheory] {y} (hy : i.base.plan.Basic y) (v)
    (hx : v.2 ∉ i.area) : y v = 0 := by
  rw [← ClockTheory.paint_mode hy.toBand A.issued.calibrated.bounded, Clock.paint_apply]
  conv_rhs => rw [← synthZ_zero v.1]
  apply congrFun _ v.1
  apply synthZ_congr
  intro k hk
  exact hy.away hk (fun hp => hx hp.2.1.1)

/-! ### Optical estimates -/

open Mic

theorem scope [ArcTheory] {w Ω g} (hw : i.fee ≤ w)
    (hΩ : Avg.Wide i.priceTag Ω) (hg : i.captain.zone.gw g) :
    ((Glocal i.base).scope i).Ready (Mic.zone i) Ω
      ((Glocal i.base).multiplier i i.haze) i.haze.χ 0 (Q g) w (gain i) := by
  have l := A.legal.mono (i.cost_le.trans hw)
  apply l.ready A.ready (Glocal.alignment l A.ready.toLight rfl hg)
  · apply le_trans _ hw
    xpay i.y.pos []
  · exact fun _ hz => (disc_anti (i.priceTag_le_fee.trans hw)).trans (hΩ _ hz)
  · intro z hz k _
    refine (disc_anti ?_).trans (hΩ _ hz.1)
    change i.priceTag ≤ i.y.f * (_ * c 6)
    xpay i.y.pos []

theorem lit [ArcTheory] [ScopeTheory] {W : World} (hw : i.fee ≤ W.w)
    (hΩ : Avg.Wide i.priceTag W.Ω) : i.captain.Lit W := by
  intro g hg _ _
  exact ⟨_, A.ready.toLight.gain_pos, Scope.secures (A.scope hw hΩ hg)⟩

/-! ### Safety and recovery -/

theorem safe {w g} (hw : i.fee ≤ w) (hu : UniformZ w g)
    (hb : ∀ x, Logic.Background w (g x))
    (hs : ∀ x ∈ i.base.site, i.base.Shift x (g - nominal i.ann)) :
    i.captain.Safe w g where
  gw := ⟨hs _, ⟨_, hu⟩, fun x => (hb x).symmetric, fun x => (hb x).negative⟩
  robust {g'} hu' hb' hp := by
    refine ⟨?_, ⟨_, hu'⟩, fun x => (hb' x).symmetric, fun x => (hb' x).negative⟩
    intro x hx
    rw [← sub_add_sub_cancel g' g]
    apply Skin.Shift.add _ (hs x hx)
    refine .shock w (i.cost_fee.trans hw) ((hu'.hol x).sub (hu.hol x)) ?_
    intro z _
    exact (hp z).mono (by linarith only [A.issued.cost.trans (i.cost_le.trans hw)])

/-- Criterion even with arbitrary seed and allowance. -/
theorem recovery [ArcTheory] [Axis.Theory] {seed} {allow : MP (Fin (dim i.menu)) → Prop}
    {W : World} {U}
    (hw : i.fee ≤ W.w)
    (hu : Avg.Wide i.priceTag U)
    (idle : ∀ y, allow y → ∀ x ∈ U, ∀ k ∈ i.base.plan.here x,
      i.base.Idle k (Clock.mode y k) x)
    (e) :
    let r : Receipt (Fin (dim i.menu)) := ⟨i.captain, seed, allow⟩
    (r.step W).RecInv U e W.w := by
  intro r g y b t hv _ hd
  change r.Vac W g y b at hv
  obtain ⟨s, hs, fp⟩ := hv.fp
  obtain ⟨p, hp⟩ := hv.bound
  have hym : i.base.plan.FineM y := hv.saneY.1
  have hc : i.base.plan.Clear U i.base.cost s b :=
    A.issued.clear hu (fun x hx k hk _ => idle s hs.allow x hx k hk)
  have h := A.issued.calibrated.recover
    (A.armor.weather hv.gw) hym.fineM_basic hv.strict hv.saneY.2 hv.symm_B
    ⟨p, fun _ _ => hp _⟩ fp hc hd
  exact h.mono (sub_le_sub_left (i.covers.trans hw) _)

end Asset

/-! ### Assembling the list -/

open Geo Head

theorem Credible.asset [Camera] [Pen.Press] [Heads] [ArcTheory] [Iris] [Shell]
    {i : Issue} (hi : i.Credible) : i.Asset :=
  let p := hi.suite.piece none trivial
  ⟨p.toArmor, Iris.ready hi, Mic.Glocal.legal hi rfl rfl p.issued
    (fun _ hx => hx.1) (fun h _ _ => p.pad h)⟩

omit [E.Size] [Head.Flute] in
theorem salary_le : i.salary ≤ i.postage := by
  xpay i.y.pos []

omit [E.Size] in
theorem Backyard.fixed {i : Issue} (b : i.Backyard) (t z) :
    i.Permit none (i.back Unit fun _ => (t, z)) where
  proper := b.proper _ _ _ trivial ⟨LiftsOn.const _, fun _ => Hol.const _⟩
    fun _ _ _ => mem_disc_self
  skin := rfl
  fixed := rfl

theorem Suite.idle {i : Issue} (s : i.Suite) (w : i.Warranty none)
    (b : i.Backyard) (t z) (x) (hc : x ∈ i.cold)
    (k) (hk : CartInt k) : i.base.Idle k (Clock.mode (∑ j, i.seat t z j) k) x := by
  let y := i.back Unit fun _ => (t, z)
  let f := ∑ j : Seat, y.bell i.post i.parity (toLex (0, j))
  have e : ∑ j, i.seat t z j = fun u => f (u.1, 0, u.2) := by
    funext u
    simp only [f, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => i.pile_apply y 0 rfl rfl _ u
  have q : y.Quiet f := .sum fun _ _ => (w.bell (b.fixed t z) _ (.inr rfl)).quiet
  rw [e]
  exact q.idle _ hk 0 x ⟨_, fun _ hv => i.cold_cut none _ (s.cold_wide _ hc hv)⟩

variable [Camera] [Pen.Press] [Heads] [ArcTheory] [Iris] [Shell] [Marker] [Quay]
  [Axis.Theory] [ClockTheory] [ScopeTheory] [Office] [Entry] [Maker] [Company]

theorem Credible.list {i : Issue} (hi : i.Credible) : i.PriceList :=
  let s := hi.suite
  let w := hi.warranty (e := none) trivial
  let A := hi.asset
  {
    pipe t z := by rw [Entry.single, Entry.pilot]; rfl
    salary t z j := by
      rw [Entry.seed]
      exact fun u => (w.pile_price t z (toLex (0, j)) (.inr rfl) u).mono i.salary_le
    seed t z j v h := by
      rw [Entry.seed]
      by_contra h'
      exact h (w.pile_support t z (toLex (0, j)) (.inr rfl) _ _ h').1.1
    off := by rw [Entry.pilot]; exact A.off
    safe hw hg hu hb hh := by
      rw [Entry.pilot]
      refine A.safe hw hu hb (fun x hx => s.shift hg ?_ none x hx.1.1)
      exact fun _ hv => (hh _ hv).mono (disc_anti (by xpay i.y.pos []))
    firm hw hp hu hh := by
      rw [Entry.pilot]
      exact A.firm hw hp hu (i.holds hh)
    recovery t z {_ _} hw hu hc := by
      simp only [Issue.receipt, Entry.pilot, Entry.play]
      refine A.recovery hw hu ?_
      intro y hy x hx k hk
      rw [hy]
      exact s.idle w hi.backyard t z x (hc ⟨hx, hk.2.1.1⟩) k hk.1.1
    lit hw hΩ := by rw [Entry.pilot]; exact A.lit hw hΩ
    noTrace := by rw [Entry.pilot]; rfl
    haze := ⟨_, A.ready, Entry.haze i, by rw [Entry.pilot]; rfl⟩
  }

end Issue
end

/-!
## Inserting the long-chord guest packet: setup and economics

We will use a `Station` to insert the entire packet. In preparation
we solve the routine economics of accepting the guest (where does it
fit, numerically?) and set up the notation.
-/

section

open ZoomCalc Crown Score

variable [Request] [Design] [Forecast] [E.Size] [Zoom] {σ β ρ : Type}

namespace Issue
variable [Office]

/-- Economics on seating the guest amidst other packets. -/
theorem PriceList.seated {p : Plan} {a : Agency p σ β ρ} {i : Issue}
    {book z v} {e : p.cameo = cameo i.menu} (h : i.PriceList)
    (w : i.Wallet a e book)
    (k : a.board.Engine (i.guest a e z v).part (i.room β ρ) book (fun _ _ => True)) :
    (i.guest a e z v).Ready book where
  engine := k
  pipe := by
    have c : ∀ {d : Cameo} (e : d = cameo i.menu) t,
        (i.leader e).toPipe = (i.house e t).pipe := by
      rintro _ rfl t; exact (h.pipe _ _).symm
    exact fun _ _ => c e _
  takes := rfl
  bound := ⟨_, fun _ _ => h.salary_house (e := e) _ _⟩
  fee := w.fee_le
  ahead l hl := by
    left
    refine i.fee_le.trans ?_
    change i.y.f ≤ (l.year a.m).pen l.cell 0
    rw [Plan.Leaf.year, hl]
    apply le_trans _ (a.m.z.width_bounds _ _).1
    rw [Year.B0, w.long.2, w.year]
    xpay i.y.pos []
  now l hl := by
    left
    change (l.year a.m).pen l.cell 999000 ≤ i.entry
    rw [Plan.Leaf.year, hl]
    apply (a.m.y.width_bounds _ _).2.le.trans
    rw [w.year]
    xpay i.y.pos []

end Issue

/-! ### Context of one insertion -/

def Issue.reservation (i : Issue) (p : Plan) : Plan :=
  { p with guest := some (cameo i.menu) }

/-- One scenario to check. Reserve a seat in a plan
(disregarding any guest data in the blueprint),
equip it with an agency and book, and specify
displacements. Also fix any post grammar to insert into. -/
structure Deal (σ β ρ : Type) where
  i : Issue
  blueprint : Plan
  a : Agency (i.reservation blueprint) σ β ρ
  book : Gr (i.reservation blueprint).tune σ β ρ
  z : Cases β ρ → K × K
  post : a.board.Page

namespace Deal
variable (d : Deal σ β ρ)

abbrev plan : Plan := d.i.reservation d.blueprint
abbrev tune := d.plan.tune
abbrev board := d.a.board

theorem visits : d.plan.visits := rfl

abbrev packet := (d.plan.guestSeat d.visits).packet
abbrev note := d.plan.guestNote d.visits

variable [Office]

abbrev guest := d.i.guest d.a rfl d.z d.visits

/-- Insertion hypotheses. -/
structure SetUp [Finite σ] : Prop where
  credible : d.i.Credible
  licensed : d.a.Licensed
  booked : d.a.Booked d.book
  wallet : d.i.Wallet d.a rfl d.book
  wind : d.i.Wind d.z
  ok : d.board.OK
  room : d.board.RoomOK (d.i.room β ρ)
  at_post : d.board.At (Set.Iic d.packet) d.post
  holds : d.board.Holds d.book d.post
  reach : Reach d.a.D d.i.entry (d.i.room β ρ).area (d.post ⊤)

/-- Insertion goal. -/
def Complete : Prop :=
  ∃ G, d.board.At (Set.Iio d.packet) G ∧
    d.board.Step d.packet (d.i.room β ρ) G d.post ∧
    d.guest.line.Fit d.a.hall (d.board.read G) (d.board.read d.post)

theorem ready [Finite σ] {p : Plan} {i : Issue} {a : Agency p σ β ρ}
    {book z v} {e : p.cameo = cameo i.menu}
    (prices : i.PriceList)
    (check : ∀ d : Deal σ β ρ, d.SetUp → d.Complete)
    (hc : i.Credible) (ha : a.Licensed)
    (hb : a.Booked book) (hw : i.Wallet a e book) (hz : i.Wind z) :
    (i.guest a e z v).Ready book := by
  obtain ⟨p₀, rfl⟩ : ∃ p₀, p = i.reservation p₀ := by
    use p
    cases p with | mk ahead guest =>
      cases guest
      · contradiction
      · rename_i g
        change g = _ at e
        cases e
        rfl
  apply prices.seated hw
  intro hok hr T ht hs reach
  obtain ⟨G, hG, step, fit⟩ :=
    check ⟨i, p₀, a, book, z, T⟩ ⟨hc, ha, hb, hw, hz, hok, hr, ht, hs, reach⟩
  refine ⟨G, hG, step, fun j => ?_, trivial⟩
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  subst j
  exact fit

end Deal

/-! ### Playing on the console -/

namespace Deal
open Octave DSL

variable (d : Deal σ β ρ)

abbrev Keys := d.tune.key
abbrev Tickets := Ticket d.tune.Color d.board.cap

def stop : Stop d.i.menu d.Keys := ⟨d.note, rfl⟩

/-- The air ring comes from the post grammar. -/
abbrev air := (d.post 0).base

abbrev band := d.a.t.hGuest

def live : Set (Hue d.i.menu) := Set.range d.i.east

def color (h : Hue d.i.menu) : d.tune.Color := d.plan.guestColor h.seat

/-- Payment for a particular color. -/
abbrev due (j : Seat) : MI σ := MI.basis (d.a.stamps.guest j)

theorem live_east (j : Seat) : d.i.east j ∈ d.live := ⟨_, rfl⟩

theorem count (j : Seat) : d.board.count (d.due j) (d.color (d.i.east j)) = 1 := by
  change d.a.stamps.count _ (d.plan.guestColor j) = _
  erw [Stamps.count_guest]
  simp [due]

theorem pre : d.packet.pre = Set.Iio d.note := d.packet.eq_pre_note _ rfl
theorem post_note : d.packet.post = Set.Iic d.note := d.packet.eq_post_note _ rfl

def console [Head.Flute] : Console d.i.menu β ρ := ⟨d.i.base, d.air, d.band⟩

theorem enjoy [Head.Flute] (j : Seat) : d.console.skin.enjoys (d.i.east j) :=
  Or.inr rfl

theorem priceTag [Head.Flute] : d.i.priceTag ≤ d.console.cost := by
  change _ ≤ d.i.y.f * _
  rw [show (1e8 : ℝ) = 100000000 from by norm_num]
  xpay d.i.y.pos []

namespace SetUp
variable [Office] [Finite σ] {d} (D : d.SetUp)
include D

theorem zero : 0 ∈ d.a.D := D.licensed.down.zero

theorem ticket (q : d.Tickets) {n f} (hn : n ∈ d.a.D) (hf : d.post 0 n f) :
    d.post q n f :=
  D.at_post.theory.mono (fun _ => Fin.zero_le _) hn hf

theorem dues (j : Seat) (hn : d.due j ∈ d.a.D) (q : d.Tickets) :
    d.post q (d.due j) 1 :=
  D.ticket q hn (D.holds hn (D.wallet.basis j hn))

theorem climate (f) (h : d.a.air f) : d.air f :=
  D.holds D.zero (D.booked.air f h)

theorem wax {f} (h : Wax d.i f) : d.air (fun _ z => f z.2) :=
  D.holds D.zero (D.wallet.wax _ h)

/-- The whole air ring is suitable as a basis. -/
theorem basis [Finite ρ] [HullTheory] : BasisSet d.air :=
  (D.at_post.theory.sound 0).basisSet (fun _ h =>
    D.at_post.vigil.uniform D.zero (D.ticket ⊤ D.zero h))

theorem meter : d.a.meter.OK := D.licensed.meter.ok

theorem toll : d.a.t.Valid d.i.y.year d.a.u := by
  rw [← D.wallet.year]
  exact D.meter.toll

theorem charge : d.a.t.charge ≤ d.i.priceTag := D.toll.charge_max.trans (by
  xpay d.i.y.pos [])

theorem band_nonneg : 0 ≤ d.band := D.toll.guest_nonneg

theorem band : d.band ≤ d.a.t.wide :=
  (le_add_of_nonneg_right D.band_nonneg).trans D.toll.guest_bound

theorem wide_low : d.a.t.wide ≤ d.i.y.f * (d.i.menu.v 242 : ℝ)⁻¹ := by
  unfold Toll.wide
  refine (mul_le_mul_of_nonneg_right D.toll.fee_max (Nat.cast_nonneg _)).trans ?_
  rw [D.toll.η]
  xpay d.i.y.pos []

theorem ahead (q : d.tune.Color) (hq : q.packet < d.packet) :
    (d.a.palette q).band ≤ d.band := by
  cases q using d.plan.colorCases with
  | pen r v =>
    rw [Crown.Agency.palette, Crown.Terrain.palette_pen]
    change r.band _ ≤ _
    rw [Plan.Leaf.band, Plan.Leaf.lt_guest_iff.mp hq]
    exact (le_add_of_nonneg_right D.toll.fee_nonneg).trans (D.toll.fast_guest _)
  | guest => exact (lt_irrefl d.packet hq).elim

theorem anchor (q : d.tune.Color) : Counter.Anchor d.a.t d.air (d.a.palette q).rule :=
  ((D.licensed.firm.relax D.licensed.one d.a.relax).anchor q).mono D.climate

variable [Head.Flute] [Maker] [Company]

theorem palette (j : Seat) : d.a.palette (d.color (d.i.east j)) =
    ⟨d.band, fun _ _ => d.i.chord j⟩ := by
  erw [Crown.Agency.palette, show d.color (d.i.east j) = d.plan.guestColor j from rfl,
    Crown.Terrain.palette_guest]
  have E : d.a.terrain.guest j = fun _ _ => d.i.chord j :=
    funext fun _ => funext fun _ =>
      (D.wallet.guest j _ _).trans (congrFun (Company.geo d.i) _)
  rw [← E]
  rfl

/-- Pass the portrait promise to the actual faster palette. -/
theorem portrait (q : d.tune.Color) (hq : q.packet < d.packet) :
    Portrait.On d.console.cost d.console.area d.console.eye (d.a.palette q) d.air := by
  cases q using d.plan.colorCases with
  | pen r v =>
    have h := D.wallet.portrait r v (Plan.Leaf.lt_guest_iff.mp hq)
    rw [Company.eye, Crown.Terrain.palette_pen] at h
    rw [Crown.Agency.palette, Crown.Terrain.palette_pen]
    apply h.mono
    · exact fun _ => D.climate _
    · exact d.priceTag
    · exact fun _ hx => (Console.shutter hx).1
    · exact fun _ _ _ _ => Set.Subset.rfl
    · exact le_rfl
  | guest => exact (lt_irrefl d.packet hq).elim

/-- The earlier palette is a mate on our console.
This pays for movements in the tensor step. -/
theorem mate (q : d.tune.Color) (hq : q.packet < d.packet) :
    d.console.Mate (d.a.palette q) :=
  have b := d.a.land.band D.toll q
  have w := D.charge.trans d.priceTag
  { quality := ⟨_, _, _, (D.anchor q).quality' b.1, w, w⟩
    installed := ⟨_, b.2, (D.anchor q).installed'⟩
    le_band := D.ahead q hq
    low_band := b.2.trans D.wide_low
    portrait := D.portrait q hq }

end SetUp
end Deal

namespace Deal.SetUp

open Lucid Mic

variable [Office] [Finite σ] {d : Deal σ β ρ} (D : d.SetUp)
include D

/-- Economic checks for optics. -/
theorem optical_width : d.i.fee ≤ d.a.hall.ow :=
  D.wallet.fee_le.trans d.a.meter.w_le

theorem gain : d.a.hall.gain ≤ gain d.i := by
  change d.a.m.y.η ≤ _
  rw [D.wallet.year]
  xpay d.i.y.pos []

theorem sky_fee : d.a.wA ≤ d.i.priceTag :=
  D.wallet.rent.trans (by xpay d.i.y.pos [])

theorem wide_at (b) : Avg.Wide d.i.priceTag (d.a.hall.Ω b) :=
  fun _ h => (disc_anti D.sky_fee).trans (D.licensed.aperture.ports.wide _ _ h)

/-- Safety in all Leading cases: it is here that we use Reach at
the slow grammar's top ticket. -/
theorem safe [Finite ρ] [RawTheory] (pl : d.i.PriceList)
    {g} (h : d.board.Head (d.board.read d.post) g) (hg : ∀ b, d.i.warm (g b)) (b) :
    (Office.pilot d.i).Safe d.a.hall.w (g b) := by
  refine pl.safe D.wallet.fee_le (hg b) ?_ (h.vac b) ?_
  · refine uniform_matrix.mpr fun r t => ?_
    exact ((D.at_post.vigil_read.uniform D.zero (h.ok r t) b.1).freeze 0).freeze b.2
  · intro x hx
    refine hol_matrix_iffZ.mpr fun r t => ?_
    have hz := D.reach D.zero (D.at_post.read_top D.zero (h.ok r t)) b 0 x hx
    apply hz.comp ((Hol.const 0).pair ((Hol.const b.2).pair .id))
    rw [disc_prod, disc_prod]
    exact fun _ hw => ⟨mem_disc_self, mem_disc_self, hw⟩

variable [Head.Flute]

theorem scope [ArcTheory] (A : d.i.Asset)
    {g} (hg : d.i.captain.zone.gw g) (b) :
    ((Glocal d.i.base).scope d.i).Ready (zone d.i) (d.a.hall.Ω b)
      ((Glocal d.i.base).multiplier d.i d.i.haze) d.i.haze.χ 0
      (Q g) d.a.hall.ow d.a.hall.gain := by
  have h := A.scope D.optical_width (D.wide_at b) hg
  refine { h with aim := fun hk hz => ?_ }
  have j := h.aim hk hz
  exact ⟨j.ne, fun _ _ _ hp hq =>
    (j.estimate _ _ _ hp hq).mono (by gcongr; exact D.gain)⟩

theorem captain_ok [Axis.Theory] [ClockTheory] (A : d.i.Asset) (b) :
    d.i.captain.OK (d.a.hall.Λ b) d.a.hall.w d.a.hall.gain := by
  apply A.ok D.licensed.lambda D.wallet.fee_le _ D.ok.hall.pos
  apply D.gain.trans
  unfold Mic.gain
  rw [div_eq_mul_inv]
  exact le_rfl

end Deal.SetUp

namespace Deal
open Lucid Mic

variable [Head.Flute] (d : Deal σ β ρ)

/-- Optics in operator form. -/
abbrev scope := (Glocal d.i.base).scope d.i
abbrev R := (Glocal d.i.base).multiplier d.i d.i.haze

theorem captain_linear (Ω) :
    LinearOn (d.i.captain.guard Ω) d.i.captain.device Ω where
  admit_smul _ hf := Scope.admit_smul hf _
  J_smul c _ := fun _ _ => congrFun (Scope.paint_smul d.R c _) _
  J_sub _ _ := fun _ _ => congrFun (Scope.paint_sub d.R ..) _

omit [Request] [Design] [Forecast] [E.Size] [Head.Flute] in
private theorem lift_constant {α} {ι : α → Type} [Finite α] [∀ a, Finite (ι a)]
    [Finite ρ] (a : α) {R : Clock (ι a) → OH} (h : Clock.LiftsSeq R) :
    Scope.Lifted (β := β) (ρ := ρ) a (fun _ _ => R) := by
  intro b
  have w : LiftsOn (fun z : Clock (ι a) × Clocks ι × Screen ρ =>
      (z.1, z.2.2.2)) (Prod.fst ⁻¹' Clock.lattice _) :=
    LiftsOn.id.fst.pair LiftsOn.id.snd.snd.snd
  exact h.comp w (fun _ h => h)

theorem lifted [Finite ρ] (A : d.i.Asset) :
    Scope.Lifted (β := β) (ρ := ρ) (ι := d.Keys) d.note (fun _ _ => d.R) :=
  lift_constant _ (A.legal.multiplier_lifts A.ready)

namespace SetUp
variable [Office] [Finite σ] {d} (D : d.SetUp)
include D

theorem clear :
    Scope.Clear (ι := d.Keys) d.a.ether d.a.Ω d.note (fun _ _ => d.scope) := by
  intro b θ k z hk p hp hv c hc
  have wax := D.licensed.aperture.bandwidth.covers c hc b z hk.here
  apply wax hv.arc
  apply hp.2.1.mono_right
  apply disc_anti
  apply D.wallet.rent.trans
  change _ ≤ d.i.y.f * (_ * Design.c 6)
  xpay d.i.y.pos []

variable [Entry]

theorem ether {f} (hf : f ∈ ({d.i.haze.χ, d.i.haze.s} : Set OH)) :
    d.a.ether (fun _ z => f z.2) :=
  D.wallet.ether f (by rw [Entry.haze]; exact hf)

end SetUp
end Deal

end

/-!
## Mode checks after assembly
-/

section
namespace Deal

open ZoomCalc Score Octave DSL

variable [Request] [Design] [Forecast] [E.Size] [Zoom] {σ β ρ : Type}
variable [Head.Flute] (d : Deal σ β ρ)

def burst (b : Cases β ρ) : Logic.Meter σ d.Keys :=
  (d.i.chordWave (d.z b).1 (d.z b).2).thread d.plan d.visits d.a.stamps.guest

/-- The line installing the guest. -/
def staff : Line σ β ρ d.note where
  pilot _ _ := d.i.captain
  accepts g := ∀ b, d.i.warm (g b)
  takes m := m = d.burst

omit [Head.Flute] in
def pack (f : Cases β ρ → GM d.Keys) : MFields β d.Keys ρ :=
  fun b z => f (b, z.2.1) (z.1, z.2.2)

variable [Office]

theorem line [Entry] : d.guest.line = d.staff := by
  change Line.mk (a := d.note) (fun _ _ => Office.pilot d.i) _
    (fun m => m = fun b =>
      (Office.single d.i (d.z b).1 (d.z b).2).thread d.plan d.visits d.a.stamps.guest) = _
  rw [Entry.pilot, Entry.single]
  rfl

variable [Finite σ]

/-- Assumptions on a grammar page after installation. -/
structure Hired (G : d.board.Page) : Prop where
  setUp : d.SetUp
  list : d.i.PriceList
  asset : d.i.Asset
  frame : d.console.Framed
  register : d.i.base.b.Register d.i.base.f
  pre : d.board.At (Set.Iio d.packet) G
  step : d.board.Step d.packet (d.i.room β ρ) G d.post
  blue {n} : n ∈ d.a.D → d.console.Blue d.stop 0 (d.board.read G n)
  fine {n y} : n ∈ d.a.D → d.console.On d.stop (d.board.read G n) y →
    ∀ b θ v, d.i.base.plan.Fine (d.stop.view y b θ v)

/-- Eligibility of the meter seed. -/
structure Seed (G : d.board.Page) : Prop where
  zero (b) : d.burst b 0 = 0
  yok (n) : n ∈ d.a.D → d.staff.YOK (d.board.read G) n (fun b => d.burst b n)

/-! ### Vacuum closure -/

namespace Hired
variable {d} {G : d.board.Page} (g : d.Hired G)
include g

theorem sound : Sound d.board.D (Set.Iio d.note) (d.board.read G) :=
  d.pre ▸ (g.pre.stage g.setUp.ok).sound

theorem active_iff {n f} (hn : n ∈ d.a.D) (hf : d.board.read G n f) :
    d.console.Active d.stop f ↔ ∀ b, Clocks.Only d.note (f b) := by
  rw [((g.blue hn).coat hf).active_iff, funext_iff]
  exact forall_congr' fun b => by
    rw [d.stop.mean_clock]
    exact ⟨fun h => ⟨g.sound.free hn hf b, h⟩, fun h => h.mean_zero⟩

theorem sliced_iff {n f} (hn : n ∈ d.a.D) (hf : (d.board.read G).sliced n f) :
    d.console.Active d.stop (Sheet.gather f) ↔ ∀ b, Clocks.Only d.note (f b) := by
  rw [g.active_iff hn hf]
  constructor
  · exact fun h b => ⟨fun _ hi θ t x => (h b.1).free _ hi θ t (b.2, x),
      funext fun p => congrFun (h b.1).mean_zero (p.1, b.2, p.2)⟩
  · exact fun h b => ⟨g.sound.free hn hf b, funext fun p =>
      congrFun (h (b, p.2.1)).mean_zero (p.1, p.2.2)⟩

theorem packs {n} (hn : n ∈ d.a.D) (f : Cases β ρ → GM d.Keys) :
    d.console.Part d.stop (d.board.read G n) (d.pack f) ↔
      Logic.OK (d.board.read G).sliced n f ∧ ∀ b, Clocks.Only d.note (f b) := by
  constructor
  · intro h
    have k : Logic.OK (d.board.read G).sliced n f := fun i j => (h i j).1
    exact ⟨k, fun b => Clocks.only_matrix.mpr fun i j =>
      (g.sliced_iff hn (k i j)).mp (h i j).2 b⟩
  · rintro ⟨k, h⟩ i j
    exact ⟨k i j, (g.sliced_iff hn (k i j)).mpr fun b => Clocks.only_matrix.mp (h b) i j⟩

theorem strict {n} (hn : n ∈ d.a.D) {f} (hp : d.console.Part d.stop (d.board.read G n)
    (d.pack f)) (b θ) : d.i.base.plan.FineM (Clocks.focus d.note (f b) θ) :=
  fun i j => g.fine hn (hp i j) b.1 θ b.2

theorem wired : d.console.Wired :=
  ⟨g.asset.armor.nylonC, g.asset.armor.nylonT, g.asset.armor.nylonBuzz⟩

section

variable [Finite ρ] [Axis.Theory] [Tensor]

theorem T {n} (hn : n ∈ d.a.D) {f} (hp : d.console.Part d.stop (d.board.read G n)
    (d.pack f)) :
    d.staff.YOK (d.board.read G) n (fun b => (d.staff.ops b).T (f b)) := by
  have w := ((Tensor.ready d.stop g.frame).full g.wired (g.blue hn)).T hp
  let y := fun b => (d.staff.ops b).T (f b)
  obtain ⟨ok, on⟩ := (g.packs hn y).mp w
  refine ⟨ok, on, fun b θ => ?_⟩
  change d.i.base.plan.zone.saneY (Clocks.focus d.note (y b) θ)
  have h := g.strict hn (f := y) w b θ
  have e : Clocks.focus d.note (y b) θ =
      d.i.base.kit.harp.ops.T (Clocks.focus d.note (f b) θ) :=
    d.stop.view_play _ (d.pack f) b.1 θ b.2
  rw [e] at h ⊢
  exact g.asset.armor.issued.calibrated.T_sane (g.strict hn hp b θ) h

theorem C {n} (hn : n ∈ d.a.D) {f} (hp : d.console.Part d.stop (d.board.read G n)
    (d.pack f)) :
    d.staff.YOK (d.board.read G) n (fun b => (d.staff.ops b).C (f b)) := by
  have w := ((Tensor.ready d.stop g.frame).full g.wired (g.blue hn)).C hp
  let y := fun b => (d.staff.ops b).C (f b)
  obtain ⟨ok, on⟩ := (g.packs hn y).mp w
  refine ⟨ok, on, fun b θ => ?_⟩
  change d.i.base.plan.zone.saneY (Clocks.focus d.note (y b) θ)
  have h := g.strict hn (f := y) w b θ
  have e : Clocks.focus d.note (y b) θ =
      d.i.base.kit.harp.ops.C (Clocks.focus d.note (f b) θ) :=
    d.stop.view_play _ (d.pack f) b.1 θ b.2
  rw [e] at h ⊢
  exact g.asset.armor.issued.calibrated.C_sane (g.strict hn hp b θ) h

end

theorem closure [Finite ρ] [Axis.Theory] [Tensor] (s : d.Seed G) :
    d.staff.Closure d.a.hall (d.board.read G) where
  sane hn ok on b :=
    let h := g.strict hn ((g.packs hn _).mpr ⟨ok, on⟩) b
    ⟨fun θ => Axis.Theory.fineM_basic (h θ), h⟩
  T hn ok on := g.T hn ((g.packs hn _).mpr ⟨ok, on⟩)
  C hn hok := g.C hn ((g.packs hn _).mpr ⟨hok.ok, hok.only⟩)
  lim {n v} _ hn seq conv ok on b θ :=
    d.i.base.plan.sane_of_convs
      (yn := fun k => Clocks.focus d.note (v k b) θ)
      (fun k => (seq k).sane b θ)
      (g.strict hn ((g.packs hn _).mpr ⟨ok, on⟩) b θ)
      (fun p => (conv p).mono fun _ h z => h b (_, z.2))
  seed_zero := by rintro _ rfl; exact s.zero
  seed := by rintro _ rfl; exact s.yok

end Hired

/-! ### Optical closure -/

open Lucid Mic Lyre

section
omit [Finite σ] [Office]

omit [Request] [Design] [Forecast] [E.Size] [Head.Flute] in
theorem lifts_rate {i : Type} [Finite i] (r : Clock i → K)
    (h : Clock.LiftsSeq (fun k (_ : K4) => r k)) : LiftsOn r (Clock.lattice _) :=
  h.comp (LiftsOn.id.pair (.const (0 : K4))) (fun _ hx => hx)

variable [ClockTheory]

/-- A scalar Fourier multiplier on one sheet. -/
theorem painted (m : Mode d.i.menu K → KC) (hl : LiftsOn m (Clock.lattice _))
    {w} (h : Clock.Weight d.i.base.plan.range w)
    {f} (hf : Hull.Good f) (ha : d.console.Active d.stop f) :
    let v : Sheet β d.Keys ρ := Scope.paintSheet d.note (fun _ _ k _ => m k) f
    Hull.Good v ∧ d.stop.Loop v ∧
      ∀ k, CartInt k → d.stop.coeff v k = m k • d.stop.coeff f k := by
  intro v
  let F (b) (k) (z) := m k * d.stop.coeff f k b z
  have H (b) : Clock.LiftsSeq (F b) := by
    have hg : Lifts (fun p : Mode d.i.menu K × Site d.Keys ρ =>
        d.stop.line f b p.2 p.1) :=
      (hf b).comp (d.stop.liftsOn_write LiftsOn.id.snd LiftsOn.id.fst) (fun _ _ => trivial)
    exact (hl.comp LiftsOn.id.fst (fun _ hx => hx)).mul (ClockTheory.lifts_mode_seq hg)
  have S (b) : Clock.Supported d.i.base.plan.range (F b) := by
    intro k hk n
    funext z
    have e : d.stop.coeff f k = 0 :=
      Classical.byContradiction fun h => n (ha k hk h).2
    simp only [F, e, Pi.zero_apply, mul_zero]
  have bound := ClockTheory.weight_bounded h
  have band (b) := ClockTheory.band_paint (H b) bound (S b)
  have line (b z) : d.stop.line v b z = fun ξ => Clock.paint (F b) (ξ, z) := by
    funext ξ
    change synthZ (fun k => m k * d.stop.coeff f k b (d.stop.write z ξ))
      (d.stop.dialAt (d.stop.set z.1 ξ)) = _
    simp only [d.stop.coeff_write, d.stop.dialAt_set]
    rfl
  refine ⟨fun b => (band b).lifts.comp
      ((d.stop.liftsOn_dialAt LiftsOn.id.fst).pair LiftsOn.id) (fun _ _ => trivial),
    ?_, ?_⟩
  · intro b z
    rw [line]
    exact (band b).periodic z
  · intro k hk
    funext b z
    rw [Stop.coeff, line]
    exact congrFun (ClockTheory.mode_paint (H b) bound (S b) hk) z

end

namespace Hired
variable {d} {G : d.board.Page} (g : d.Hired G)
include g

variable [Finite ρ] [ClockTheory] [FourierTheory] [IntegrationTheory]
  [HullTheory] [ChirpPair.CloudTheory] [Tensor]

/-- Period weight: a scalar times the period. Allowed because
on a block it is constant or one of our mask primitive multipliers. -/
theorem period_mem {n f} (hn : n ∈ d.a.D)
    (hf : d.console.On d.stop (d.board.read G n) f) (c : KC) :
    d.board.read G n (Scope.paintSheet d.note
      (fun _ _ k _ => c * Mic.period d.i.base.b k) f) := by
  let m k := c * Mic.period d.i.base.b k
  have lift : LiftsOn (Mic.period d.i.base.b) (Clock.lattice _) :=
    lifts_rate _ g.asset.legal.lifts
  have pale := (g.blue hn).toPale
  obtain ⟨good, loop, eq⟩ := d.painted m ((LiftsOn.const c).mul lift.ofK)
    g.asset.legal.weight (pale.crew.good hf.1) hf.2
  apply ((Tensor.ready _ g.frame).pale pale).multiply pale good loop
  intro k _ _
  refine ⟨f, hf.1, ?_⟩
  rcases Mic.period_alike g.register k with ⟨a, ha⟩ | ⟨a, h, z, ha⟩
  · left
    refine ⟨c * a, fun l hl w => (eq l hl).trans ?_⟩
    exact congrArg (· • _) (congrArg (fun x : K => c * x) (ha l hl w))
  · right
    refine ⟨c * a, h, z, fun l hl w => (eq l hl).trans ?_⟩
    apply congrArg (· • _)
    exact (congrArg (fun x : K => c * x) (ha l hl w)).trans (by
      rw [KC.ofK_div, ← mul_div_assoc])

variable [Entry] [LucidTheory]

theorem check_active {n f} (hn : n ∈ d.a.D) (hf : d.console.On d.stop (d.board.read G n) f) :
    Scope.Check d.a.ether (d.board.read G n) d.a.Ω d.note
      (fun _ _ => d.scope) (fun _ _ => d.R) f where
  periodic b θ := (g.fine hn hf b.1 θ b.2).band.periodic
  pass b θ := by
    have xi (η) (x) : d.i.base.xi η x * star (d.i.base.xi η x) = 1 ∧
        Hol (d.i.base.xi η) (disc d.i.base.baseWidth x) :=
      ⟨show 1 * star (1 : KC) = 1 by simp, Hol.const _⟩
    exact (Mic.Glocal.exam g.frame.pos g.asset.armor.issued (fun _ _ x _ => xi _ x)
      (g.fine hn hf b.1 θ b.2)).pass d.i _
  paint := by
    let c := KC.I * ((Mic.gram d.i / 2 : K) : KC)
    refine Scope.weave_paint_sum
      (I := fun _ : Unit => fun _ z => d.i.haze.s z.2)
      (U := fun _ _ _ k _ => c * Mic.period d.i.base.b k)
      g.setUp.ok.hall.fluid
      (fun x h => (g.blue hn).crew.good h)
      (fun _ => g.setUp.ether (Set.mem_insert_of_mem _ rfl))
      (fun _ => g.period_mem hn hf c) ?_
    intro b θ k z _
    rw [Fintype.sum_unique]
    change c * _ * _ = _ * (c * _)
    rw [mul_assoc, mul_left_comm]
    rfl

open Set

theorem optical [ScopeTheory] [RawTheory] [ArcTheory]
    {m} (hm : d.board.Head (d.board.read d.post) m)
    (ha : d.staff.accepts m) :
    d.staff.Optical d.a.hall (d.board.read G) m := by
  have l := g.step.link
  rw [d.pre, d.post_note] at l
  have h₀ {n f} := l.before (d := n) (f := f) (isLowerSet_Iio _) Subset.rfl l.sub
  have h₁ {n f} := l.before (d := n) (f := f) (isLowerSet_Iic _) l.sub Subset.rfl
  have ok := g.setUp.ok.hall
  have ready := fun b =>
    g.setUp.scope g.asset ((Entry.pilot d.i) ▸ (g.setUp.safe g.list hm ha b).gw) b
  refine Scope.axis (a := d.note) (G := d.board.read G)
    (Z := fun _ _ => Mic.zone d.i) (χ := fun _ _ => d.i.haze.χ)
    (M := fun _ _ => 0) (S := fun _ _ => d.scope) (R := fun _ _ => d.R)
    ok.fluid ⟨_, fun _ hn _ hf => g.pre.vigil_read.uniform hn hf⟩
    (fun _ hn _ hf => h₀ hn hf) (fun _ hn _ hf => h₁ hn hf) ok.wide
    (fun b _ => ready b) (fun _ _ _ _ => rfl) ?_ ?_ (d.lifted g.asset)
    g.setUp.clear ?_
  · refine tint.of_backdrop (p := -d.a.hall.ow) ok.fluid g.sound.one
      (g.setUp.ether (Set.mem_insert _ _)) (fun _ _ _ => rfl) ?_
    exact fun b _ hz => (ready b).χ_price _ hz
  · intro i j
    refine tint.of_record (p := -d.a.hall.ow) ok.fluid ((g.sound.stable g.setUp.zero).zero)
      (fun _ => .const 0) (fun _ _ _ => rfl) ?_
    exact fun b _ hz => (ready b).M_price i j _ hz
  · intro n hn f hf fr
    refine Scope.Check.of_proj (g.check_active hn ?_) fr
      (fun _ _ => g.asset.legal.multiplier_zero)
    have hp : d.board.read G n (Sheet.proj d.note f) := by
      rw [Sheet.proj_eq]
      exact (g.sound.stable hn).sub (h₀ hn hf) (h₁ hn hf)
    exact ⟨hp, (g.active_iff hn hp).mpr fun _ => Clocks.only_proj _ _⟩

/-- Finish both vacuum and optical checks. -/
theorem complete [ScopeTheory] [RawTheory] [ArcTheory] [Axis.Theory]
    (s : d.Seed G) : d.Complete := by
  refine ⟨G, g.pre, g.step, ?_⟩
  rw [d.line]
  exact {
    stable := fun _ _ _ _ => rfl
    ok := fun b _ => g.setUp.captain_ok g.asset b
    linear := fun _ _ => d.captain_linear _
    closure := g.closure s
    safe := fun hg ha b _ => by
      have hp := g.setUp.safe g.list hg ha b
      rw [Entry.pilot] at hp
      exact hp
    optical := g.optical }

end Hired

/-! ### Seed check -/

section
omit [Office] [Finite σ]

abbrev noteWave (j : Seat) (b : Cases β ρ) :=
  d.i.seat (d.z b).1 (d.z b).2 j

def attack (j : Seat) (b : Cases β ρ) : GM d.Keys :=
  fun z => d.noteWave j b (d.stop.dialAt z.1, z.2)

theorem focus_attack (j b θ) :
    Clocks.focus d.note (d.attack j b) θ = d.noteWave j b := by
  funext z
  exact congrArg (fun v => d.noteWave j b (v, z.2)) (d.stop.dialAt_set ..)

section
omit [Forecast] [E.Size] [Head.Flute]
open Crown
variable (p : Plan) (g : Single p.cameo.keys p.cameo.colors)
  (v : p.visits) (s : Fin p.cameo.colors → σ)

private theorem thread_zero {n} (h : ∀ j, MI.basis (s j) ≠ n) : g.thread p v s n = 0 :=
  funext fun z => congrFun (g.emit_of_ne s h) (z.1 (p.guestNote v), z.2)

private theorem thread_due (inj : Function.Injective s) (j) :
    g.thread p v s (MI.basis (s j)) = fun z => g.seed j (z.1 (p.guestNote v), z.2) :=
  funext fun z => congrFun (g.emit_basis s inj j) (z.1 (p.guestNote v), z.2)

end

theorem burst_void {n} (h : ∀ j, d.due j ≠ n) :
    (fun b => d.burst b n) = 0 :=
  funext fun b => thread_zero d.plan (d.i.chordWave (d.z b).1 (d.z b).2)
    d.visits d.a.stamps.guest h

theorem burst_due (inj : Function.Injective d.a.stamps.guest) (j : Seat) :
    (fun b => d.burst b (d.due j)) = d.attack j :=
  funext fun b => thread_due d.plan (d.i.chordWave (d.z b).1 (d.z b).2)
    d.visits d.a.stamps.guest inj j

end

namespace Hired
variable {d} {G : d.board.Page} (g : d.Hired G)
include g
variable [Axis.Theory]

theorem yok_zero {n} (hn : n ∈ d.a.D) :
    d.staff.YOK (d.board.read G) n 0 :=
  ⟨fun _ _ => (g.sound.stable hn).zero, fun _ => .zero, fun _ _ =>
    g.asset.armor.issued.calibrated.linear.zeroY⟩

theorem seed
    (heard : ∀ j, d.due j ∈ d.a.D →
      d.console.Part d.stop (d.board.read G (d.due j)) (d.pack (d.attack j)))
    (slice : ∀ j b, d.i.base.plan.Sliced (d.noteWave j b)) :
    d.Seed G where
  zero b := congrFun (d.burst_void (fun _ => MI.basis_ne_zero _)) b
  yok n hn := by
    by_cases h : ∃ j, d.due j = n
    · obtain ⟨j, rfl⟩ := h
      rw [d.burst_due g.setUp.licensed.stamps.guest j]
      obtain ⟨ok, on⟩ := (g.packs hn (d.attack j)).mp (heard j hn)
      exact ⟨ok, on, fun b θ =>
        let f := g.strict hn (heard j hn) b θ
        ⟨f, (d.focus_attack j b θ).symm ▸ slice j b⟩⟩
    · rw [d.burst_void (fun _ e => h ⟨_, e⟩)]
      exact g.yok_zero hn

end Hired
end Deal
end

/-!
## Installing the new clock

The main insertion. We insert in a grammar that currently uses only
slower clocks. The only needed local width condition is a reach
threshold in the room area (along with the standard stronger width of
the palette); we spend width up to the room fee.

The raw ambient algebra uses a set of poses with constant observer
coordinates.
-/

section
namespace Deal

open ZoomCalc Score Octave DSL Lyre D.Geo DSL.Geo Head

variable [Request] [Design] [Forecast] [E.Size] [Zoom] [Flute]
variable {σ β ρ : Type} (d : Deal σ β ρ)

abbrev yards (b : β) := d.i.back ρ (fun p => d.z (b, p))

def sleeve : Sleeve β d.Keys ρ :=
  ⟨Set.Iio d.note, d.i.fee, d.board.w, Console.Breeze d.stop d.yards⟩

def station : Station d.i.menu d.tune β ρ :=
  ⟨d.packet, d.i.room β ρ, d.console, d.stop, d.sleeve, d.live, d.color⟩

theorem here : d.station.Here where
  pre := d.pre
  post := d.post_note
  cut := d.pre.symm
  fee := le_rfl
  shutter _ := fun _ hx => hx.1
  color _ _ := le_rfl

variable [Finite ρ]

namespace SetUp
variable [Office] [Finite σ] {d} (D : d.SetUp)
include D

theorem vault [Agate] : d.i.Vault none d.air :=
  D.credible.vault _ fun _ => D.wax

variable [Camera] [Quay]

theorem proper (b : β) : (d.yards b).Proper :=
  D.credible.backyard.proper _ _ _ trivial (D.wind.uniform b)
    fun _ _ hx => mem_disc.mpr (D.wind.move b (mem_disc.mp hx))

theorem fits : d.console.Fits d.stop d.sleeve d.yards where
  proper := D.proper
  skin _ := rfl
  pre := Set.self_notMem_Iio
  cost := d.i.cost_le
  bulk := D.room.fee
  breeze := rfl

theorem permit (b) : d.i.Permit none (d.yards b) :=
  ⟨D.proper b, rfl, rfl⟩

theorem sliced [Marker] (hi : d.i.base.Issued) (j b) :
    d.i.base.plan.Sliced (d.noteWave j b) := by
  have w := D.credible.warranty (e := none) trivial
  have s := w.bell (D.permit b.1) (d.i.east j) (d.enjoy j)
  have e : d.noteWave j b = fun z =>
      (d.yards b.1).bell d.i.post d.i.parity (d.i.east j) (z.1, b.2, z.2) :=
    funext (d.i.pile_apply _ _ rfl rfl _)
  rw [e]
  exact hi.sliced fun k hk => s.quiet.buzz k hk.1 b.2

theorem prepared [Agate] [HullTheory] [Wash] [Maker] [Company] :
    d.station.Prepared d.board where
  here := d.here
  ok := D.ok
  room := D.room
  framed := D.vault.framed _ trivial D.basis
  calm := D.fits.wax.calm
  earlier q _ h := ⟨_, D.mate q h.1, h.2⟩

variable [Lawn]

/-- The slow side is eligible for insertion: raw admissibility
because of the pose choice and reach inside our room. -/
theorem later : d.station.Later d.board d.post := by
  have cost : d.i.entry ≤ d.i.fee := by xpay d.i.y.pos []
  refine d.here.later cost le_rfl D.at_post D.reach (fun _ h => h) ?_
  intro n hn y hy
  have good : Hull.Good y := fun b => (D.at_post.vigil.uniform hn hy b).lifts
  refine ⟨good, ?_⟩
  intro b θ
  have free := (D.at_post.theory.sound ⊤).free hn hy b d.note
    (show d.note ∈ d.packet.post from d.post_note.symm ▸ Set.self_mem_Iic)
  let v (z) := y b (θ, z)
  have E : d.stop.focus y b θ = fun p => v p.2 :=
    funext fun p => free θ p.1 p.2
  have lifts : Lifts v :=
    (good b).comp ((LiftsOn.const θ).pair LiftsOn.id) (fun _ _ => trivial)
  rw [E]
  apply ((D.proper b).law.stationary _ lifts).mpr
  intro z hz
  obtain ⟨arc, hx, h⟩ := D.credible.backyard.pose ρ hz
  apply (D.reach hn hy (b, (z 0).1) θ _ hx).arc ((Arc.const θ).pair arc)
  rw [disc_prod, disc_prod]
  intro t ht
  refine ⟨mem_disc_self, ?_, (h _ ht).2⟩
  change _ ∈ disc _ (z 0).1
  rw [(h _ ht).1]
  exact mem_disc_self

variable [RawTheory] [Wash]

/-- An active ambient field satisfies the fine mode constraints.
For the breadth condition we need the stripped width on route discs,
not just the crude coat width. -/
theorem fine (hi : d.i.base.Issued) {y}
    (h : d.console.Mild d.sleeve y) (ha : d.console.Active d.stop y)
    (b θ v) : d.i.base.plan.Fine (d.stop.view y b θ v) := by
  have grown := h.breeze.grows b θ
  have coat := D.fits.wax.calm.coat h.breeze
  have hy := RawTheory.focus (h.uniform b) d.note θ
  have hu : UniformZ d.sleeve.bulk (d.stop.view y b θ v) := by
    refine ⟨hy.lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const v).pair LiftsOn.id.snd))
      (fun _ _ => trivial), fun z => ?_⟩
    apply (hy.hol (z.1, v, z.2)).comp (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    simp only [disc_prod]
    exact fun _ hx => ⟨hx.1, mem_disc_self, hx.2⟩
  apply hi.fine hu
  · exact fun x => coat.loop b (θ, v, x)
  · intro k hk x ne
    have hv := ha k hk (fun e => ne (congrFun (congrFun e b) (θ, v, x)))
    exact ⟨hv, coat.face k hv b (θ, v, x) ne⟩
  intro k hk x hx
  have ww : whistle k = 0 :=
    Classical.byContradiction fun e => Bool.false_ne_true
      ((show d.i.base.Legal k from hk.mem).band.2 e)
  have hz : ∀ p, d.i.base.xi (whistle k) p = 1 := fun _ => rfl
  unfold Skin.strip
  simp only [hz, mul_one]
  apply ((D.proper b).law.width_song grown k hk v x hx).mono
  apply disc_anti
  rw [Skin.width, ite_eq_right (fun h => h.2.2 ww)]
  change d.i.y.f * _ ≤ d.i.y.f * _
  xpay d.i.y.pos []

end SetUp

/-! ### Assembling the emissions -/

abbrev ping (l : Leaf d.i.menu) (a b : Fin 4) :=
  Console.shoots d.stop d.yards d.i.post l 1 a b

abbrev emission (j : Seat) (a b : Fin 4) : Sheet β d.Keys ρ :=
  fun v z => d.pack (d.attack j) v z a b

omit [Finite ρ] in
theorem chord (j a b) :
    d.emission j a b = ∑ l ∈ Leaf.batch (d.i.east j),
      (d.i.parity : KC) • (d.ping l a b + star (d.ping l a b)) := by
  funext v z
  change d.i.pile none (d.z (v, z.2.1)).1 _ (d.i.east j) _ a b = _
  rw [d.i.pile_apply (d.yards v) z.2.1 rfl rfl, Yard.bell_apply, Matrix.sum_apply,
    Finset.sum_apply, Finset.sum_apply]
  rfl

/-- A one-color grammar including the marker emissions whenever
we activate. -/
structure Ledger (h : Hue d.i.menu) (J : d.board.Page) : Prop where
  bank : d.station.Bank d.board d.post h J
  marker {q : d.Tickets} : q.Active (d.color h) → ∀ j, d.due j ∈ d.a.D →
    ∀ l ∈ Leaf.batch h, ∀ a b, let f := d.ping l a b
    J q (d.due j) f ∧ J q (d.due j) (star f) ∧ d.stop.mean f = 0 ∧ d.stop.mean (star f) = 0

variable {d}

omit [Finite ρ] in
theorem Ledger.emit {j} {J} (L : d.Ledger (d.i.east j) J) (hj : d.due j ∈ d.a.D)
    {q : d.Tickets} (hq : q.Active (d.color (d.i.east j))) (a b) :
    J q (d.due j) (d.emission j a b) ∧ d.stop.mean (d.emission j a b) = 0 := by
  have s := (L.bank.bulb q hq).sound.stable hj
  rw [chord]
  refine Finset.sum_induction _ (fun f => J q (d.due j) f ∧ d.stop.mean f = 0) ?_
    ⟨s.zero, d.stop.mean_zero⟩ ?_
  · exact fun _ _ hx hy =>
      ⟨s.add hx.1 hy.1, by rw [Stop.mean_add, hx.2, hy.2, add_zero]⟩
  · intro l hl
    obtain ⟨h₁, h₂, h₃, h₄⟩ := L.marker hq j hj l hl a b
    refine ⟨s.smul _ (s.add h₁ h₂), ?_⟩
    have e : d.stop.mean (d.ping l a b + star (d.ping l a b)) = 0 := by
      rw [Stop.mean_add, h₃, h₄, add_zero]
    unfold Stop.mean at e ⊢
    rw [Stop.coeff_smul, e, smul_zero]

section
open Lucid

variable [Office] [Finite σ] [Camera] [Quay] [Lawn] [RawTheory]
  [Wash] [Axis.Theory] [Tensor] [ClockTheory] [FourierTheory] [IntegrationTheory]
  [HullTheory] [ArcTheory] [ChirpPair.CloudTheory] [Entry] [LucidTheory] [ScopeTheory]

/-- Finishing criterion. -/
theorem SetUp.install (D : d.SetUp) (hp : d.station.Prepared d.board)
    (pl : d.i.PriceList) (A : d.i.Asset) (R : d.i.base.b.Register d.i.base.f)
    (sl : ∀ j b, d.i.base.plan.Sliced (d.noteWave j b))
    (books : ∀ h ∈ d.live, ∃ J, d.Ledger h J) : d.Complete := by
  have : Nonempty d.board.Page := ⟨d.post⟩
  choose! J L using books
  obtain ⟨G, g⟩ := Tensor.inserter hp d.post J D.later (fun h hh => (L h hh).bank)
  have H : d.Hired G := {
    setUp := D
    list := pl
    asset := A
    frame := hp.framed
    register := R
    pre := g.at_pre
    step := g.step
    blue hn := g.blue _ _ hn
    fine hn h := D.fine A.issued ((g.warm _).mild hn h.1) h.2 }
  apply H.complete
  apply H.seed _ sl
  intro j hj a b
  let q : d.Tickets := Ticket.fresh _ (d.board.count (d.due j))
  have live : d.i.east j ∈ d.station.live := d.live_east _
  have pos : 0 < d.board.count (d.due j) (d.color (d.i.east j)) := by rw [d.count]; decide
  have active := d.here.active D.ok q hj live pos
  obtain ⟨f, z⟩ := (L _ live).emit hj active a b
  have mem := g.achieve q _ _ hj live pos _ f
  exact ⟨mem, ((H.blue hj).coat mem).active_iff.mpr z⟩

end

section
/-! ### Blank-fuel engines -/

open Unary

omit [Finite ρ]

variable (d)

abbrev pump (h) := Unary.pump d.i.base h d.band

abbrev edgeWidth (h : Hue d.i.menu) := 2.01 * (d.i.y.f * h.band.scale)
abbrev edgeCost := 1000 * d.i.cost

abbrev primed (h) :=
  ((d.pump h).palette d.band).Ready d.air (d.pump h).leg (d.edgeWidth h)
    d.edgeCost 0 (Wx.extra d.i.y) (d.pump h).gap (d.pump h).gap d.band

omit [Flute] in
theorem long {h} (hh : h ∈ d.live) : h.band = 0 := by
  obtain ⟨_, rfl⟩ := hh; rfl

theorem positive {h} (hh : h ∈ d.live) : 0 < (d.pump h).gap := by
  change 0 < d.i.y.f * h.band.gap
  rw [d.long hh, Band.gap_zero]
  xpay d.i.y.pos []

omit [Flute] in
theorem width {h} (hh : h ∈ d.live) : d.edgeWidth h ≤ d.i.entry := by
  unfold edgeWidth
  rw [d.long hh, Band.scale_zero]
  xpay d.i.y.pos []

theorem budget {h} (hh : h ∈ d.live) :
    d.i.entry + d.edgeCost + d.edgeWidth h ≤ (d.pump h).gap := by
  change _ ≤ d.i.y.f * h.band.gap
  unfold edgeWidth
  rw [d.long hh, Band.scale_zero, Band.gap_zero]
  xpay d.i.y.pos []

theorem chirp (R : d.i.base.b.Register d.i.base.f) (h) :
    ExactPrice (-(32 * (d.pump h).gap)) (d.pump h).chirp := by
  change ExactPrice (-(32 * (d.i.base.f * h.band.gap))) (d.i.base.b.chirp h)
  rw [R.chirp, mul_left_comm]
  exact ExactPrice.mon _

omit [Request] [Design] [Forecast] [E.Size] [Flute] in
private theorem lamp [ChartTheory] {w : Wing K} (h : w.chart.Legal) {x}
    (hv : Visible (w.chart.pad x)) : Geo.Lamp w x := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < w.chart.share j x := by
    by_contra! n
    apply not_le_of_gt (show (0 : K) < 1 from one_pos)
    rw [← h.sum_share hv.pos]
    exact Finset.sum_nonpos fun _ _ => n _
  exact ⟨_, (h.light_back hv.pos hj).symm ▸ hv.pos, h.pos_back hv.pos hj⟩

theorem post_cut :
    insert d.stop.note d.sleeve.pre = d.packet.post := by
  change insert d.note (Set.Iio d.note) = _
  rw [d.post_note]
  ext
  exact le_iff_eq_or_lt.symm
end

namespace SetUp

variable [Office] [Finite σ] (D : d.SetUp)
include D

theorem primed [Agate] [HullTheory] {h} (hh : h ∈ d.live) : d.primed h :=
  D.vault.ready _ _ _ (d.long hh) D.band_nonneg le_rfl
    (D.band.trans (by rw [Wx.extra, div_eq_mul_inv]; exact D.wide_low)) D.basis

variable [Maker] [Company]

omit [Finite ρ]

theorem active {h} (hh : h ∈ d.live) {q : d.Tickets} (hq : q.Active (d.color h)) :
    ((d.pump h).palette d.band).Active d.air d.a.D
      (insert d.stop.note d.sleeve.pre) (d.post q) where
  sound := d.post_cut.symm ▸ D.at_post.theory.sound q
  base hc := D.ticket q D.zero hc
  hol hn hy b z :=
    ⟨_, (D.at_post.vigil.uniform hn (D.at_post.theory.mono le_top hn hy) b).hol z⟩
  edge he := by
    apply D.at_post.theory.edge_active hq
    refine ⟨(Set.self_mem_Iic (a := d.packet)), ?_⟩
    change _ ∈ (d.a.palette _).edges
    obtain ⟨_, rfl⟩ := hh
    rw [D.palette]
    exact he

theorem armed [ChartTheory] {h} (hh : h ∈ d.live) {q : d.Tickets}
    (hq : q.Active (d.color h)) (P : d.primed h)
    (R : d.i.base.b.Register d.i.base.f)
    (area : ∀ x, Geo.Lamp (d.i.roll.wing h) x → x ∈ d.i.area) :
    (d.pump h).Armed d.a.D (d.post q) d.air (insert d.stop.note d.sleeve.pre)
      d.band (d.edgeWidth h) d.edgeCost 0 (Wx.extra d.i.y) d.i.entry where
  gap := d.positive hh
  chirp := d.chirp R h
  width := d.width hh
  budget := d.budget hh
  ready := P
  active := D.active hh hq
  reach hn hy b z hv :=
    D.reach hn (D.at_post.theory.mono le_top hn hy) (b, z.2.1) z.1 _
      (area _ (lamp ((P.quality.chart b).legal 0) hv))

end SetUp

omit [Zoom] [E.Size] [Flute] in
private theorem raw {m} {l : Leaf m} (h : l.initial) : l.val ≠ 23 := by
  intro e
  cases hs : solo l.pool <;>
    simp [Leaf.initial, Leaf.Valid, vertexSet, Leaf.gold, hs, e] at h

/-! ### Activating one color -/

namespace SetUp
variable [Office] [Finite σ] (D : d.SetUp)
include D

open Unary

variable [Camera] [Pen.Press] [Heads] [Streams] [HullTheory] [Agate] [Quay]

theorem soil {h} (hh : h ∈ d.live) :
    Soil d.console d.stop d.sleeve d.yards h d.band where
  fits := D.fits
  basis := D.basis
  co := D.vault.coffers h (.inr (d.long hh))
  register := D.credible.receipt.well.register
  balanced := D.credible.receipt.well.ink.balanced
  lanes := D.credible.ready.streams.lanes
  nonneg := D.band_nonneg
  le := le_rfl

variable [Unary] [Marker] [Lawn] [ChartTheory] [Maker] [Company] [Shell]

/-- Manufacture a grammar for this color, admitting the initial markers
(on active tickets). -/
theorem ledger (h) (hh : h ∈ d.live) : ∃ J, d.Ledger h J := by
  let r (q : d.Tickets) := (d.pump h).blank d.a.D (d.post q)
  have s := D.soil hh
  obtain ⟨J, N⟩ := Unary.plant (σ := σ) s
  have p {q : d.Tickets} (hq : q.Active (d.color h)) :
      Packed d.console d.stop d.sleeve h d.band (r q) :=
    s.blank (D.later.cold _) (D.armed hh hq (D.primed hh)
      s.register (D.credible.suite.lamp h))
  exact ⟨fun q => J (r q), {
    bank := {
      bulb _ hq := (N.lights (p hq)).bulb
      mono _ _ _ _ le := by
        intro _ hd _ hf
        exact N.mono ((d.pump h).blank_mono (by intro _ _; exact D.at_post.theory.mono le)) hd hf
    }
    marker := by
      intro q hq j hd l hl a b
      obtain ⟨e, hi⟩ := Leaf.mem_batch.mp hl
      have w := D.credible.warranty (e := none) trivial
      exact (N.lights (p hq)).raw (p hq) e (raw hi) (fun b =>
        w.unit (D.permit b) hi.1 (.inr (e.symm ▸ d.long hh)))
        hd (D.dues j hd q) a b
  }⟩

end SetUp

end Deal
end

/-! ## Issuing -/

section

open ZoomCalc Lucid DSL D.Geo DSL.Geo Head

variable [Request] [Design] [Forecast] [E.Size] [Flute] [Camera] [Pen.Press]
  [Heads] [Streams] [Quay] [Marker] [Wash] [Unary] [Lawn] [Shell] [Agate] [Iris]
  [Axis.Theory] [Tensor] [ClockTheory] [RawTheory] [FourierTheory] [IntegrationTheory]
  [HullTheory] [ArcTheory] [ChirpPair.CloudTheory] [LucidTheory] [ScopeTheory] [ChartTheory]
  [Office] [Maker] [Company] [Entry]

theorem Deal.SetUp.complete [Zoom] {σ β ρ} [Finite σ] [Finite ρ]
    {d : Deal σ β ρ} (D : d.SetUp) : d.Complete :=
  let A := D.credible.asset
  D.install D.prepared D.credible.list A D.credible.receipt.well.register
    (D.sliced A.issued) D.ledger

public theorem broker : Broker where
  list h := h.list
  ready h ha hb hw hz _ := Deal.ready h.list (fun _ D => D.complete) h ha hb hw hz

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.broker

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
