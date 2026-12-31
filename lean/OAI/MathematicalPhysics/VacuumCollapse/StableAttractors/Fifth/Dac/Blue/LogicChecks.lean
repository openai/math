module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicRouting
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayCheck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Build

/-!
# Compositional checks for the DAC blueprint

In addition to circuit validity (`Build`), the compositional check records:

* Timing/interface specifications and frame regularity for routed lines.
* Fixed geometry, high prices, and phase classes admitting the general
  rough cap propagation for computing gates.
* No extra cuts besides outputs and bank cuts.

These specifications go with each part and will also be used in the
operational checks after installation and tuning. For exact phase and
price calibration we have the prescribed mismatches and the target
gains marked on jobs.

Covers primitive parts (§Jobs and §Single rows below; routes are
derived from the relay checks via steering). Next, `Static` covers
composite blocks.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

noncomputable section
open scoped EvRW Price
set_option autoImplicit false

section
open Ep (K)

/-! ## Standard parts -/

section
variable {α β γ : Type*}

/-- Eventually equal to a standard value. -/
def Fixed (x : ℋ α) : Prop := ∃ a : α, Ev (x = a)

namespace Fixed

theorem const (a : α) : Fixed a := ⟨a, Ev.all rfl⟩

theorem congr {x y : ℋ α} (hx : Fixed x) (he : Ev (x = y)) : Fixed y :=
  ⟨hx.choose, by evt [hx.choose_spec, he]; rwa [← he]⟩

theorem map {x : ℋ α} (hx : Fixed x) (f : α → β) : Fixed (f x) := by
  obtain ⟨a, h⟩ := hx
  exact ⟨f a, h.mono (congrArg f)⟩

theorem map₂ {x : ℋ α} {y : ℋ β} (hx : Fixed x) (hy : Fixed y) (f : α → β → γ) :
    Fixed (f x y) := by
  obtain ⟨a, h⟩ := hx
  obtain ⟨b, k⟩ := hy
  exact ⟨f a b, by evt [h, k]; rw [h, k]⟩

theorem finset (s : Finset α) {x : ℋ α} (h : Ev (x ∈ s)) : Fixed x := by
  obtain ⟨a, -, e⟩ := Ev.exists_mem_const s.finite_toSet h
  exact ⟨a, e⟩

theorem finite [Finite α] (x : ℋ α) : Fixed x := Ev.exists_const x

theorem mem {s : ℋ (Finset α)} (hs : Fixed s) {x : ℋ α} (h : Ev (x ∈ s)) : Fixed x := by
  obtain ⟨s, he⟩ := hs
  exact finset s (by evt [h, he]; rwa [← he])

theorem nat {x : ℋ ℕ} {n : ℕ} (h : Ev (x ≤ n)) : Fixed x :=
  finset (Finset.range (n+1)) (h.mono fun h => Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem bd [NormedAddCommGroup α] {x : ℋ α} (hx : Fixed x) : K.Bd 0 x := by
  obtain ⟨a, h⟩ := hx
  exact (K.const_bd a).congr (h.mono Eq.symm)

end Fixed
end

/-! ## Checks -/

variable [Epoch]

/-- Prices in the DAC (outside relay/bank interiors).
Enough margin to discard a term with even *one* extra such input. -/
def hot : Set ℝ := Set.Icc U (12 * U)

/-- DAC-internal signal socket. -/
structure Signal (s : Socket) : Prop where
  zone : s.zone = .dac
  weak : s.strong = false
  price : s.price ∈ hot

/-- Valid feed: socket for signal, price for pump drive. -/
def Feed.Ok : Feed → Prop
  | .signal s => Signal s
  | .pump p _ => p ∈ hot

structure Framed (A : ℋ (Mat 3)) : Prop where
  positive : Ev (Frame A)
  fixed : Fixed A

structure End.Valid (e : ℋ End) : Prop where
  signal : Ev (Signal e.socket)
  frame : Framed e.frame

/-- Route time range. -/
def flexible [Cur] : Set ℤ := Set.Icc (D - 4 * δ) (N * D)

/-- Fixed endpoint geometry, signal prices, ample latency and
moderate decode boost. -/
structure Route.Valid (r : ℋ Route) : Prop where
  src : End.Valid r.src
  dst : End.Valid r.dst
  ticks : Ev (r.ticks ∈ flexible)
  extra : Ev (r.extra ∈ Set.Icc 0 (4 * Ep.ε))

/-- Phase types used (screen with lower linear modulation or slow). -/
def Suitable (ph : ℋ Quad4) : Prop :=
  K.Bd Ep.m ph ∨ ∃ b : ℋ (X 4), K.Bd Ep.m b ∧
    Ev (ph = Quad4.screen Relay.dt (K.val ^ Ep.χ) 0 b)

namespace Job

/-- Price and zone checks. -/
structure Warm [Cur] (j : Job) : Prop where
  feed : ∀ a ∈ j.shape.ins, (j.feed a).Ok
  out : ∀ a ∈ j.shape.outs, Signal (j.out a)
  gain : ∀ k ∈ j.shape.keys,
    j.gate.gainExp k = j.targetGain ∧ j.targetGain ≤ Ep.χ

structure Valid (j : ℋ Job) : Prop where
  warm : Ev j.Warm
  fixed_amp {a : ℋ Addr} : Ev (a ∈ j.shape.ins) → Fixed (j.feed a).amp
  shape : ∃ s : Far.StarGate 3, ∃ l : Addr → Label,
    Far.Clear K s.recipe s.ins s.outs l ∧ Ev (j.shape = s ∧ j.label = l)
  fixed_tx : Fixed j.tx
  tx : Ev (j.tx.Ok ∧ j.tx.d = 0)
  phase (k : ℋ Addr) : Ev (k ∈ j.shape.keys) → Suitable (j.phase k)

end Job

derive_ev Framed, End.Valid, Route.Valid, Suitable, Job.Valid

/-- Every part in this plan checks out. -/
structure Sound (p : ℋ Plan) : Prop where
  route (r : ℋ Route) : Ev (.route r ∈ p) → Route.Valid r
  job (j : ℋ Job) : Ev (.job j ∈ p) → Job.Valid j

def Cuts (l : Layout) (y : Multiset Socket) : Prop :=
  ∀ g ∈ l, g.zone ≠ .bank → ∀ s ∈ g.give, s.cut → s ∈ y

/-- Pre-plug certificate: an open, sound circuit with the given
interface, and no internal non-bank cuts. Positive depth bound to
allow adding bounds in serial composition (`Build.seq_all`). -/
structure Checked (r : ℋ Addr) (x y : ℋ (Multiset Socket)) (d : ℕ) (p : ℋ Plan) :
    Prop where
  build : Build .dac r x y d p.layout
  sound : Sound p
  cuts : Ev (Cuts p.layout y)
  positive : 0 < d

/-! ## Composition -/

lemma Route.Valid.sound {r : ℋ Route} (h : Route.Valid r) : Sound r.plan where
  route s hs := by
    have e : Ev (s = r) := by evt [hs]; simpa [Route.plan] using hs
    evrw [e]
    exact h
  job j hj := False.elim <| Ev.const_iff.mp (by evt [hj]; simp [Route.plan] at hj)

lemma Job.Valid.sound {j : ℋ Job} (h : Job.Valid j) : Sound j.plan where
  job k hk := by
    have e : Ev (k = j) := by evt [hk]; simpa [Job.plan] using hk
    evrw [e]
    exact h
  route r hr := False.elim <| Ev.const_iff.mp (by evt [hr]; simp [Job.plan] at hr)

namespace Sound
variable {p q : ℋ Plan}

lemma subset (hp : Sound p) (hs : Ev (q ⊆ p)) : Sound q :=
  ⟨fun _ h => hp.route _ (by evt [hs, h]; exact hs h),
   fun _ h => hp.job _ (by evt [hs, h]; exact hs h)⟩

lemma add (hp : Sound p) (hq : Sound q) : Sound (p + q) where
  route _ h := (Ev.or_iff.mp (h.mono Multiset.mem_add.mp)).elim (hp.route _) (hq.route _)
  job _ h := (Ev.or_iff.mp (h.mono Multiset.mem_add.mp)).elim (hp.job _) (hq.job _)

lemma sum {ι : Type*} {f : ℋ (ι → Plan)} {s : Finset ι}
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Sound (f i)) : Sound (∑ i ∈ s, f i) where
  route _ hr := by
    obtain ⟨i, hi, hr⟩ := Ev.exists_and.mp (hr.mono Multiset.mem_sum.mp)
    exact (h i hi).route _ hr
  job _ hj := by
    obtain ⟨i, hi, hj⟩ := Ev.exists_and.mp (hj.mono Multiset.mem_sum.mp)
    exact (h i hi).job _ hj

end Sound

section
variable [Cur]

lemma Route.layout_plan (r : Route) : r.plan.layout = r.line.layout := by
  simp [Route.plan, Plan.layout, Part.layout]

lemma Job.layout_plan (j : Job) : j.plan.layout = j.layout := by
  simp [Job.plan, Plan.layout, Part.layout]

lemma Plan.layout_add (p q : Plan) : (p+q).layout = p.layout + q.layout :=
  Multiset.add_bind ..

lemma Plan.layout_sum {ι : Type*} (s : Finset ι) (p : ι → Plan) :
    Plan.layout (∑ i ∈ s, p i) = ∑ i ∈ s, (p i).layout :=
  -- both actions are binds; use monad associativity
  Multiset.bind_assoc

end

namespace Checked
variable {r : ℋ Addr} {x x' y y' w : ℋ (Multiset Socket)} {p q : ℋ Plan} {d d' : ℕ}

lemma mono (h : Checked r x y d p) (hd : d ≤ d') : Checked r x y d' p where
  build := h.build.mono (Ev.all hd)
  positive := h.positive.trans_le hd
  sound := h.sound
  cuts := h.cuts

lemma replace {r' : ℋ Addr} (h : Checked r x y d p)
    (he : Ev (r = r' ∧ x = x' ∧ y = y' ∧ p = q)) : Checked r' x' y' d q where
  build := h.build.of_change (by
    evt [he]; exact ⟨.refl _, he.1, he.2.1, he.2.2.1, le_rfl, by rw [he.2.2.2]⟩)
  sound := h.sound.subset (by evt [he]; intro _ h; rwa [he.2.2.2])
  cuts := by evt [h.cuts, he] with hc he; rwa [← he.2.2.2, ← he.2.2.1]
  positive := h.positive

lemma ports (h : Checked r x y d p) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Checked r x' y' d p :=
  h.replace (by evt [hx, hy]; exact ⟨rfl, hx, hy, rfl⟩)

lemma input (h : Checked r x y d p) (hx : Ev (x = x')) : Checked r x' y d p :=
  h.ports hx (Ev.all rfl)

lemma pair (h : Checked (L r) x y d p) (k : Checked (R r) x' y' d' q) :
    Checked r (x+x') (y+y') (d+d') (p+q) where
  build := by
    simp only [Plan.layout_add]
    exact Build.pair (h.build.mono (Ev.all (by omega))) (k.build.mono (Ev.all (by omega)))
  positive := h.positive.trans_le (by omega)
  sound := h.sound.add k.sound
  cuts := by
    evt [h.cuts, k.cuts] with hc kc
    rw [Plan.layout_add]
    intro g hg hz s hs hcut
    rw [Multiset.mem_add]
    exact (Multiset.mem_add.mp hg).imp
      (fun hm => hc g hm hz s hs hcut)
      (fun hm => kc g hm hz s hs hcut)

/-- Serial, allowing other inputs to the second component. -/
lemma feed (h : Checked (L r) x w d p) (k : Checked (R r) (w+x') y d' q)
    (hw : Ev (FreshWires r w)) :
    Checked r (x+x') y (d+d') (p+q) where
  build := by
    simp only [Plan.layout_add]
    exact Build.seq_all h.build k.build (Ev.all h.positive) hw
  positive := h.positive.trans_le (by omega)
  sound := h.sound.add k.sound
  cuts := by
    evt [h.cuts, k.cuts, hw] with hc kc hw
    rw [Plan.layout_add]
    intro g hg hz s hs hcut
    rcases Multiset.mem_add.mp hg with hm | hm
    · have hm := (hw.2 s (hc g hm hz s hs hcut)).2
      rw [hm] at hcut
      contradiction
    · exact kc g hm hz s hs hcut

lemma seq (h : Checked (L r) x w d p) (k : Checked (R r) w y d' q)
    (hw : Ev (FreshWires r w)) :
    Checked r x y (d+d') (p+q) :=
  (h.feed (k.input (Ev.all (add_zero _).symm)) hw).input (Ev.all (add_zero _))

/-- Fixed finite parallel family. -/
lemma par {ι : Type*} [Encodable ι] (s : Finset ι)
    (f : ℋ (ι → Plan)) (xs ys : ℋ (ι → Multiset Socket))
    (hs : s.Nonempty)
    (h : ∀ i ∈ s, Checked (r.child i) (xs i) (ys i) d (f i)) :
    Checked r (∑ i ∈ s, xs i) (∑ i ∈ s, ys i) d (∑ i ∈ s, f i) := by
  have hi (i : ℋ ι) (hi : Ev (i ∈ s)) :
      Checked (r.child i) (xs i) (ys i) d (f i) := by
    obtain ⟨a, ha, e⟩ := Ev.exists_mem_const s.finite_toSet hi
    apply (h a ha).replace
    evt [e]; rw [e]; simp
  refine ⟨?_, Sound.sum (fun i h' => (hi i h').sound), ?_, (h _ hs.choose_spec).positive⟩
  · simp only [Plan.layout_sum]
    exact Build.par (Small.const _) (fun i h' => (hi i h').build)
  have hc : Ev (∀ i ∈ s, Cuts (f i).layout (ys i)) :=
    Ev.forall_imp.mpr fun i h => (hi i h).cuts
  evt [hc]
  rw [Plan.layout_sum]
  intro g hg hz t ht hcut
  obtain ⟨i, hi, hg⟩ := Multiset.mem_sum.mp hg
  exact Multiset.mem_sum.mpr ⟨i, hi, hc i hi g hg hz t ht hcut⟩

end Checked

/-! ## Freshness -/

section
variable {ι : Type} [Encodable ι] {r : Addr}

omit [Epoch] in
lemma fresh_slot (i : ι) (price : ℝ) (thick := false) : FreshWires r {slot r i price thick} := by
  simp [FreshWires, slot, r.slot_mem]

omit [Epoch] in
lemma fresh_sum (s : Finset ι) (p : ℝ) :
    FreshWires r (∑ i ∈ s, {slot r i p}) := by
  rw [Logic.sum_singletons]
  exact FreshWires.mapped _ _ (fun _ _ => ⟨rfl, rfl⟩)

end

/-! ## Clock and price estimates -/

structure Clock [Cur] : Prop where
  small : Ep.delay δ ∈ Set.Icc Ep.b (2 * Ep.b)
  big : Ep.delay D ∈ Set.Icc (5 * 10^7 * Ep.s) (3 * 10^8 * Ep.s)

lemma tick_delay (b : ℝ) (hb : 0 < b) :
    Ev (Ep.delay ⌈b * Real.log K.val / Ep.Δ⌉ ∈ Set.Icc b (2*b)) :=
  ((Ep.delay.cv_round b).ev (ge_mem_nhds (show b < 2*b by price))).mono fun h =>
    ⟨(Ep.delay.rounded b).1, h⟩

section
variable [Ladder]

lemma clock : Ev Clock := by
  have d : Cv (Ep.delay D) (10^8 * Epoch.num 8000000 * Ep.DB) := by
    refine Cv.congr_ev (cv_const.mul Ep.cv_delay_B) ?_
    evt []
    rw [D, mul_assoc Ep.B, mul_comm Ep.B, Ep.delay.mul]
    norm_num
  exact ((tick_delay Ep.b (by price)).and
    (d.ev (Icc_mem_nhds (by price) (by price)))).mono fun h => ⟨h.1, h.2⟩

lemma u_hot : U ∈ hot := by unfold hot; price

namespace Clock
variable [Cur] (c : Clock)
include c

lemma positive : 0 < δ := by
  rw [← Ep.delay.strictMono.lt_iff_lt, Ep.delay.zero]
  price only [c.small]

lemma large : 4 * δ < D := by
  rw [← Ep.delay.strictMono.lt_iff_lt, Ep.delay.mul]
  price only [c.small, c.big]

lemma D_pos : 0 < D := by
  have := c.positive
  have := c.large
  omega

lemma legal : 1 ≤ Ep.delay δ ∧ Ep.delay δ ≤ 2.05 * Ep.b := by price only [c.small]

lemma fee_range {x : ℝ} (h : x ∈ Set.Icc 0 Ep.χ) : fee x ∈ Set.Icc 0 U := by
  unfold fee
  price only [c.small, h]

lemma fee_hot {x : ℝ} (h : x ∈ Set.Icc 0 Ep.χ) : U + fee x ∈ hot := by
  unfold hot
  price only [c.fee_range h]

lemma high_hot {x : ℝ} (h : x ∈ Set.Icc 0 Ep.χ) : high x ∈ hot := by
  unfold hot high
  price only [c.fee_range h]

lemma timing {l : Relay.Line} (hs : Signal l.input) (hd : Signal l.output)
    (ht : l.ticks ∈ flexible) : l.Timing := by
  constructor
  · apply le_trans _ (Ep.delay.strictMono.monotone ht.1)
    rw [Ep.delay.sub, Ep.delay.mul]
    have hi := hs.price
    have ho := hd.price
    unfold hot at hi ho
    price only [c.small, c.big, hi, ho]
  · apply le_trans (Ep.delay.strictMono.monotone ht.2)
    rw [Ep.delay.mul]
    price only [c.big]

end Clock
end

lemma signal_slot {ι : Type} [Encodable ι] {r : Addr} {i : ι} {p : ℝ}
    {t : Bool} (h : p ∈ hot) : Signal (slot r i p t) := ⟨rfl, rfl, h⟩

section
variable [Ladder] {s : Socket}

private lemma floor {p : ℝ} (h : p ∈ hot) : Zone.dac.floor ≤ p :=
  le_trans (show 800 * Ep.s ≤ U from by price only) h.1

lemma Signal.accept (h : Signal s) : s.Accept .dac :=
  ⟨by rw [h.zone]; exact fun e => (by cases e),
   fun e => (by cases e),
   fun _ => h.zone, fun _ => floor h.price⟩

lemma Signal.upper (h : Signal s) : s.price ≤ Ep.s ^ 2 :=
  h.price.2.trans (by price only)

lemma Signal.emit (h : Signal s) : s.Emit .dac :=
  ⟨h.zone, fun _ => .inl (.inr rfl), by rw [h.weak]; simp,
   le_trans (by price only) h.price.1,
   h.upper, fun _ => floor h.price⟩

lemma Feed.Ok.socket {f : Feed} (h : Feed.Ok f) (i : Addr) :
    (f.socket i).Accept .dac ∧ (f.socket i).strong = false ∧ (f.socket i).price ∈ hot := by
  cases f with
  | signal s =>
    change Signal s at h
    exact ⟨h.accept, h.weak, h.price⟩
  | pump p z =>
    exact ⟨⟨trivial, fun e => (by cases e), fun e => (by cases e), fun _ => floor h⟩, rfl, h⟩

end

omit [Epoch] in
lemma framed_const {A : Mat 3} (h : Frame A) : Framed A :=
  ⟨Ev.all h, .const _⟩

omit [Epoch] in
lemma Fixed.tx {t : ℋ Tx} (hf : Fixed t) (ho : Ev t.Ok) : TxValid t :=
  ⟨ho, (hf.map Tx.A).bd, (hf.map (fun t => t.A.inv)).bd, (hf.map Tx.d).bd⟩

/-! ## Route validity and checking -/

def Route.w [Cur] (r : Route) :=
  steer r.src.frame r.dst.frame r.line.count

namespace Route.Valid
variable [Ladder] {r : ℋ Route}

lemma timing (h : Route.Valid r) : Ev r.line.Timing := by
  evt [clock, h.src.signal, h.dst.signal, h.ticks] with c hs hd ht
  exact c.timing hs hd ht

lemma count (h : Route.Valid r) :
    Ev (3 ≤ r.line.count ∧ r.line.count ≤ Relay.maxCount) :=
  h.timing.mono r.line.count_bounds

lemma fixed_count (h : Route.Valid r) : Fixed r.line.count :=
  Fixed.nat (Ev.and_iff.mp h.count).2

lemma fixed_w (h : Route.Valid r) : Fixed r.w :=
  (h.src.frame.fixed.map₂ h.dst.frame.fixed steer).map₂ h.fixed_count (fun f => f)

lemma joins (h : Route.Valid r) : Ev (Joins r.src.frame r.dst.frame r.line.count r.w) := by
  evt [h.src.frame.positive, h.dst.frame.positive, h.count] with hs hd hc
  exact steer_joins hs hd hc.1

lemma good (h : Route.Valid r) : Relay.Good r.line where
  timing := h.timing
  ends := by
    evt [h.src.signal, h.dst.signal, h.extra] with hs hd he
    change Relay.Ends r.src.socket r.dst.socket r.extra
    exact ⟨hd.zone.symm ▸ hs.accept, hs.weak, hs.upper,
      by rw [hd.zone]; nofun, hd.zone.symm ▸ hd.emit, by price only [he]⟩
  cfg n hn := by
    have fn : Fixed n := Fixed.nat (n := Relay.maxCount)
      (by evt [hn, h.count] with hn hc; exact hn.le.trans hc.2)
    have fc : Fixed (r.line.cfg n) :=
      h.fixed_w.map₂ fn (fun w i => config (w i))
    exact ⟨Relay.valid_basic.fixed, Relay.valid_basic.τ, Relay.valid_basic.positive,
      Relay.valid_basic.gap,
      (fc.map Relay.Config.tx).tx (h.joins.mono fun h => h.1 n),
      Ev.all rfl, fc.map Relay.Config.amp⟩

/-- Static checks of a routed relay, including its pump banks. -/
lemma checked (h : Route.Valid r) :
    Checked r.region {r.src.socket} {r.dst.socket} Relay.depth r.plan where
  build := by
    simp only [Route.layout_plan]
    apply h.good.pass.build.scope_mono
    evt [h.dst.signal] with hd
    change r.dst.socket.zone.Sub _
    rw [hd.zone]
    exact .refl _
  sound := h.sound
  positive := by price only
  cuts := by
    evt [h.good.pass.nonBank] with hn
    rw [Route.layout_plan]
    intro g hg hz s hs hc
    obtain ⟨n, hlt, rfl⟩ := hn g hg hz
    rw [Relay.Hop.give, Multiset.mem_singleton] at hs
    change s = r.line.station (n+1) at hs
    subst s
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with ht | he
    · rw [r.line.station_ne_cut (by omega) ht] at hc
      contradiction
    rw [show n+1 = _ from he, r.line.station_last (by omega)]
    exact Multiset.mem_singleton_self _

end Route.Valid

end

/-!
## Jobs

Assembly and checks of computing stars with their drives;
the single-row shape.
-/

section
open Ep (K)

namespace Feed

def price : Feed → ℝ
  | .signal s => s.price
  | .pump p _ => p

def inputs : Feed → Multiset Socket
  | .signal s => {s}
  | .pump .. => 0

lemma price_socket (f : Feed) (a : Addr) : (f.socket a).price = f.price := by
  cases f <;> rfl

end Feed

namespace Job

variable (j : Job)

/-- External inputs of this job. -/
def inputs : Multiset Socket :=
  ∑ a ∈ j.shape.ins, (j.feed a).inputs

def outputs : Multiset Socket :=
  ∑ a ∈ j.shape.outs, {j.out a}

def internalPorts : Multiset Socket :=
  ∑ a ∈ j.pumps, {j.socket a}

lemma mem_pumps (a : Addr) :
    a ∈ j.pumps ↔ a ∈ j.shape.ins ∧ (j.feed a).driven :=
  Finset.mem_filter

lemma pump_data {a : Addr} (ha : a ∈ j.pumps) :
    (j.socket a).id = j.region.slot a ∧
      (j.socket a).cut = false ∧ (j.socket a).zone = .bank := by
  have h := ((j.mem_pumps _).mp ha).2
  unfold socket
  cases he : j.feed a with
  | signal => rw [he] at h; cases h
  | pump => exact ⟨rfl, rfl, rfl⟩

lemma fresh : FreshWires j.region j.internalPorts := by
  rw [internalPorts, Logic.sum_singletons]
  exact FreshWires.mapped _ _ (fun _ h => ⟨(j.pump_data h).1, (j.pump_data h).2.1⟩)

lemma price (a : Addr) : (j.socket a).price = (j.feed a).price :=
  Feed.price_socket ..

section
variable [Epoch] [Cur]

lemma zone : j.gate.zone = .dac := rfl
lemma ins : j.gate.ins = j.shape.ins := rfl
lemma outs : j.gate.outs = j.shape.outs := rfl
lemma consumes : j.gate.consumes = j.socket := rfl
lemma emits (a : Addr) : j.gate.emits a = .link (j.out a) δ := rfl
lemma sends : j.gate.sends = j.out := rfl
lemma shift (a : Addr) : j.gate.shift a = δ := rfl
lemma row : j.gate.recipe.row = j.shape.row := rfl

lemma links : j.gate.links = j.shape.outs := by simp [Gate.links, outs, emits, sends, shift]

lemma not_printing (a : Addr) : ¬ j.gate.Printing a := by
  simp [Gate.Printing, Gate.Prints, emits]

lemma take : j.gate.take = j.internalPorts + j.inputs := by
  rw [Gate.take, ins, consumes, ← Logic.sum_singletons, inputs, internalPorts,
      pumps, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold socket
  cases j.feed a <;> simp [Feed.socket, Feed.driven, Feed.inputs]

lemma give : j.gate.give = j.outputs := by
  rw [Gate.give, links, sends, outputs, Logic.sum_singletons]

lemma gate_mem : j.gate ∈ j.layout := by simp [layout]

lemma bank_le {a : Addr} (ha : a ∈ j.pumps) : j.bank a ≤ j.layout :=
  (Finset.single_le_sum (f := j.bank) (fun _ _ => Multiset.zero_le _) ha).trans le_self_add

lemma gain_of_fee (k : Addr) (x : ℝ) :
      (j.feed (j.shape.leaf k 0)).price +
      (j.feed (j.shape.leaf k 1)).price +
      (j.feed (j.shape.leaf k 2)).price =
        (j.out (j.shape.out k)).price + fee x →
    j.gate.gainExp k = x := by
  have e : j.gate.rowInputs k =
      ∑ i, (j.socket (j.shape.leaf k i)).price := rfl
  simp only [Gate.gainExp, sends, shift, e, Fin.sum_univ_three, price,
    row, Far.StarGate.row, fee]
  intro h
  linarith only [h]

end

variable [Epoch]

lemma warm_of_rows [Cur]
    (h : ∀ k ∈ j.shape.keys,
      (∀ i, (j.feed (j.shape.leaf k i)).Ok) ∧ Signal (j.out (j.shape.out k)) ∧
      j.gate.gainExp k = j.targetGain ∧ j.targetGain ≤ Ep.χ) :
    j.Warm where
  feed _ ha := by
    obtain ⟨k, hk, i, rfl⟩ := j.shape.mem_ins.mp ha
    exact (h k hk).1 i
  out _ ha := by
    obtain ⟨k, hk, rfl⟩ := j.shape.mem_outs.mp ha
    exact (h k hk).2.1
  gain k hk := (h k hk).2.2

namespace Warm

variable [Ladder] [Cur] {j : Job}

lemma prices (h : j.Warm) {a : Addr} (ha : a ∈ j.shape.ins) :
    (j.socket a).Accept .dac ∧ (j.socket a).strong = false ∧ (j.socket a).price ∈ hot :=
  (h.feed _ ha).socket _

lemma discipline (h : j.Warm) (c : Clock) : j.gate.Discipline where
  input _ ha := (h.prices ha).1
  output _ ha := (h.out _ (j.links ▸ ha)).emit
  detect e := by cases e
  detector_weak e := by cases e
  prints a i e := False.elim (j.not_printing a ⟨i, e⟩)
  print_unique a _ e := False.elim (j.not_printing a e)
  printer_weak a e := False.elim (j.not_printing a e)
  pump _ _ ha e := False.elim (Bool.false_ne_true ((h.prices ha).2.1.symm.trans e))
  row_weak _ k hk := ⟨(0 : Fin 3), (h.prices (j.shape.leaf_mem hk 0)).2.1⟩
  delay _ _ := c.legal
  price k hk _ _ he := by
    subst_vars
    have g := le_of_eq_of_le (h.gain k hk).1 (h.gain k hk).2
    simp only [Gate.gainExp] at g
    linarith only [g, show Ep.χ + Ep.a - 1 ≤ rowSlack from by price only]

end Warm
end Job

variable [Epoch]

lemma Suitable.bd [Ladder] {p : ℋ Quad4} (h : Suitable p) : K.Bd Ep.χ p := by
  have hm : Ep.m ≤ Ep.χ := by price only
  rcases h with h | ⟨b, hb, he⟩
  · exact h.mono hm
  exact (Logic.screen_bd (K.const_bd _) (hb.mono hm)).congr (he.mono Eq.symm)

namespace Job.Valid
variable {j : ℋ Job}

lemma fixed_shape (h : Job.Valid j) : Fixed j.shape := by
  obtain ⟨s, _, _, e⟩ := h.shape
  exact ⟨s, (Ev.and_iff.mp e).1⟩

lemma fixed_label (h : Job.Valid j) : Fixed j.label := by
  obtain ⟨_, l, _, e⟩ := h.shape
  exact ⟨l, (Ev.and_iff.mp e).2⟩

lemma fixed_key (h : Job.Valid j) {k : ℋ Addr} (hk : Ev (k ∈ j.shape.keys)) :
    Fixed k := (h.fixed_shape.map _).mem hk

lemma pumps_small (h : Job.Valid j) : Small j.pumps.card := by
  obtain ⟨s, e⟩ := h.fixed_shape
  have hb : Ev (j.pumps.card ≤ s.ins.card) := by
    evt [e]
    rw [← e]
    exact Finset.card_filter_le ..
  exact (Fixed.nat hb).map (Nat.cast (R := ℝ)) |>.bd

variable [Ladder]

/-- Fixed geometry and target phases give a valid gate with the desired mismatches. -/
lemma gate_mismatch (h : Job.Valid j) :
    GateValid j.gate ∧ Ev (∀ k ∈ j.shape.keys, j.gate.mismatch k = (j.phase k).eval) := by
  obtain ⟨s, l, clear, e⟩ := h.shape
  have h' := Logic.fixed_star s l j.phase j.tx j.gate
    (by evt [e]; rw [← e.1, ← e.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩)
    clear (h.fixed_tx.tx (Ev.and_iff.mp h.tx).1)
    (fun k hk => (h.phase k (by evt [e, hk]; rwa [e.1])).bd)
    (by evt []; rw [Job.zone]; nofun)
    (Ev.all (Job.not_printing _))
    (by evt [h.warm, clock] with hw c; exact hw.discipline c)
  exact ⟨h'.1, by evt [e, h'.2]; rwa [e.1]⟩

lemma gate (h : Job.Valid j) : GateValid j.gate :=
  h.gate_mismatch.1

lemma mismatch (h : Job.Valid j) :
    Ev (∀ k ∈ j.shape.keys, j.gate.mismatch k = (j.phase k).eval) :=
  h.gate_mismatch.2

lemma pump (h : Job.Valid j) {a : ℋ Addr} (ha : Ev (a ∈ j.pumps)) :
    Master.Valid (j.socket a) (j.target a) := by
  have hai : Ev (a ∈ j.shape.ins) := ha.mono (fun ha => ((j.mem_pumps a).mp ha).1)
  obtain ⟨z, e⟩ := h.fixed_amp hai
  refine ⟨ha.mono (fun ha => (j.pump_data ha).2.2),
    ha.mono (fun ha => (j.pump_data ha).2.1), ?_, ?_,
    Logic.gaussian_rapid _ z (by evt [e]; rw [← e]; rfl)⟩
  · evt [h.warm, hai] with hw hai
    exact le_trans (by price only) (hw.prices hai).2.2.1
  · evt [h.warm, hai] with hw hai
    exact (hw.prices hai).2.2.2.trans (by price only)

lemma bank_build (h : Job.Valid j) :
    Build .bank (L j.region) 0 j.internalPorts Master.depth (∑ a ∈ j.pumps, j.bank a) :=
  (Build.par (inputs := fun _ => 0) (outputs := fun a => {j.socket a})
    h.pumps_small (fun _ ha => Master.build _ _ _ (h.pump ha))).ports_congr
    (by evt []; simp) (Ev.all rfl)

lemma nonBank (h : Job.Valid j) :
    Ev (∀ g ∈ j.layout, g.zone ≠ .bank → g = j.gate) := by
  evt [h.bank_build.scope] with hs
  intro g hg hz
  rcases Multiset.mem_add.mp hg with hg | hg
  · have h := hs g hg
    revert h hz
    cases g.zone <;> simp [Zone.Sub]
  exact Multiset.mem_singleton.mp hg

/-- Static checks of one job, including its pump banks. -/
lemma checked (h : Job.Valid j) :
    Checked j.region j.inputs j.outputs Relay.depth j.plan where
  build := by
    have g : Build .dac (R j.region) (j.internalPorts + j.inputs) j.outputs 1 {j.gate} :=
      (Build.singleton h.gate (Ev.all (Zone.Sub.refl _)) (Ev.all (Addr.self_mem_tree _)))
        |>.ports_congr (Ev.all j.take) (Ev.all j.give)
    refine (Build.seq_all (h.bank_build.scope_mono (by evt []; trivial)) g
      (by evt []; unfold Master.depth; price only) (Ev.all j.fresh)).of_change ?_
    evt []
    refine ⟨.refl _, rfl, zero_add _, rfl, ?_, j.layout_plan.symm⟩
    unfold Master.depth
    price only
  positive := by price only
  sound := h.sound
  cuts := by
    evt [h.nonBank] with hn
    rw [Job.layout_plan]
    intro g hg hz s hs _
    rw [hn g hg hz, j.give] at hs
    exact hs

end Job.Valid

end

open Ep (K)

/-! ## Row checks for job construction -/

section
variable [Epoch]

structure Feed.Valid (f : ℋ Feed) : Prop where
  ok : Ev f.Ok
  amp : Fixed f.amp

lemma Feed.Valid.signal {s : ℋ Socket} (hs : Ev (Signal s)) : Valid (.signal s) :=
  ⟨hs, Fixed.const 1⟩

lemma Feed.Valid.pump {p : ℋ ℝ} {a : ℋ ℂ} (hp : Ev (p ∈ hot)) (ha : Fixed a) :
    Valid (.pump p a) := ⟨hp, ha⟩

/-- Pricing and profile checks on the feeds, output and phase of a row. -/
structure Quote (x y z : ℋ Feed) (o : ℋ Socket) (ph : ℋ Quad4) (gain : ℋ ℝ) : Prop where
  leaf0 : Feed.Valid x
  leaf1 : Feed.Valid y
  leaf2 : Feed.Valid z
  signal : Ev (Signal o)
  phase : Suitable ph
  cap : Ev (gain ≤ Ep.χ)
  prices : Ev (x.price + y.price + z.price = o.price + fee gain)

def Job.Quotes (j : ℋ Job) (k : ℋ Addr) :=
  Quote (j.feed (j.shape.leaf k 0)) (j.feed (j.shape.leaf k 1))
    (j.feed (j.shape.leaf k 2)) (j.out (j.shape.out k)) (j.phase k) j.targetGain

derive_ev Feed.Valid, Quote, Job.Quotes

/-- Check a job by checking each row, in a fixed clear geometry. -/
lemma Job.checked [Ladder] (j : ℋ Job)
    {s : Far.StarGate 3} {l : Addr → Label} {t : Tx}
    (hc : Far.Clear K s.recipe s.ins s.outs l)
    (ht : t.Ok) (hd : t.d = 0)
    (fixed : Ev (j.shape = s ∧ j.label = l ∧ j.tx = t))
    (rows : ∀ k ∈ s.keys, Job.Quotes j k) :
    Checked j.region j.inputs j.outputs Relay.depth j.plan := by
  simp only [Ev.and_iff] at fixed
  obtain ⟨hs, hl, htx⟩ := fixed
  have rows (k : ℋ Addr) (hk : Ev (k ∈ j.shape.keys)) : Job.Quotes j k := by
    have hx : Ev (k ∈ s.keys) := by evt [hs, hk]; rwa [← hs]
    obtain ⟨_, mem, e⟩ := Ev.exists_mem_const s.keys.finite_toSet hx
    evrw [e]
    exact rows _ mem
  have leaf (k : ℋ Addr) (hk : Ev (k ∈ j.shape.keys)) (i : Fin 3) :
      Feed.Valid (j.feed (j.shape.leaf k i)) := by
    fin_cases i
    · exact (rows k hk).leaf0
    · exact (rows k hk).leaf1
    · exact (rows k hk).leaf2
  apply Job.Valid.checked
  refine ⟨?_, ?_, ⟨_, _, hc, Ev.and_iff.mpr ⟨hs, hl⟩⟩,
    ⟨_, htx⟩, (by evt [htx]; rw [htx]; exact ⟨ht, hd⟩), fun k hk => (rows k hk).phase⟩
  · refine Ev.mono ?_ j.warm_of_rows
    refine Ev.forall_imp.mpr fun k hk => ?_
    have q := rows k hk
    simp only [Ev.and_iff, Ev.forall_finite]
    exact ⟨fun i => (leaf k hk i).ok, q.signal, q.prices.mono (j.gain_of_fee _ _), q.cap⟩
  · intro a ha
    obtain ⟨k, hk, h⟩ := Ev.exists_and.mp (ha.mono j.shape.mem_ins.mp)
    obtain ⟨i, e⟩ := Ev.exists_finite.mp h
    exact (leaf k hk i).amp.congr (by evt [e]; rw [e])

end

/-! ## Single rows -/

section
variable (r : Addr) (x y z : Feed) (o : Socket) (ph : Quad4) (g : ℝ) (t : Tx)

lemma single_inputs :
    (single r x y z o ph g t).inputs = x.inputs + y.inputs + z.inputs := by
  have a : Relay.leaf 0 ∉ ({Relay.leaf 1, Relay.leaf 2} : Finset Addr) := by decide
  have b : Relay.leaf 1 ∉ ({Relay.leaf 2} : Finset Addr) := by decide
  have h : (single r x y z o ph g t).shape.ins = {Relay.leaf 0, Relay.leaf 1, Relay.leaf 2} :=
    Relay.shape_ins
  rw [Job.inputs, h, Finset.sum_insert a, Finset.sum_insert b, Finset.sum_singleton, add_assoc]
  rfl

lemma single_outputs : (single r x y z o ph g t).outputs = {o} := by
  have h : (single r x y z o ph g t).shape.outs = {Relay.row.out} := Relay.shape_outs
  rw [Job.outputs, h, Finset.sum_singleton]
  rfl

end

private lemma singleton_cond :
    Ev (∃ i, Relay.shape.keys = {i} ∧ Relay.shape.collision Relay.basic.label i = Relay.model) :=
  Ev.all ⟨[], rfl, Relay.basic.collision⟩

lemma singleton_pair (a b : ℋ Addr) (ha : Ev (a ∈ Relay.shape.ins))
    (hb : Ev (b ∈ Relay.shape.outs)) :
    Far.PairGap K Relay.shape.recipe (Relay.shape.ins ∪ Relay.shape.outs) Relay.basic.label a b :=
  (Far.StarGate.singleton Relay.generic_model singleton_cond).2 a b ha hb

variable [Epoch]

/-- Static checks of a `single` job, given one quote and the desired
multiset of signal inputs. -/
lemma single_checked [Ladder] {r : ℋ Addr} {x y z : ℋ Feed}
    {o : ℋ Socket} {ph : ℋ Quad4} {g : ℋ ℝ} {t : Tx}
    {ins : ℋ (Multiset Socket)}
    (ht : t.Ok) (hd : t.d = 0)
    (he : Ev (x.inputs + y.inputs + z.inputs = ins))
    (h : Quote x y z o ph g) :
    Checked r ins {o} Relay.depth (single r x y z o ph g t).plan := by
  refine (Job.checked (single r x y z o ph g t)
    (Far.StarGate.singleton Relay.generic_model singleton_cond).1 ht hd
    (Ev.all ⟨rfl, rfl, rfl⟩) ?_).ports
    (he.mono ((single_inputs ..).trans ·)) (Ev.all (single_outputs ..))
  intro k hk
  have : k = [] := Finset.mem_singleton.mp hk
  subst k
  exact h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
