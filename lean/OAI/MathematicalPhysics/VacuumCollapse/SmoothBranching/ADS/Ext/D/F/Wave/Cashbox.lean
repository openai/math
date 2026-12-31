module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Stock

/-!
# The high cashbox

Working range and algebra of reticketing the broader stock;
the toll account attached to an actual solution during the
final restoration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open scoped XPay
open Pict Fees

section Bounds
variable (b : House)

abbrev ceiling := b.c.m.v 241.4
abbrev factor := b.c.m.v 241.3
abbrev rise := b.c.m.v 241.36
abbrev pen := b.c.m.v 241.37

theorem houseSize_le : houseSize b ≤ ceiling b :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

theorem houseSize_rise : houseSize b ≤ rise b :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

theorem rise_pen : rise b ≤ pen b :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

theorem pen_le : pen b ≤ ceiling b :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

theorem rise_ceiling : rise b ≤ ceiling b := (rise_pen b).trans (pen_le b)

theorem factor_pos : 1 ≤ factor b := b.c.m.pos (by decide +kernel)

theorem factor_le : ceiling b * factor b ≤ high b := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  xpay []

theorem ceiling_le : ceiling b ≤ high b :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

theorem high_wall : high b ≤ b.c.wall :=
  (b.c.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

variable {b}

theorem depth_factor (v : b.Lawful) : b.z.year.depth ≤ factor b := by
  apply (Nat.cast_le (α := ℝ)).mp
  xpay [v.pages]

theorem rise_factor (b : House) : rise b * factor b ≤ pen b := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  xpay []

theorem blank_depth (v : b.Lawful) : b.blank.cap = b.z.year.depth := (v.mint .emit).cap

theorem cap_depth (v : b.Lawful) : b.active.cap = b.z.year.depth := (v.mint .fan).cap

theorem payload_rise {σ : Type} [Finite σ] (v : b.Lawful)
    {d : Index b.c σ} (hd : d.size ≤ b.blank.cap) :
    payload d ≤ rise b := by
  rw [blank_depth v] at hd
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  xpay [v.pages]

variable {u : Fan.Ash b.active} {f : Gateway}

theorem Compatible.emit (e : Compatible b u f) : f.c.emit = b.frame .emit :=
  congrArg Chance.emit e.chance

theorem Compatible.payload_rise (e : Compatible b u f) (v : b.Lawful)
    {d : RowID b f} (hd : d.size ≤ b.blank.cap) :
    payload d ≤ rise b := by
  unfold RowID at d
  revert d
  rw [e.chance]
  exact fun h => Wave.payload_rise v h

theorem Compatible.high_wall (e : Compatible b u f) : high b ≤ f.c.wall := by
  rw [e.chance]
  exact Wave.high_wall b

end Bounds

variable (b : House) (u : Fan.Ash b.active) (f : Gateway)

abbrev credit := b.c.f * b.c.m.v 232.09
abbrev receipt (v : Wire b.active (Fin 2)) (i : b.active.Slot) : Sweep.Score :=
  fun z => v z.1 i z.2

structure Fund (n : ℕ) (g : TLine) (v : Wire b.active (Fin 2)) : Prop where
  bed : b.Bed .emit g
  voice : b.Voice v
  increment : Packet f n (g - clean b u)
  wires (i) : Patch f n (receipt b v i)
  price : Price (credit b) (g - clean b u)

structure Chord (n : ℕ) (y : TLine) : Prop where
  packet : Packet f n y
  real : Pict.Pair y y
  width : Width b.c.F75 y

structure Note (n : ℕ) (s : TLine) : Prop where
  packet : Packet f n s
  real : Pict.Pair s s
  width : Width b.blank.w s

variable {b u f}
section
variable {n m : ℕ} {F G : TLine}

theorem Chord.note (h : Chord b f n F) [RawTheory] (v : b.Lawful) :
    Note b f n F :=
  ⟨h.packet, h.real, h.width.mono (v.w .emit)⟩

theorem Chord.mono (h : Chord b f m F) (wf : f.Won)
    (hn : n ≤ f.c.wall) (hm : m ≤ n) : Chord b f n F :=
  ⟨h.packet.mono wf hn hm, h.real, h.width⟩

theorem Note.shape (h : Note b f n F) (e : Compatible b u f) :
    b.Shape .emit F where
  symm := h.packet.symm
  real := h.real
  sync := e.emit ▸ h.packet.sync
  width := h.width
  fresh := e.emit ▸ h.packet.fresh

theorem Note.mono (h : Note b f m F) (wf : f.Won)
    (hn : n ≤ f.c.wall) (hm : m ≤ n) : Note b f n F :=
  ⟨h.packet.mono wf hn hm, h.real, h.width⟩

theorem Fund.mono {g v} (h : Fund b u f m g v) (wf : f.Won)
    (hn : n ≤ f.c.wall) (hm : m ≤ n) : Fund b u f n g v :=
  ⟨h.bed, h.voice, h.increment.mono wf hn hm, fun i => (h.wires i).mono wf hn hm, h.price⟩

variable [RawTheory]

theorem Chord.add (a : Chord b f n F) (c : Chord b f n G) : Chord b f n (F + G) :=
  ⟨a.packet.add c.packet, a.real.add c.real, a.width.add c.width⟩

theorem Chord.sub (a : Chord b f n F) (c : Chord b f n G) : Chord b f n (F - G) :=
  ⟨a.packet.sub c.packet, a.real.sub c.real, a.width.sub c.width⟩

theorem Note.add (a : Note b f n F) (c : Note b f n G) : Note b f n (F + G) :=
  ⟨a.packet.add c.packet, a.real.add c.real, a.width.add c.width⟩

theorem Note.sub (a : Note b f n F) (c : Note b f n G) : Note b f n (F - G) :=
  ⟨a.packet.sub c.packet, a.real.sub c.real, a.width.sub c.width⟩

end

variable (b u f) in
structure Account (s : Slipway b f) (P : Shelf) : Prop
    extends Equipped b u, Compatible b u f, Gateway.Usable f, Stores b u f s P where
  ledger : b.Account

namespace Account

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x

theorem calendar : Fees.Calendar f.c b.z.year := by
  rw [x.chance]
  exact ⟨x.lawful.pages, x.lawful.fee⟩

theorem rise_payload {d : RowID b f} (hd : d.size ≤ b.blank.cap) : payload d ≤ rise b :=
  x.toCompatible.payload_rise x.lawful hd

theorem payload2 {d : RowID b f} (hd : d.size ≤ b.blank.cap) :
    2 * Fees.payload d ≤ f.c.wall :=
  x.calendar.payload_wall (by simpa only [blank_depth x.lawful] using hd)

theorem payload_wall {d : RowID b f} (hd : d.size ≤ b.blank.cap) : Fees.payload d ≤ f.c.wall :=
  Nat.le_trans (by omega) (x.payload2 hd)

theorem invoice : s.Invoice := x.ledger.slate.invoice x.plan.ready

theorem entry_ok : b.Entry .emit (entry b u) := x.plan.entry

theorem blank_width : b.blank.w = b.c.f * ADS.c 190 :=
  (x.lawful.mint .emit).w.trans (by rw [show b.z.year.x = _ from x.lawful.fee])

theorem blank_fee : b.blank.fee = b.c.f * ADS.c 195 :=
  (x.lawful.mint .emit).fee.trans (by rw [show b.z.year.x = _ from x.lawful.fee])

end Account

/-! ## Folding the stock -/

/-- Spending `n` credits per degree. -/
def fold (P : Shelf) (n : ℕ) : Shelf := fun d => P (tick (d.size * n))

namespace Account

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x
variable {n : ℕ}

theorem depth_high (hn : n ≤ ceiling b) {a} (ha : a ≤ b.z.year.depth) :
    a * n ≤ high b := by
  rw [mul_comm]
  exact (Nat.mul_le_mul hn (ha.trans (depth_factor x.lawful))).trans (factor_le b)

theorem cash_bank (hn : n ≤ ceiling b) :
    b.active.air.Bank lens b.z.year.depth (fold P n) where
  sound := x.bank.charge _ (by rw [MI.size_zero, zero_mul])
    (by intros; rw [MI.size_add, add_mul]) (MI.down_size _) fun _ hd => x.depth_high hn hd
  mono h hh := x.bank.raise (Nat.mul_le_mul_right n (MI.size_mono h)) (x.depth_high hn hh)

theorem cash_active (hn : n ≤ ceiling b) :
    b.active.air.Bank lens b.active.cap (fold P n) := by
  rw [cap_depth x.lawful]
  exact x.cash_bank hn

theorem cash_blank (hn : n ≤ ceiling b) :
    b.blank.air.Bank lens b.blank.cap (fold P n) := by
  rw [blank_depth x.lawful]
  have w := x.cash_bank hn
  exact
    { mono := fun h hh => w.mono h hh
      sound := {
        toAlg := w.sound.toAlg
        signal := fun h => w.sound.signal (x.blank_cue h)
        echo := fun h => w.sound.echo (x.lawful.blank_move h)
        translate := w.sound.translate } }

theorem tape_clean (hn : n ≤ high b) (dn : houseSize b ≤ n) :
    Taped P (tick n) (clean b u) := fun i j =>
  x.bank.raise dn hn (x.bed i j)

theorem tape_packet (hn : n ≤ high b) {F} (h : Packet f n F) :
    Taped P (tick n) F := fun i j =>
  x.patch (by simpa using hn) (by rw [tick_size]; exact h.patch i j)

theorem tape_metric (hn : n ≤ high b) (dn : houseSize b ≤ n)
    {g v} (h : Fund b u f n g v) :
    Taped P (tick n) g := by
  have t := x.tape_packet hn h.increment
  simpa using Taped.add (x.bank.stable hn) t (x.tape_clean hn dn)

theorem tape_receipt (hn : n ≤ high b) {g v} (h : Fund b u f n g v) (i) :
    P (tick n) (fun _ => receipt b v i) :=
  x.patch (by simpa using hn) (by rw [tick_size]; exact h.wires i)

theorem tape_sur (hn : n ≤ ceiling b) {g v}
    (hg : b.Bed .emit g) (hv : b.Voice v)
    (tg : Taped P (tick n) g)
    (tv : ∀ i, P (tick n) (fun _ => receipt b v i)) :
    Taped P (tick (b.active.cap * n)) (b.sur g v) := by
  have t := x.ledger.rescue.tape hg hv (x.cash_active hn)
    (fun i j => by rw [fold, tick_size, one_mul]; exact tg i j)
    (fun i => by rw [fold, tick_size, one_mul]; exact tv i)
  intro i j; simpa [fold] using t i j

theorem tape_debt (hn : n ≤ ceiling b) (dn : houseSize b ≤ n)
    {g v} (h : Fund b u f n g v) :
    Taped P (tick (b.active.cap * n)) (b.debt (entry b u) g v) := by
  have nn := hn.trans (ceiling_le b)
  have fee := x.depth_high hn (cap_depth x.lawful).le
  refine Taped.sub (x.bank.stable fee)
    (x.tape_sur hn h.bed h.voice (x.tape_metric nn dn h) (x.tape_receipt nn h))
    (Taped.stub x.bank.sound.toAlg (show (tick _).size ≤ high b from by simpa using fee) x.hook
      (x.tape_sur hn (x.ledger.clean x.entry_ok.toBed) .zero
        (x.tape_clean nn dn) fun _ => (x.bank.stable nn).zero))

end Account

theorem Packet.fromTape {n} {F} (symm : Symm F) (sync : Sync f.c.emit F) (fresh : Fresh f.c.emit F)
    (air : ∀ i j, Lifts (component F i j) ∧ Sweep.Air f n (component F i j)) :
    Packet f n F where
  symm := symm
  sync := sync
  patch i j := by
    obtain ⟨l, a⟩ := air i j
    exact
      { lifts := l
        sings := a.sings
        ctrl := a.ctrl
        theta := a.theta
        dorm := a.dorm
        fresh := by
          intro k X h
          apply fresh k
          exact fun e => h (congrArg (fun x => x i j) e) }

namespace Account

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x
variable {n : ℕ}

theorem fromTape (hn : n ≤ high b) {F} (symm : Symm F)
    (sync : Sync (b.frame .emit) F) (fresh : Fresh (b.frame .emit) F)
    (tape : Taped P (tick n) F) :
    Packet f n F := by
  refine Packet.fromTape symm (x.emit.symm ▸ sync) (x.emit.symm ▸ fresh) fun i j => ?_
  have t := x.stock_air (by simpa using hn) (tape i j)
  rw [tick_size] at t
  exact t

theorem debt (dn : houseSize b ≤ n) (hn : n ≤ ceiling b)
    {g v} (h : Fund b u f n g v) :
    Note b f (n * factor b) (b.debt (entry b u) g v) := by
  have cap := (cap_depth x.lawful).le
  have fresh := h.increment.fresh
  rw [x.emit] at fresh
  have shape := x.ledger.rescue.shape x.entry_ok h.bed h.voice fresh
  refine ⟨?_, shape.real, shape.width⟩
  have high := ((Nat.mul_le_mul_right (factor b) hn).trans (factor_le b)).trans x.high_wall
  apply Packet.mono (x.fromTape (x.depth_high hn cap) shape.symm shape.sync shape.fresh
    (x.tape_debt hn dn h)) x.won high
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (cap.trans (depth_factor x.lawful))

end Account

/-! ## A single-note response

The slate invoice also accounts for linearized density on individual
notes, with no increase in ticket charge. We derive this useful fact
by running the slate invoice once at an appropriate cost scale.
-/

namespace Account

private def loan (s : Slipway b f) (P : Shelf) (n : ℕ) (M : ℝ) : Slipway b f :=
  { s with
    cost := fun d => s.cost d - M * d.size
    tape := Tape.page (fold P n) }

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x

theorem blank_pos : 0 < b.blank.cap := by
  rw [blank_depth x.lawful]
  exact b.z.year.menu.pos (by decide +kernel)

theorem blank_specs : b.blank.Specs := (x.lawful.mint .emit).toSpecs

private theorem loan_ready {n M} (dn : houseSize b ≤ n) (hn : n ≤ ceiling b)
    (hm : 0 ≤ M) : (loan s P n M).Ready where
  budget := {
    add := by
      intro d e h hd he
      dsimp [loan]
      rw [MI.size_add, Nat.cast_add, mul_add]
      apply le_trans (sub_le_sub_right (x.plan.ready.budget.add h hd he) _)
      exact le_of_eq (add_sub_add_comm _ _ _ _)
    wave := by
      intro i hi
      dsimp [loan]
      exact le_trans (add_le_add_left (sub_le_self _ (mul_nonneg hm (Nat.cast_nonneg _))) _)
        (x.plan.ready.budget.wave hi) }
  deck := (x.cash_blank hn).deck x.plan.ready.deck.mild le_rfl x.blank_pos
  hook := by
    simpa only [Hook, loan, Tape.page, fold, MI.size_zero, tick_zero, zero_mul] using x.hook
  head := x.plan.ready.head
  price {d} hd h := (x.plan.ready.price hd h).mono (add_le_add_left
    (sub_le_self _ (mul_nonneg hm (Nat.cast_nonneg d.size))) _)
  symm := @x.plan.ready.symm
  width := @x.plan.ready.width
  sync := @x.plan.ready.sync
  taped {d} hd i j := by
    rw [loan]
    change fold P n (tick d.size) _
    rw [fold, tick_size]
    have l : Fees.payload d ≤ d.size * n := by
      unfold Fees.payload
      have : f.c.m.v 241.35 = houseSize b := by rw [x.chance]
      rw [this]
      gcongr
    exact x.bank.raise l (x.depth_high hn (hd.trans (blank_depth x.lawful).le))
      (x.broad hd (x.plan.ready.taped hd i j))
  void := @x.plan.ready.void
  real := x.plan.ready.real

theorem bills_token {t : Token f.c} (ht : t ≠ .stat) :
    s.Bills (token t) := by
  refine ⟨fun h => ?_, (clean_token t).count_zero _⟩
  have := h (.inl t) (by rw [x.stat]; exact fun e => ht (Sum.inl.inj e))
  simp [token] at this

theorem linear [RawTheory] {n y} (dn : houseSize b ≤ n) (hn : n ≤ ceiling b)
    (c : Chord b f n y) (hy : ∃ p, Price p y) :
    Note b f n (Pict.lin b.blank y) := by
  classical
  obtain ⟨p, hp⟩ := hy
  let d : RowID b f := token .pin
  have size : d.size = 1 := MI.size_basis _
  have hd := size.le.trans x.blank_pos
  have flip : b.blank.flip d = d := (clean_token _).flip_eq
  let M := max (s.cost d + b.blank.fee - p) 0
  let a := loan s P n M
  have ready : a.Ready := x.loan_ready dn hn (le_max_right ..)
  have invoice := x.ledger.slate.invoice ready
  have line : a.FreshLine 1 (b.frame .emit).F75 d y := by
    refine ⟨hp.mono ?_, c.packet.symm, c.width, x.emit ▸ c.packet.sync,
      x.emit ▸ c.packet.fresh, ?_, fun h => (h (x.bills_token (by simp))).elim⟩
    · change s.cost d - M * d.size + _ ≤ p
      rw [size, Nat.cast_one, mul_one, one_mul]
      rw [sub_add_eq_add_sub, sub_le_comm]
      exact le_max_left ..
    · intro i j
      change fold P n (tick d.size) _
      rw [fold, tick_size, size, one_mul]
      exact x.tape_packet (hn.trans (ceiling_le b)) c.packet i j
  let h : Panel b.blank (Artist f) (Fin 2) := fun e => if e = d then y else 0
  have here : h d = y := ite_eq_left rfl
  have inc : a.Increment h := by
    refine ⟨?_, ?_⟩
    · intro e he
      by_cases p : e = d
      · rw [p, here]
        exact line
      · rw [show h e = 0 from ite_eq_right p]
        exact invoice.start.line he
    · intro e he
      by_cases p : e = d
      · rw [p, flip, here]
        exact c.real
      · have p' : b.blank.flip e ≠ d := by
          intro e'
          apply p
          rw [← x.blank_specs.flip_twice e, e', flip]
        rw [show h e = 0 from ite_eq_right p, show h (b.blank.flip e) = 0 from ite_eq_right p']
        exact Pict.Pair.zero
  have send {r : Panel b.blank (Artist f) (Fin 2)} {q}
      (hr : a.Paid q b.blank.w r) : Note b f n (r d) := by
    have l := hr.line hd
    have pair := hr.real hd
    rw [flip] at pair
    refine ⟨x.fromTape (hn.trans (ceiling_le b)) l.symm l.sync l.fresh ?_, pair, l.width⟩
    intro i j
    have e := l.taped i j
    change fold P n (tick d.size) _ at e
    rw [fold, tick_size, size, one_mul] at e
    exact e
  have diag := invoice.diagonal inc hd
  rw [here, ← sub_eq_iff_eq_add] at diag
  exact diag ▸ (send (invoice.pay inc)).sub (send (invoice.source inc))

theorem cost_bills {d} (h : s.Bills d) : credit b ≤ s.cost d := by
  rw [x.cost, credit, ← x.chance]
  refine x.calendar.bill_up _ fun use => h.1 ?_
  rintro (i|i) hi
  · by_contra hh
    exact hi (by rw [use.2 i hh, x.stat])
  · exact use.1 i

theorem low_packet {d} (hd : d.size ≤ b.blank.cap)
    {q w F} (i : s.FreshLine q w d F) : Packet f (payload d) F := by
  refine Packet.fromTape i.symm (x.emit.symm ▸ i.sync) (x.emit.symm ▸ i.fresh) fun j k => ?_
  obtain ⟨l, a, _⟩ := x.air hd (i.taped j k)
  exact ⟨l, a⟩

theorem ceiling_wall : ceiling b ≤ f.c.wall := (ceiling_le b).trans x.high_wall

theorem rise_wall : rise b ≤ f.c.wall := (rise_ceiling b).trans x.ceiling_wall

variable {h : Panel b.blank (Artist f) (Fin 2)}

theorem eval_packet {q w} (i : s.Paid q w h) : Packet f (rise b) h.eval := by
  apply Packet.sum
  intro d hd
  rw [MI.mem_cap] at hd
  exact (x.low_packet hd (i.line hd)).mono x.won x.rise_wall (x.rise_payload hd)

theorem receipt (i : s.Increment h) :
    b.Receipt .emit (entry b u) s h :=
  x.ledger.slate.receipt x.plan i

theorem blank_cash (i : s.Increment h) :
    b.BlankCash (entry b u) s h :=
  x.ledger.slate.blank_cash x.plan i

theorem claim (i : s.Increment h) : Note b f (rise b) (s.R h) := by
  have r := (x.receipt i).shape
  exact ⟨x.eval_packet (x.invoice.pay i), r.real, r.width⟩

theorem fund (i : s.Increment h) : Fund b u f (rise b) (s.g h) 0 := by
  have e : s.g h - clean b u = h.eval := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (x.receipt i).eval
  refine ⟨(x.receipt i).bed, .zero, e.symm ▸ x.eval_packet i, fun _ => Patch.zero, ?_⟩
  rw [e]
  apply i.eval_price
  intro d hd bill
  rw [one_mul, x.blank_fee]
  exact (x.cost_bills bill).trans (le_add_of_nonneg_right
    (mul_nonneg (by xpay b.c.y.pos []) (Nat.cast_nonneg _)))

theorem pen_wall : pen b ≤ f.c.wall := (pen_le b).trans x.ceiling_wall

theorem debt_start (i : s.Increment h) :
    Note b f (pen b) (b.debt (entry b u) (s.g h) 0) :=
  (x.debt (houseSize_rise b) (rise_ceiling b) (x.fund i)).mono x.won x.pen_wall (rise_factor b)

end Account

/-! ## The outgoing zenith -/

variable (b) in
def rear : Set K4 :=
  {X | 2 * b.c.emit.width ≤ b.h.level X ∨ b.h.level X ≤ -0.5 * b.z.dial.Ldiam}

structure Daybreak (b : House) (u : Fan.Ash b.active) (f : Gateway)
    (w : K → Wind b.active) : Prop extends Zenith b f w where
  rear (θ a) : b.SameOn (w θ) u.wind a (rear b)

def Film (b : House) (g : TLine) (v : Wire b.active (Fin 2)) :
    b.active.Scene Unit Unit (Lens (Fin 2)) :=
  ⟨fun i => b.active.single (Pict.sky i.2) (g i.2) (v i.2)⟩

namespace Account

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x
variable {g : TLine} {v : Wire b.active (Fin 2)} (h : Fund b u f (ceiling b) g v)

theorem off {X} (hX : X ∈ rear b) : X ∉ b.c.emit.work := by
  intro hx
  change Frame.within (0.3 * b.c.emit.L) (-(b.h.level X)) ∧
    Frame.within b.c.emit.width (b.h.level X) at hx
  have two : K.real 2 = 2 := by simp [show (2 : ℝ) = 1 + 1 by norm_num]; norm_num
  rcases hX with a|a
  · have e := hx.2 (1/2) (by norm_num)
    norm_num [two] at e
    linarith only [a, e, b.c.emit.width_pos]
  · rw [x.lawful.dial] at a
    change _ ≤ _ * b.c.emit.L at a
    have e := hx.1 (1/2) (by norm_num)
    norm_num [two] at e
    linarith only [a, e, b.c.emit.L_pos]

include h

theorem rear_eq (r a) : b.SameOn (wind b.active g v r) u.wind a (rear b) := by
  unfold Purse.SameOn
  rw [h.bed.metric, h.voice.program]
  constructor
  · intro X hx
    have fr := h.increment.fresh
    rw [x.emit] at fr
    have e : g _ X - clean b u _ X = 0 := fr.out (key r a) (x.off hx)
    rw [sub_eq_zero] at e
    rw [e, clean, House.clean,
      show (b.frame .emit).trim X = 1 from b.c.emit.trimX_off (x.off hx),
      one_smul, add_sub_cancel]
    rfl
  · intro i X hx
    have p : u.wind.program a = 0 := by unfold Wind.program; rw [x.ash.no_voice]; rfl
    rw [p]
    by_contra e
    exact x.off hx (h.voice.fresh (key r a) i e)

theorem daybreak
    (p : ∀ k X, X ∈ b.roi → Price (b.tier 0.47 X) (b.sur g v k X))
    (film : (Film b g v).Script lens (Tape.page (fold P (ceiling b)))) :
    Daybreak b u f (fun θ => wind b.active g v ![θ,0]) where
  usable := x.toUsable
  rear _ := x.rear_eq h _
  exit θ := by
    refine ⟨h.bed.ready x.lawful h.voice (by simp) _, fun a X hx => ?_⟩
    rw [Wind.take, h.bed.metric, h.voice.program]
    exact p (pack 0 θ ((b.frame .emit).cadence.project a)) _ hx
  ga θ a X hx := by
    rw [h.bed.metric]
    let k := pack 0 θ a
    change Price _ (g k X - b.ga X)
    rw [← sub_add_sub_cancel _ (clean b u k X)]
    refine Price.add ((Price.apply (h.price.apply k) X).mono ?_) ?_
    · xpay b.c.y.pos []
    rw [clean, House.clean, add_sub_cancel_left]
    exact (((b.frame .emit).trimX_price _).smul (x.ash.ga a X hx)).mono (by xpay b.c.y.pos [])
  joint := by
    refine ⟨Tape.page (fold P (ceiling b)), Film b g v,
      (x.cash_active le_rfl).deck x.plan.ready.deck.mild le_rfl (x.lawful.mint .fan).cap_pos,
      film, ?_, ?_⟩
    · intro θ a
      rw [Wind.take, h.bed.metric, h.voice.program]
      rfl
    · intro d F hd hf
      rw [Tape.page, fold, tick_size] at hf
      have fee := x.depth_high le_rfl (hd.trans (cap_depth x.lawful).le)
      have m := x.bank.raise fee le_rfl hf
      simpa only [tick_size] using x.stock_air (by rw [tick_size]) m

end Account

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
