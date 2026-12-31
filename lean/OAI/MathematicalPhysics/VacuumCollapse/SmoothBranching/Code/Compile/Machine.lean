module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.DecoderRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Printing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Update
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The scheduled machine

Year/tick pair (`Tick`, aka frame). The slots of the circuit are indexed
by frame and valid label; their actual bank and cycle are given by
`Tick.bank` and `Tick.time`.

In frozen mode only one year is used and all its signed ticks are
scheduled; there is no landing, transfer emission or final tick.
Transfer circuits still exist and account for part of the clearance
proof.

* Seat: this label has a slot in this frame.
* Site: seat that's active in the calendar (this makes the addressing
  in physical gate-cycle coordinates unambiguous).
* Enabled: a seat from which we emit, at least late.

We make emission and reception consistent even for early years by
clipping emissions (source year must be Ready).

* At a live frame's seat (`Slot`), every input has a list of contributing
  wires known exactly from the circuit: `Tick.row`, selecting either land or
  home. They are fed by seats in a common frame, `Tick.prev`.
* Off-site there are no inputs.
* Late, no seats are lost to inactivity and Ready is automatic.

The second part connects to digital printing and physical update:

* `program_exec`: yearly program feasibility.
* `story_valid`: frame trajectories realizing the payload requests of
  the mailbox.
* Exact formula `Regular.pins_update` for the spectral update as a
  circuit operation at a slot.
* Given values on the state slots (`Γ`), everything else can be
  filled to satisfy update on the rest. This also works with an
  additive perturbation.
* `Block.script`: a decoder using the physical program at a specific
  decoding job. Exact consistency of this decoder with the spectral
  machine. `visible_editor` assures calendar information throughout
  an output decoding.

See Ve, Vg, Vi; Cp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped FilterAll Ultra.UPar
section
open scoped Ultra.Grow

open CPU

open Ultra Param Cal

open scoped Classical

attribute [local instance] hardware writer

@[ext]
structure Tick where
  y : ℕ
  t : ℤ

variable [Device]

def finalTick [UIdx] (y : ℕ) : ℤ :=
  cal.offTick y (grid.count y + grid.count y + y)

namespace Tick

def succ (f : Tick) : Tick := ⟨f.y, f.t + 1⟩
def send [UIdx] (y : ℕ) : Tick := ⟨y, cal.sendTick y⟩

variable (f : Tick)

def bank : Bool := Calendar.bank f.y
def gate := pin f.bank
def port (l : Label) (r : Fin 4) : Terminal := ⟨f.gate l, r⟩

omit [Device] in
@[simp] lemma label_gate (l) : label (f.gate l) = l := label_pin ..

variable [UIdx]

/-- Looking back to a different year? -/
abbrev Landing (l : Label) : Prop := l.state ∧ cal.Lands f.t

/-- Select source kind for wires. -/
def Select (l s : Label) : Prop := f.Landing l ↔ s.kind = .transfer

def row [Press] (l : Label) (r : Fin 4) : Finset Atom :=
  if f.Landing l then board.land l else board.home l r

def base : ℤ := cal.itick f.y f.t

/-- Domain of scheduled ticks, including the final tick (if any). -/
structure On : Prop where
  year {y} : cal.stop = some y → f.y = y
  awake : cal.Awake f.t
  bound : cal.stop = none → f.t ≤ finalTick f.y

def Last : Prop := cal.stop = none ∧ f.t = finalTick f.y

structure Run : Prop where
  onTick : f.On
  not_last : ¬ f.Last

lemma Run.mk' {f : Tick} (ye : ∀ y, cal.stop = some y → f.y = y) (aw : cal.Awake f.t)
    (lt : cal.stop = none → f.t < finalTick f.y) : f.Run :=
  ⟨⟨ye _, aw, fun hr => (lt hr).le⟩, fun e => (lt e.1).ne e.2⟩

lemma run_of_running {f : Tick} (hr : cal.stop = none) (aw : 0 ≤ f.t) (lt : f.t < finalTick f.y) :
    f.Run :=
  Run.mk' (fun _ h => by rw [hr] at h; cases h) (fun _ => aw) (fun _ => lt)

lemma On.back {f : Tick} (h : f.On) {t} (aw : cal.Awake t) (lt : t < f.t) :
    Run ⟨f.y, t⟩ :=
  Run.mk' (fun _ => h.year) aw (fun hr => lt.trans_le (h.bound hr))

lemma On.pred {f : Tick} (h : f.On) (ht : ¬ cal.Lands f.t) : Run ⟨f.y, f.t-1⟩ :=
  h.back (cal.awake_pred.mpr ⟨h.awake, ht⟩) (by omega)

lemma Run.succ {f : Tick} (h : f.Run) : f.succ.On :=
  ⟨h.onTick.year, h.onTick.awake.succ.1, fun hr =>
    Int.add_one_le_iff.mpr ((h.onTick.bound hr).lt_of_ne (fun e => h.not_last ⟨hr, e⟩))⟩

lemma run_send (y) (hr : cal.stop = none) : (send y).Run :=
  run_of_running hr (cal.sendTick_pos y).le (cal.sendTick_lt_offTick y _)

lemma on_zero (y) (hr : cal.stop = none) : On ⟨y, 0⟩ :=
  (run_of_running (f := ⟨y, 0⟩) hr le_rfl
    ((cal.sendTick_pos y).trans (cal.sendTick_lt_offTick y _))).onTick

lemma run_print {f : Tick} (hy : 0 < f.y) (h : cal.Printing f.y f.t) : f.Run := by
  refine Run.mk' ?_ (cal.awake_printing hy h) ?_
  · exact fun _ hs => Eq.trans (Eq.symm h) (cal.yearOfMacro_stop hs _)
  · intro hr
    let : cal.Runs := ⟨hr⟩
    exact cal.printing_lt_offTick hy h _

def prev (l : Label) : Tick :=
  if f.Landing l then send (f.y-1)
  else if l.state then ⟨f.y, f.t-1⟩ else f

lemma prev_eq {l : Label} (h : ¬ l.state) : f.prev l = f := by
  rw [prev, ite_eq_right (fun e => h e.1), ite_eq_right h]

lemma prev_succ (ht : cal.Awake f.t) {l : Label} (h : l.state) :
    f.succ.prev l = f := by
  rw [prev, ite_eq_right (fun e => ht.succ.2 e.2), ite_eq_left h, succ]
  exact Tick.ext rfl (add_sub_cancel_right ..)

variable [Press]

def time (l : Label) : ℤ :=
  if l.state then f.base else f.base + board.offset l * cal.slip f.y

lemma time_eq (l) : f.time l = f.base + board.offset l * cal.slip f.y := by
  unfold time; split
  · next h =>
      have e : board.offset l = 0 := by cases l <;> first | rfl | cases h
      rw [e, zero_mul, add_zero]
  exact rfl

structure Seat (l : Label) : Prop where
  has : board.has l
  tick : f.On
  run : ¬l.state → f.Run
  write : l.kind = .write → cal.Printing f.y f.t

structure Site (l : Label) : Prop extends f.Seat l where
  active : cal.active f.y (f.time l)

structure Enabled (l : Label) : Prop where
  has : board.has l
  run : f.Run
  logic : l.kind ≠ .write
  print : l.ending → cal.Printing f.y f.t
  send : l.kind = .transfer → cal.Sends f.y f.t

lemma time_state {l : Label} (h : l.state) : f.time l = f.base := ite_eq_left h

lemma macro_cycles (y) : (board.macroAtoms : ℤ) * cal.slip y = cal.macroCycles y := by
  change (cal.macroAtoms : ℤ) * _ = _
  rw [Calendar.macroAtoms, Calendar.macroCycles, Calendar.stackCycles,
    ← Int.natCast_mul, mul_assoc]

lemma time_transfer {l : Label} (h : l.kind = .transfer) :
    f.time l = f.base + cal.macroCycles f.y := by
  have e : board.offset l = board.macroAtoms := by cases l <;> first | rfl | cases h
  rw [time_eq, e, macro_cycles]

variable {f} {l s : Label}

lemma Run.seat (h : f.Run) (hs : board.has l) (hk : l.kind ≠ .write) : f.Seat l :=
  ⟨hs, h.onTick, fun _ => h, fun e => (hk e).elim⟩

lemma seat_state (ht : f.On) (hs : board.has l) (hk : l.state) :
    f.Seat l :=
  ⟨hs, ht, fun h => (h hk).elim, by rw [Label.kind_state hk]; intro e; cases e⟩

lemma Enabled.seat (h : f.Enabled l) : f.Seat l :=
  h.run.seat h.has h.logic

/-! ## Source labels, frames and seats -/

lemma recipe_of_row {r a} (ha : a ∈ f.row l r) : a ∈ board.recipe l r := by
  unfold row at ha
  split at ha
  · exact Finset.mem_union_right _ ha
  exact Finset.mem_union_left _ ha

lemma row_iff (hc : board.Valid) (hl : board.has l) {r a} (ha : a ∈ board.recipe l r) :
    a ∈ f.row l r ↔ f.Select l a.1 := by
  have H : a ∈ board.home l r → a.1.kind ≠ .transfer := fun h =>
    (hc.home hl h).kind ▸ by decide
  have L : a ∈ board.land l → a.1.kind = .transfer := fun h =>
    (board.land_spec hl h).kind
  rw [Board.recipe, Finset.mem_union] at ha
  unfold row Select
  split <;> tauto

lemma Seat.prev_run (h : f.Seat l) : (f.prev l).Run := by
  unfold prev
  split
  · next hl => exact run_send _ hl.2.1
  next hl =>
    split
    · next hs => exact h.tick.pred (fun he => hl ⟨hs, he⟩)
    next hs => exact h.run hs

lemma Seat.prev_enabled (h : f.Seat l) (e : board.Edge s l) (d : f.Select l s) :
    (f.prev l).Enabled s := by
  refine ⟨e.src, h.prev_run, e.not_write, ?_, ?_⟩
  · rw [e.ending]
    intro hs
    have hw := of_decide_eq_true hs
    rw [prev_eq]
    · exact h.write hw
    · intro hl; rw [Label.kind_state hl] at hw; cases hw
  · intro ht
    rw [prev, ite_eq_left (d.mpr ht)]
    exact ⟨(d.mpr ht).2.1, rfl⟩

omit [Press] in
lemma Select.year (d : f.Select l s) (hy : 0 < f.y) :
    (if s.kind = .transfer then (f.prev l).y + 1 else (f.prev l).y) = f.y := by
  unfold Select at d
  simp only [prev, ← d]
  split
  · exact Nat.succ_pred_eq_of_pos hy
  split <;> rfl

lemma Select.time (d : f.Select l s) (hy : 0 < f.y) :
    f.time l = (f.prev l).time s + board.duration s l * cal.slip f.y := by
  unfold Select at d
  simp only [Board.duration, ← d, prev]
  split
  · next hl =>
      rw [time_state _ hl.1, time_transfer _ (d.mp hl), macro_cycles, base, hl.2.2,
        cal.itick_zero, base, send, cal.itick_sendTick]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
      rw [hn]; exact cal.land_succ _
  next _ =>
    rw [Board.recvOffset]
    split
    · next hs =>
        have hp := cal.itick_succ f.y (f.t-1)
        rw [sub_add_cancel] at hp
        rw [time_state _ hs, Tick.time_eq, base, hp, sub_mul, macro_cycles, add_assoc]
        exact congrArg _ (add_sub_cancel _ _).symm
    rw [Tick.time_eq, Tick.time_eq, sub_mul, add_assoc]
    exact congrArg _ (add_sub_cancel _ _).symm

lemma Enabled.advance {p : Tick} (h : p.Enabled s) (e : board.Edge s l)
    (hy : 0 < p.y) :
    ∃ f : Tick, 0 < f.y ∧ f.Seat l ∧ f.Select l s ∧ f.prev l = p := by
  rcases e.cases with a|a
  · have hk : s.kind ≠ .transfer := a.kind ▸ by decide
    by_cases hl : l.state
    · have hw := h.run.onTick.awake
      exact ⟨p.succ, hy, seat_state h.run.succ e.dst hl,
        iff_of_false (fun hl => hw.succ.2 hl.2) hk, p.prev_succ hw hl⟩
    · exact ⟨p, hy, ⟨e.dst, h.run.onTick, fun _ => h.run,
        fun hw => h.print (a.ending.trans (decide_eq_true hw))⟩,
        iff_of_false (fun h => hl h.1) hk, p.prev_eq hl⟩
  · let f : Tick := ⟨p.y+1, 0⟩
    have hr := (h.send a.kind).1
    have hl : f.Landing l := ⟨a.state, hr, rfl⟩
    refine ⟨f, Nat.succ_pos _, seat_state (on_zero _ hr) e.dst a.state,
      iff_of_true hl a.kind, ?_⟩
    rw [prev, ite_eq_left hl]
    exact Tick.ext rfl (h.send a.kind).2.symm

end Tick

/-! ## Calendar slots and clipping -/

variable [Press]
open Tick

section
variable [UIdx]

def Warm (y : ℕ) : Prop :=
  ∀ (f : Tick), f.y = y → ∀ l, f.Seat l → cal.active f.y (f.time l)

structure Ready (y : ℕ) : Prop where
  pos : 0 < y
  warm : Warm y
  nextYr : Warm (y+1)

/-- Frame address `f` for physical coordinates. -/
structure Place (f : Tick) (g : Gate) (i : ℤ) : Prop where
  site : f.Site (label g)
  gate : g = f.gate (label g)
  cycle : i = f.time (label g)

def locate (g : Gate) (i : ℤ) : Option Tick :=
  if h : ∃ f, Place f g i then some h.choose else none

variable {g : Gate} {i : ℤ} {f : Tick} {l : Label}

lemma Place.active (h : Place f g i) : cal.active f.y i :=
  h.cycle.symm ▸ h.site.active

lemma Place.bank (h : Place f g i) : g.bank = Calendar.bank f.y :=
  congrArg Gate.bank h.gate

lemma Place.unique (h : Place f g i) {f'} (h' : Place f' g i) : f = f' := by
  have e := cal.eq_of_active h.active h'.active (h.bank.symm.trans h'.bank)
  have u := h.cycle.symm.trans h'.cycle
  rw [time_eq, time_eq, base, base, e] at u
  exact Tick.ext e ((cal.itick_strictMono _).injective (add_right_cancel u))

lemma locate_eq : locate g i = some f ↔ Place f g i := by
  unfold locate; split
  · next h => exact ⟨by rintro ⟨⟩; exact h.choose_spec,
      fun t => congrArg _ (h.choose_spec.unique t)⟩
  next h => exact iff_of_false (by simp) (fun t => h ⟨_, t⟩)

lemma Tick.Site.locate (h : f.Site l) : locate (f.gate l) (f.time l) = some f := by
  apply locate_eq.mpr
  constructor <;> rw [label_gate]
  exact h

/-- Whether we should accept on an incoming wire, at a site in frame f. -/
def Claim (f : Tick) (l s : Label) : Prop :=
  0 < f.y ∧ Ready (f.prev l).y ∧ f.Select l s

end

@[instance_reducible] def pacing : Schedule where
  emit g i := (locate g i).bind fun f =>
    if Ready f.y ∧ f.Enabled (label g) then some f.y else none
  recv w j := (locate w.dst.gate j).bind fun f =>
    let l := label w.dst.gate
    let s := label w.src
    if Claim f l s then some ((f.prev l).time s, (f.prev l).y) else none

attribute [local instance] pacing

section
variable [UIdx] {f : Tick} {g : Gate} {l : Label} {w : Wire}
  {i j : ℤ} {y : ℕ}

lemma emit_iff :
    emit g i = some y ↔ ∃ f, Place f g i ∧ Ready f.y ∧ f.Enabled (label g) ∧ f.y = y := by
  simp [emit, Option.bind_eq_some_iff, locate_eq, and_assoc]

lemma recv_iff :
    recv w j = some (i, y) ↔ ∃ f, Place f w.dst.gate j ∧
      Claim f (label w.dst.gate) (label w.src) ∧
      (f.prev (label w.dst.gate)).time (label w.src) = i ∧ (f.prev (label w.dst.gate)).y = y := by
  simp [recv, Option.bind_eq_some_iff, locate_eq]

lemma emit_mem (e : emit g i = some y) :
    g ∈ layout.emitters ∧ g.bank = Calendar.bank y ∧ cal.active y i := by
  obtain ⟨f, h, _, en, rfl⟩ := emit_iff.mp e
  refine ⟨?_, h.bank, h.active⟩
  rw [h.gate]
  exact Finset.mem_filter.mpr ⟨board.pin_mem _ en.has, en.logic⟩

lemma Tick.Site.emit (h : f.Site l) (hy : Ready f.y) :
    emit (f.gate l) (f.time l) = if f.Enabled l then some f.y else none := by
  simp [CPU.Schedule.emit, h.locate, hy]

lemma recv_off (h : locate w.dst.gate j = none) : recv w j = none := by simp [recv, h]

section

/- A selected wire: bank, year, time alignment. -/

variable (hc : board.Valid) (hw : w ∈ layout.wires)
  (h : Claim f (label w.dst.gate) (label w.src))
include hc hw h

namespace Claim

lemma year : w.src.nextY (f.prev (label w.dst.gate)).y = f.y := by
  rw [Gate.nextY]
  simpa only [board.kind_label (Finset.mem_filter.mp (hc.src hw)).1] using h.2.2.year h.1

lemma bank : w.src.bank = (f.prev (label w.dst.gate)).bank ↔ w.dst.gate.bank = f.bank := by
  unfold Tick.bank
  conv => rhs; rw [← board.bank hw, ← h.year hc hw]
  simp only [Gate.nextY, Gate.outBank]
  split
  · rw [Calendar.bank_succ]
    simp
  rfl

lemma arrive :
    f.time (label w.dst.gate) = arrive w
      ((f.prev (label w.dst.gate)).time (label w.src)) (f.prev (label w.dst.gate)).y := by
  rw [CPU.arrive, h.year hc hw, show layout = board.layout from rfl, hc.len hw]
  exact h.2.2.time h.1

end Claim
end

lemma recv_active (hc : board.Valid) (hw : w ∈ layout.wires)
    (hr : recv w j = some (i, y)) : cal.active (w.src.nextY y) j := by
  obtain ⟨f, p, h, _, rfl⟩ := recv_iff.mp hr
  rw [h.year hc hw]; exact p.active

private lemma place_of (hs : f.Seat (label g)) (hy : Warm f.y) (hb : g.bank = f.bank)
    (hg : g ∈ layout.gates) (e : i = f.time (label g)) : Place f g i :=
  ⟨⟨hs, hy _ rfl _ hs⟩, by rw [Tick.gate, ← hb, (board.label_spec hg).2], e⟩

lemma consistent (hc : board.Valid) (hw : w ∈ layout.wires) :
    recv w j = some (i, y) ↔ emit w.src i = some y ∧ j = arrive w i y := by
  rw [recv_iff, emit_iff]
  have edge := hc.edge_wire hw
  constructor
  · rintro ⟨f, p, h, rfl, rfl⟩
    have en := p.site.toSeat.prev_enabled edge h.2.2
    exact ⟨⟨_, place_of en.seat h.2.1.warm ((h.bank hc hw).mpr p.bank)
      (Finset.mem_filter.mp (hc.src hw)).1 rfl, h.2.1, en, rfl⟩, p.cycle.trans (h.arrive hc hw)⟩
  · rintro ⟨⟨_, p, hy, en, rfl⟩, rfl⟩
    obtain ⟨f, pos, seat, d, rfl⟩ := en.advance edge hy.pos
    have h : Claim f _ _ := ⟨pos, hy, d⟩
    refine ⟨f, ?_, h, p.cycle.symm, rfl⟩
    have warm : Warm f.y := by
      rw [← h.year hc hw, Gate.nextY]
      split
      · exact hy.nextYr
      exact hy.warm
    exact place_of seat warm ((h.bank hc hw).mp p.bank) (layout.mem_terms.mp (board.dst hw))
      (by rw [p.cycle, h.arrive hc hw])

/-! ## Incoming law at a site -/

structure Regular (f : Tick) (l : Label) : Prop extends f.Site l where
  ready : Ready f.y
  prev : Ready (f.prev l).y
  valid : board.Valid

variable {r : Fin 4} {a : Atom}

lemma wire_mem (f : Tick) (hl : board.has l) (ha : a ∈ f.row l r) :
    wire (f.port l r) a ∈ layout.wires :=
  board.wire_mem _ hl (recipe_of_row ha)

namespace Regular

variable (h : Regular f l)
include h

lemma recv (ha : a ∈ board.recipe l r) :
    recv (wire (f.port l r) a) (f.time l) =
      if a ∈ f.row l r then some ((f.prev l).time a.1, (f.prev l).y) else none := by
  simp [CPU.Schedule.recv, port, h.locate, Claim, h.ready.pos, h.prev, row_iff h.valid h.has ha]

lemma prev_enabled (ha : a ∈ f.row l r) : (f.prev l).Enabled a.1 :=
  h.toSeat.prev_enabled (h.valid.edge h.has (recipe_of_row ha))
    ((row_iff h.valid h.has (recipe_of_row ha)).mp ha)

lemma select (ha : a ∈ f.row l r) : f.Select l a.1 :=
  (row_iff h.valid h.has (recipe_of_row ha)).mp ha

lemma nextY (ha : a ∈ f.row l r) :
    (wire (f.port l r) a).src.nextY (f.prev l).y = f.y :=
  (h.select ha).year h.ready.pos

lemma src (ha : a ∈ f.row l r) :
    (wire (f.port l r) a).src = (f.prev l).gate a.1 := by
  change pin (fromBank f.bank a.1) _ = pin _ _
  apply congrArg (pin · _)
  rw [bank, ← (h.select ha).year h.ready.pos, fromBank]
  split
  · rw [Calendar.bank_succ, Bool.not_not]; rfl
  · rfl

lemma recv_row (ha : a ∈ f.row l r) :
    CPU.recv (wire (f.port l r) a) (f.time l) = some ((f.prev l).time a.1, (f.prev l).y) := by
  rw [h.recv (recipe_of_row ha), ite_eq_left ha]

end Regular
end

/-! ## Power margins

Even the earliest and latest slots have a superpolynomial buffer for
activity. -/

omit [Device] in
lemma std_label [PressOK] {l : Hy Label} (hl : Ev (board.has l)) : Std YY l :=
  (std_board.map Board.labels).of_mem_fs (hl.mono board.mem_labels.mpr)

section
omit [Press]

lemma finish [UIdx] (y) :
    cal.itick y (finalTick y) =
      cal.start (y+1) + ((grid.count y : ℤ) + grid.count y + y) * cal.macroCycles y := by
  rw [finalTick, Calendar.offTick, add_assoc, Calendar.itick_prep_add,
    Calendar.step_add, Calendar.step_yearMacros, Int.natCast_add, Int.natCast_add]

variable [Scale] {y : Hy ℕ}

private lemma count_bound (h : AliveYear y) : ↑(grid.count y) ≲[powb] 1 := by
  have H {a : Hy ℝ} (ha : Std YY a) : cal.h y ^ a ≐[powb] 1 := by
    ugrow [h.ok.powb_rpow ha, h.same_rpow ha, level_le_powb]
  simp only [Grid.count, Nat.cast_mul, Nat.cast_ofNat]
  ugrow [H (a := eR) (by upar), H (a := 1-σT) (by upar), grid_radius.all y, grid_width.all y,
    show Ev (grid.radius y = grid.half y * grid.width y) from .of_forall (grid.radius_eq y)]

variable [DeviceOK]

lemma margin (h : AliveYear y) {x : Hy ℤ} (e : ↑x ≲[powb] 1) : Ev (x < (cal.M y : ℤ)) := by
  have g : Ev ((x : ℝ) < cal.M y) := by
    ugrow [h.one_strict_M, e, show Ev (0 ≤ (cal.M y : ℝ)) from .of_forall (Nat.cast_nonneg _)]
  exact g.mono fun g => by exact_mod_cast g

lemma macro_bound (h : AliveYear y) : ↑(cal.macroCycles y) ≲[powb] 1 := by
  ugrow [h.same_macroCycles, h.ok.L_sub, level_le_powb, sub_le_powb]

lemma tick_active (h : AliveYear y) {t : Hy ℤ} (ht : Ev (Tick.On ⟨y, t⟩))
    {i : Hy ℤ} (e : (i : ℝ) - cal.itick y t ≲[powb] 1) : Ev (cal.active y i) := by
  have lo := margin h.prev (x := -(i-cal.itick y t)) (by push_cast; exact e.neg)
  have sy : ↑y ≲[powb] 1 := by ugrow [h.same_year, h.ok.L_sub, level_le_powb, sub_le_powb]
  have hi := margin h.next
    (x := i-cal.itick y t + ((grid.count y : ℤ) + grid.count y + y) * cal.macroCycles y)
    (by push_cast; ugrow [macro_bound h, sy, count_bound h, e])
  filter_upwards [h.pos, lo, hi, ht] with _ pos lo hi ht
  rcases cal.mode with ⟨_, hs⟩ | hr
  · exact .inl ((cal.yearOfCycle_stop hs _).trans (ht.year hs).symm)
  obtain ⟨z, ey⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change y = z+1 at ey
  rw [ey, Nat.add_sub_cancel] at lo
  rw [ey] at hi ht ⊢
  apply cal.active_succ_of
  · have g := (cal.itick_strictMono (z+1)).monotone (ht.awake cal.stop_none)
    rw [cal.itick_zero] at g
    have := cal.send_lt_land z
    dsimp only at g
    omega
  · have g := (cal.itick_strictMono (z+1)).monotone (ht.bound cal.stop_none)
    rw [finish] at g
    dsimp only at g
    omega

end

section
variable [PressOK] [DeviceOK] [Scale]

lemma time_near {f : Hy Tick} {l : Hy Label}
    (h : AliveYear f.y) (hl : Ev (board.has l)) :
    (f.time l : ℝ) - f.base ≲[Budget.level YY] L := by
  simp only [time_eq, Int.cast_add, add_sub_cancel_left, Int.cast_mul, Int.cast_natCast]
  exact (std_board.map₂ (std_label hl) (fun c l => (c.offset l : ℝ))).level_bound.mul_left
    h.same_slip.1

lemma slot_active {f : Hy Tick} {l : Hy Label} (h : AliveYear f.y) (hs : Ev (f.Seat l))
    {i : Hy ℤ} (e : (i : ℝ) - f.time l ≲[powb] 1) : Ev (cal.active f.y i) := by
  have u := time_near h (hs.mono Seat.has)
  have v : (f.time l : ℝ) - f.base ≲[powb] 1 := by ugrow [u, h.ok.L_sub, level_le_powb, sub_le_powb]
  exact tick_active h (hs.mono Seat.tick) (by simpa only [sub_add_sub_cancel, base] using e.add v)

lemma warm {y : Hy ℕ} (h : AliveYear y) : Ev (Warm y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e => ev_forall.mpr fun _ =>
    ev_imp.mpr fun hs => slot_active (h.congr (e.mono Eq.symm)) hs (by ugrow [])

lemma ready {y : Hy ℕ} (h : AliveYear y) : Ev (Ready y) :=
  filter_all _ => ⟨¡h.pos, ¡(warm h), ¡(warm h.next)⟩

private lemma powered {g : Hy Gate} {i : Hy ℤ} {y : Hy ℕ}
    (h : Emit g i y) {j : Hy ℤ} (e : (j : ℝ) - i ≲[powb] 1) :
    Ev (cal.active y j ∧ cal.active (g.nextY y) j) := by
  obtain ⟨f, hf⟩ := ev_exists.mp (h.eq.mono emit_iff.mp)
  have p := hf.mono And.left
  have en := hf.mono fun h => h.2.2.1
  have ey := hf.mono fun h => h.2.2.2
  have hy := (alive_of_active (p.mono Place.active)).mpr h.alive
  have near : (j : ℝ) - f.time (label g) ≲[powb] 1 :=
    (Budget.Bound.of_ev_eq (p.mono fun h => by rw [h.cycle])).trans e
  have a := slot_active hy (en.mono Enabled.seat) near
  by_cases ht : Ev (g.kind = .transfer)
  swap
  · filter_upwards [ev_not.mpr ht, ey, a] with _ nt ey a
    rw [Gate.nextY, ite_eq_right nt, ← ey]; exact ⟨a, a⟩
  have u : Ev ((j : ℝ) - cal.itick (f.y+1) 0 =
      (j : ℝ) - f.time (label g) - cal.macroCycles (f.y+1)) := by
    filter_upwards [p, en, ht] with _ p en ht
    rw [p.gate] at ht
    rw [cal.itick_zero, cal.land_succ, f.time_transfer (l := label g) ht,
      base, (en.send ht).2, cal.itick_sendTick, Int.cast_add, Int.cast_natCast, ← sub_sub]
  have o : Ev (Tick.On ⟨f.y+1, 0⟩) := by
    filter_upwards [p, en, ht] with _ p en ht
    rw [p.gate] at ht
    exact on_zero _ (en.send ht).1
  have b := tick_active hy.next o
    ((Budget.Bound.of_ev_eq u).trans (near.sub (macro_bound hy.next)))
  filter_upwards [ht, ey, a, b] with _ ht ey a b
  rw [Gate.nextY, ite_eq_left ht, ← ey]; exact ⟨a, b⟩

end

/-! ## Live slot API -/

section
variable [Scale]

structure Phase (f : Hy Tick) : Prop where
  year : AliveYear f.y
  tick : Ev f.On

structure Step (f : Hy Tick) : Prop where
  year : AliveYear f.y
  run : Ev f.Run

structure Slot (f : Hy Tick) (l : Hy Label) : Prop where
  year : AliveYear f.y
  seat : Ev (f.Seat l)

variable {f : Hy Tick} {l : Hy Label}

lemma Step.slot (h : Step f) (hl : Ev (board.has l)) (k : Ev (l.kind ≠ .write)) : Slot f l :=
  ⟨h.year, filter_all _ => Run.seat ¡h.run ¡hl ¡k⟩

abbrev Cell (f : Hy Tick) (p : Hy Printer) (t : Hy Track) := Slot f (.s p t)

lemma Phase.cell (h : Phase f) {p : Hy Printer} {t : Hy Track} (hp : Ev (board.pr p))
    (ht : Ev (t ∈ Press.aut.tracks)) : Cell f p t :=
  ⟨h.year, filter_all _ => seat_state ¡h.tick ⟨¡hp, ¡ht⟩ rfl⟩

section
omit [Press]

lemma Step.phase (h : Step f) : Phase f := ⟨h.year, h.run.mono Run.onTick⟩

lemma Step.succ (h : Step f) : Phase f.succ := ⟨h.year, h.run.mono Run.succ⟩

lemma send_step {y : Hy ℕ} (h : AliveYear y) (hr : Ev (cal.stop = none)) :
    Step (send y) :=
  ⟨h, hr.mono (run_send _)⟩

lemma prev_year [DeviceOK] (h : AliveYear f.y) : AliveYear (f.prev l).y := by
  apply h.year_adj
  refine .of_forall ?_
  intro; unfold Tick.prev
  split
  · change f.y ≤ f.y-1+1 ∧ f.y-1 ≤ f.y+1; omega
  split <;> exact ⟨Nat.le_succ _, Nat.le_succ _⟩

end

namespace Slot
variable (h : Slot f l)
include h

lemma has : Ev (board.has l) := h.seat.mono Seat.has
lemma gate : Ev (f.gate l ∈ layout.gates) := h.has.mono (board.pin_mem _)
lemma port (r : Hy (Fin 4)) : Ev (f.port l r ∈ layout.terms) :=
  h.gate.mono fun ht => layout.mem_terms.mpr ht

lemma phase : Phase f := ⟨h.year, h.seat.mono Seat.tick⟩

variable [DeviceOK]

lemma prev : Step (f.prev l) :=
  ⟨prev_year h.year, h.seat.mono Seat.prev_run⟩

variable [PressOK]

lemma regular : Ev (Regular f l) := by
  filter_upwards [h.seat, ready h.year, ready h.prev.year, board_valid] with _ s hf hp hc
  exact ⟨⟨s, hf.warm _ rfl _ s⟩, hf, hp, hc⟩

lemma alive : AliveYear (cal.yearOfCycle (f.time l)) :=
  (alive_of_active (h.regular.mono fun u => u.active)).mp h.year

lemma emits (he : Ev (f.Enabled l)) : Emit (f.gate l) (f.time l) f.y :=
  ⟨h.alive, by
    filter_upwards [h.regular, he] with _ u e
    rw [u.emit u.ready, ite_eq_left e]⟩

variable {r : Hy (Fin 4)} {a : Hy Atom} (ha : Ev (a ∈ f.row l r))
include ha

lemma source : Slot (f.prev l) a.1 :=
  ⟨h.prev.year, filter_all _ => ((¡h.regular).prev_enabled ¡ha).seat⟩

lemma receives :
    Recv (wire (f.port l r) a) (f.time l) ((f.prev l).time a.1) (f.prev l).y :=
  ⟨filter_all _ => wire_mem _ ¡h.has ¡ha, h.alive,
    filter_all _ => (¡h.regular).recv_row ¡ha⟩

end Slot

lemma slot_of [DeviceOK] {g : Hy Gate} {i : Hy ℤ} (h : AliveYear (cal.yearOfCycle i))
    (e : Ev (Place f g i)) : Slot f (label g) :=
  ⟨(alive_of_active (e.mono Place.active)).mpr h, e.mono fun u => u.site.toSeat⟩

end

/-! ## Write jobs -/

def task [UIdx] (k : ℤ) : Tick :=
  ⟨cal.yearOfStack k, cal.printTick (cal.macroOfStack k)⟩

/-- Stack indexed by macro, slot. -/
def stack [UIdx] (a : ℤ) (s : ℕ) : ℤ := cal.macroStack a + s

section
variable [UIdx] {k a : ℤ} {s : ℕ}

section
omit [Press]

lemma stack_pen (k l) : stack (cal.macroOfStack k) (cal.pen k l).1 = k := by
  rw [stack, Calendar.macroOfStack, Calendar.macroStack, Calendar.pen,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr cal.macroStacks_pos).ne')]
  rw [mul_comm, add_comm, Int.emod_add_mul_ediv]

lemma macro_stack (h : s < cal.macroStacks) : cal.macroOfStack (stack a s) = a := by
  rw [cal.macroOfStack_eq_iff, cal.macroStack_add_one, stack]
  omega

lemma pen_stack (h : s < cal.macroStacks) (l) : cal.pen (stack a s) l = (s, l) := by
  refine Prod.ext ?_ rfl
  have e := stack_pen (stack a s) l
  rw [macro_stack h] at e
  exact Int.ofNat_inj.mp (add_left_cancel e)

lemma year_stack (h : s < cal.macroStacks) : cal.yearOfStack (stack a s) = cal.yearOfMacro a :=
  congrArg _ (macro_stack h)

lemma stack_cycle (k l) :
    cal.stackCycle k = cal.macroCycle (cal.macroOfStack k)
      + (cal.pen k l).1 * cal.stackCycles (cal.yearOfStack k) := by
  rw [← cal.stackCycle_macroStack]
  simp only [Calendar.stackCycle, cal.yearOfStack_macroStack]
  unfold Calendar.yearOfStack
  have e := stack_pen k l
  rw [stack] at e
  rw [add_assoc, ← add_mul, sub_add_eq_add_sub, e]

lemma task_stack {f : Tick} (h : cal.Printing f.y f.t) (hs : s < cal.macroStacks) :
    task (stack (cal.printMacro f.y f.t) s) = f := by
  rw [task, Calendar.yearOfStack, macro_stack hs, cal.printTick_printMacro h]
  exact Tick.ext h rfl

end

lemma task_write (k) (l) :
    (task k).time (.w (cal.pen k l)) = cal.write k := by
  rw [time_eq, base, task, Calendar.write, stack_cycle k l]
  change cal.itick _ _ + board.wTime _ * _ = _
  rw [Board.wTime, add_mul, add_mul, ← add_assoc, ← add_assoc, macro_cycles]
  dsimp only [Calendar.yearOfStack]
  rw [cal.itick_printTick, mul_assoc,
    Calendar.stackCycles, Calendar.stackAtoms]
  push_cast
  rfl

lemma task_end (k) (l s) :
    (task k).time (.e (cal.pen k l, s)) = cal.ending k l := by
  rw [Calendar.ending, Calendar.sense, ← task_write k l, time_eq, time_eq]
  rw [Board.offset, Board.offset, Board.eTime, sub_mul, sub_mul, ← add_sub_assoc, ← add_sub_assoc]
  congr 1
  change (↑(cal.stackAtoms * (5*cal.m)) : ℤ) * _ = _
  rw [mul_comm cal.stackAtoms, Calendar.stackCycles]
  push_cast
  exact mul_assoc ..

lemma Place.job {f : Tick} {g : Gate} {i} (p : Place f g i)
    (hk : g.kind = .write) :
    ∃ k l, l ∈ lanes laneN laneR ∧ g = jobGate k l ∧ i = cal.write k := by
  rw [p.gate] at hk
  change (label g).kind = _ at hk
  have hu := p.site.has
  have h := p.site.write hk
  rw [p.cycle]
  conv => enter [1, k, 1, l, 2, 1]; rw [p.gate]
  generalize label g = w at *
  cases w <;> cases hk
  next u =>
    obtain ⟨hs, hl⟩ := Finset.mem_product.mp hu
    let k := stack (cal.printMacro f.y f.t) u.1
    have hs := Finset.mem_range.mp hs
    have e : task k = f := task_stack h hs
    have eq : cal.pen k u.2 = u := pen_stack hs u.2
    rw [← e]
    exact ⟨k, u.2, hl, congrArg ((task k).gate ∘ Label.w) eq.symm,
      by simpa only [eq] using task_write k u.2⟩

end

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane}

omit [Press] in
lemma task_step (h : Job k l) : Step (task k) :=
  ⟨h.year, h.year.pos.mono (fun hp => Tick.run_print hp (cal.printing_printTick _))⟩

lemma write_slot (h : Job k l) : Slot (task k) (.w (cal.pen k l)) := by
  refine ⟨h.year, ?_⟩
  filter_upwards [h.pen_mem, (task_step h).run] with _ p hr
  exact ⟨p, hr.onTick, fun _ => hr, fun _ => cal.printing_printTick _⟩

variable [PressOK] [DeviceOK]

lemma write_recv (h : Job k l) (s : Hy (Fin 4)) :
    Ev (recv (jobWire k l s) (cal.write k) = some (cal.ending k l, cal.yearOfStack k)) := by
  filter_upwards [(write_slot h).regular] with _ u
  rw [← task_write k l, ← task_end k l s]
  have hm : ((.e (cal.pen k l, s), .id) : Atom) ∈ (task k).row (.w (cal.pen k l)) s := by
    rw [row, ite_eq_right (by intro h; cases h.1)]
    exact Finset.mem_singleton_self _
  have e := u.recv_row hm
  rw [prev_eq _ (by simp [Label.state])] at e
  exact e

end

lemma pacingOK [PressOK] [DeviceOK] : ScheduleOK where
  mem := .of_forall fun _ _ _ => emit_mem
  recv_iff := board_valid.mono fun hc _ hw _ _ _ => consistent hc hw
  active_recv := board_valid.mono fun hc _ hw _ _ _ => recv_active hc hw
  powered := powered
  recv_job := write_recv
  job := by
    intro _ w j i y h hk
    have e : Ev (∃ k l, l ∈ lanes laneN laneR ∧ w.dst.gate = jobGate k l ∧ j = cal.write k) := by
      filter_upwards [h.eq, hk] with _ e hk
      obtain ⟨_, p, _⟩ := recv_iff.mp e
      exact p.job hk
    obtain ⟨k, ek⟩ := ev_exists.mp e
    obtain ⟨l, el⟩ := ev_exists.mp ek
    have g : AliveYear (cal.yearOfStack k) :=
      h.alive.congr (el.mono fun h => by rw [h.2.2, cal.year_write])
    exact ⟨k, l, ⟨g, el.mono And.left⟩, el.mono And.right⟩

/-! ## State subset

The whole circuit becomes acyclic after prescribing the values on Γ —
the slots of state gates. This includes even the last tick (disabled).
-/

section
variable [UIdx]

def Label.stateId : Label → Option (Printer × Track)
  | .s p n => some (p, n)
  | _ => none

/-- Up to look-up addressing, all seats at state gates. -/
def Γ (g : Gate) (i : ℤ) : Prop :=
  locate g i ≠ none ∧ (label g).state

/-- State address, defined precisely on Γ. -/
def address (g : Gate) (i : ℤ) : Option (Tick × Printer × Track) :=
  (locate g i).bind fun f => (label g).stateId.map (f, ·)

variable {g : Gate} {i : ℤ}

lemma address_none (h : ¬Γ g i) : address g i = none := by
  unfold address
  cases e : locate g i with
  | none => rfl
  | some =>
    have : ¬ (label g).state := fun h' => h ⟨by simp [e], h'⟩
    generalize label g = l at *
    cases l <;> first | rfl | cases this rfl

lemma Γ_slot {f : Tick} {l : Label} (h : f.Site l) :
    Γ (f.gate l) (f.time l) ↔ l.state := by
  simp [Γ, h.locate]

lemma address_slot {f : Tick} {p t} (h : f.Site (.s p t)) :
    address (f.gate (.s p t)) f.base = some (f, p, t) := by
  unfold address
  rw [label_gate, show locate _ f.base = some f from h.locate]
  rfl

lemma Γ_exists (h : Γ g i) :
    ∃ f : Tick, ∃ p t, f.Site (.s p t) ∧ g = f.gate (.s p t) ∧ i = f.base := by
  obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨hs, hg, hi⟩ := locate_eq.mp e
  have := h.2
  generalize label g = l at *
  cases l <;> cases this
  exact ⟨_, _, _, hs, hg, hi⟩

def rank (g : Gate) : ℕ :=
  (board.labels.filter fun l => board.offset l < board.offset (label g)).card

def depth : ℕ := board.labels.card + 1

omit [Device] in
lemma rank_lt (g : Gate) : rank g < depth :=
  Nat.lt_succ_of_le (Finset.card_filter_le _ _)

lemma rank_recv (hc : board.Valid) {w : Wire} (hw : w ∈ layout.wires)
    {j y} (hr : recv w j = some (i, y)) (ng : ¬Γ w.dst.gate j) :
    rank w.src < rank w.dst.gate := by
  obtain ⟨f, p, _⟩ := recv_iff.mp hr
  have ns : ¬ (label w.dst.gate).state := fun h => ng ⟨by rw [locate_eq.mpr p]; simp, h⟩
  have e := hc.edge_wire hw
  have lt := (e.cases.resolve_right fun h => ns h.state).gap
  rw [Board.recvOffset, ite_eq_right ns] at lt
  have h := (lt_add_of_pos_right _ (Int.natCast_pos.mpr hc.gap_pos)).trans_le lt
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨hl, lt⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl, lt.trans h⟩
  · intro hs
    have := hs (Finset.mem_filter.mpr ⟨board.mem_labels.mpr e.src, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2

end

omit [Device] in
lemma std_depth [PressOK] : Std YY depth :=
  std_board.map (fun c => c.labels.card + 1)

variable [Scale]

namespace Cell
variable {f : Hy Tick} {p : Hy Printer} {t : Hy Track} (h : Cell f p t)
include h

lemma pr : Ev (board.pr p) := h.has.mono fun h => h.1
lemma track : Ev (t ∈ Press.aut.tracks) := h.has.mono fun h => h.2

variable [DeviceOK] [PressOK]

lemma gamma : Ev (Γ (f.gate (.s p t)) f.base) :=
  h.regular.mono fun u => (Γ_slot u.toSite).mpr rfl

lemma address : Ev (address (f.gate (.s p t)) f.base = some (f, p, t)) :=
  h.regular.mono fun u => address_slot u.toSite

end Cell

lemma cell_of [DeviceOK] {i : Hy ℤ} (h : AliveYear (cal.yearOfCycle i))
    {g : Hy Gate} (hg : Ev (Γ g i)) :
    ∃ (f : Hy Tick) (p : Hy Printer) (t : Hy Track), Cell f p t ∧
      Ev (g = f.gate (.s p t)) ∧ Ev (i = f.base) := by
  obtain ⟨f, e⟩ := ev_exists.mp (hg.mono Γ_exists)
  obtain ⟨p, e⟩ := ev_exists.mp e
  obtain ⟨t, e⟩ := ev_exists.mp e
  obtain ⟨hs, e⟩ := ev_and.mp e
  obtain ⟨eg, ei⟩ := ev_and.mp e
  have a : Ev (cal.active f.y i) := by
    filter_upwards [hs, ei] with _ hs e
    rw [e]; exact hs.active
  exact ⟨f, p, t, ⟨(alive_of_active a).mpr h, hs.mono Site.toSeat⟩, eg, ei⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Compile.pacing SmoothBranching.Code.Compile.pacingOK

section

open CPU

open Cal Ultra Param

section Execution
open Feas

attribute [local instance] hardware writer

/-! ## Coefficients

Except two decoder gains, Gaussian rationals at level YY. -/

lemma Op.gaussian (x : Grid) (c : Board) {o : Op}
    (h : o ≠ .exit true) (h' : o ≠ .exit false) : Gaussian (o.coeff x c) := by
  have a : Gaussian (-(1/3)) := .neg (by simpa using Gaussian.cast (1/3))
  have b : Gaussian (4/3) := by simpa using Gaussian.cast (4/3)
  cases o with
  | id => exact .one
  | read _ _ w => simpa [Op.coeff] using Gaussian.cast w
  | keep t =>
      cases t
      · exact .zero
      · exact .one
  | probe r k =>
      exact Gaussian.mul (by cases k <;> [exact b; exact a]) (gaussian_probeCoeff ..)
  | seed => exact gaussian_stampCoeff ..
  | direct => exact b.mul (gaussian_stampCoeff ..)
  | powered => exact a
  | exit t =>
      cases t
      · exact (h' rfl).elim
      · exact (h rfl).elim

variable {p : Precision}

lemma comp_rat [Session] {z : Hy ℝ} (hz : Std YY z) (h : Ev (∃ q : ℚ, z = q)) {W : Work} :
    Comp (plan p) W z := by
  obtain ⟨q, hq, e⟩ := (hz.map (fun z (q : ℚ) => z = q)).ev_exists.mp h
  exact (Comp.rat_std (hq.mono YY_le_TicketLvl)).congr (.of_ev (e.mono Eq.symm))

lemma comp_coeff [Press] [PressOK] [ProfileExec] [Session]
    {w : Hy Wire} (hw : Std YY w) {W : Work} : Comp (plan p) W (coeff w) := by
  have s := hardwareOK.std_coeff.app hw
  change Comp _ _ ((op w).coeff grid board)
  by_cases g : Ev (op w = .exit true)
  · refine (guardGain_comp p W).congr (.of_ev ?_)
    filter_upwards [g] with _ e; rw [e]; rfl
  by_cases e : Ev (op w = .exit false)
  · refine (printGain_comp p W).congr (.of_ev ?_)
    filter_upwards [e] with _ e; rw [e]; rfl
  have h : Ev (Gaussian (coeff w)) := by
    filter_upwards [ev_not.mpr g, ev_not.mpr e] with _ g e
    exact Op.gaussian grid board g e
  exact Comp.complex (comp_rat (s.map Complex.re) (h.mono And.left))
    (comp_rat (s.map Complex.im) (h.mono And.right))

/-! ## Annual shifts and dilations

Up to π, exact rationals with controlled magnitude. -/

variable [Device]

section
variable [DeviceOK] [Session] {W : Work} {y : Var ℕ} {o : Hy Op}

lemma comp_dil (h : YearHere W y) (hs : Std YY o) :
    Comp (plan p) W (o.dil grid y) := by
  have b : ExactRat model W (o.bump grid y) :=
    (ExactRat.mul (.rat_std ((hs.map (fun o => o.delta.1)).mono YY_le_TicketLvl))
      h.exact_width).add
      ((ExactRat.rat_std ((hs.map (fun o => o.delta.2)).mono YY_le_TicketLvl)).mul h.exact_spacing)
  have d : ExactRat model W (o.dil grid y) :=
    ((ExactRat.one.add b).inv.sub .one).congr (.of_all (Op.dil_eq ..).symm)
  refine d.computes fun a => ?_
  apply Budget.Bound.of_abs_le
  filter_upwards [Op.dil_le (h.alive a).late hs] with _ e
  rw [abs_one]
  exact e.trans (Real.rpow_le_one (cal.h_pos _).le (cal.h_le_one _) (by norm_num))

lemma comp_shift (h : YearHere W y) (hs : Std YY o) :
    Comp (plan p) W (o.shift grid y) := by
  have d : ExactRat model W (o.shift grid y / Real.pi) := by
    let s := hs.mono YY_le_TicketLvl
    refine (h.exact_h.mul
      ((((ExactRat.rat_std (s.map (fun o => o.tone.1))).div h.exact_radius).add
        ((ExactRat.rat_std (s.map (fun o => o.tone.2.1))).div h.exact_width)).add
        ((ExactRat.rat_std (s.map (fun o => o.tone.2.2))).div h.exact_spacing))).congr (.of_all ?_)
    intro _ _
    rw [Op.shift, Op.wave_grid, Op.rate_eq, mul_div_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  refine ((d.computes ?_).mul Comp.real_pi).congr (.of_all (div_mul_cancel₀ _ Real.pi_ne_zero))
  intro _ a
  apply Budget.Bound.of_abs_le
  have g : Ev (0 ≤ σR) := by upar
  filter_upwards [Op.shift_le (h.alive a).late hs, g] with _ e g
  rw [abs_one, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_self (abs_nonneg _) (by linarith only [Real.two_le_pi])).trans
    (e.trans (Real.rpow_le_one (cal.h_pos _).le (cal.h_le_one _) g))

end

theorem program_exec [Press] [PressOK] [DeviceOK] [ProfileExec] : WireExec where
  shift hy _ hs := comp_shift hy (hs.map op)
  dil hy _ hs := comp_dil hy (hs.map op)
  coeff hs := comp_coeff hs

/-! ## From Mailbox to printed trajectories

For each printer, the mailbox supplies a request per macro.
Use digital printing. -/

variable [Press]

omit [Device] in
lemma std_pr [PressOK] {z : Hy Printer} (hz : Ev (board.pr z)) : Std YY z :=
  (std_board.map (fun c => {z | c.pr z})).of_mem_finite (.of_forall board.finite_pr) hz

variable {z : Hy Printer}

omit [Device] in section

lemma pr_lane (hz : Ev (board.pr z)) : Ev (z.1.1.2 ∈ lanes laneN laneR) :=
  hz.mono fun h => (Finset.mem_product.mp h).2

lemma pr_slot (hz : Ev (board.pr z)) : Ev (z.1.1.1 < groups * m) :=
  hz.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).1

end

variable [Mailbox]

def request [UIdx] (z : Printer) (a : ℤ) : Spec.Spec1 :=
  payload (stack a z.1.1.1) z.1.1.2 z.1.2 z.2

def story [UIdx] (z : Printer) : Frames := frames (request z)

omit [Press] in
lemma request_payload [UIdx] (k l i j) :
    request ((cal.pen k l, i), j) (cal.macroOfStack k) = payload k l i j := by
  rw [request, stack_pen]
  rfl

variable [DeviceOK] [PressOK] [MailOK] [MailExec]

lemma request_feas (hz : Ev (board.pr z)) : PayloadFEAS (request z) where
  bound {a} hy := by
    let : Scale := ⟨cal.h (cal.yearOfMacro a)⟩
    have job : Job (stack a z.1.1.1) z.1.1.2 :=
      ⟨hy.alive.congr ((pr_slot hz).mono fun h => (year_stack h).symm), pr_lane hz⟩
    exact (MailOK.request job z.1.2 z.2).2.1.mono fun h q => (h q).1.trans (by norm_num)
  comp {_} {W a} ha q hq := by
    have hk : PrintHere W (stack a z.1.1.1) := by
      apply ha.print
      · filter_upwards [pr_slot hz] with _ h _ _
        exact macro_stack h
      · have hs := ((std_pr hz).map (fun z => z.1.1.1)).mono YY_le_TicketLvl
        refine (ExactRat.nat (.std hs)).congr (.of_all ?_)
        intro _ _
        rw [stack, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
    exact hk.dispatch fun e _ _ hw =>
      MailExec.comp hw (pr_lane hz) z.1.2 z.2 (hq.mono e)

lemma story_valid [PrintingOK] (hz : Ev (board.pr z)) {y : Hy ℕ} (hy : LateYear y) :
    Ev (PrintValid (story z) (request z) y) :=
  (request_feas hz).valid hy

end Execution

open CPU.Spec
open Decoder (Slots Dot Port)
open scoped Classical

attribute [local instance] hardware writer pacing

variable [Device] [Press]

/-! ## Per-row update

`pins` are the signals in a gate's four slots.
-/

section Rows
variable [UIdx]

namespace Tick
variable (f : Tick)

def pins (l : Label) (x : Arr) : Slots :=
  fun r => x (f.time l) (f.port l r)

def tags [Pilot] (l : Label) :=
  fun r => tag (f.time l) (f.port l r)

def join [Pilot] (l : Label) :=
  joinCoeff (f.time l) (f.gate l)

abbrev edge (l : Label) (r : Fin 4) (a : Atom) : Wire :=
  wire (f.port l r) a

def fire [Cabinet] (l : Label) (r : Fin 4) (a : Atom) (n : Fld) : Slots → Signal :=
  shot (f.edge l r a) ((f.prev l).time a.1) (f.prev l).y n

omit [Device]

lemma aperture (l r) : layout.aperture (f.port l r) = l.aperture r :=
  board.aperture ..

lemma incoming {l} (hl : board.has l) (r) :
    {w ∈ layout.wires | w.dst = f.port l r} =
      (board.recipe l r).image (f.edge l r) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_image]
  exact board.mem_incoming hl

end Tick

variable [Cabinet]

lemma offsite {i : ℤ} {t : Terminal} (h : locate t.gate i = none) (n x) :
    update n x i t = 0 := by
  refine Finset.sum_eq_zero ?_
  intro w hw
  have : recv w i = none := recv_off (by rw [(Finset.mem_filter.mp hw).2]; exact h)
  simp [Spec.line, this]

open Tick in
lemma Regular.pins_update {f : Tick} {l : Label} (h : Regular f l) (n x r) :
    f.pins l (update n x) r =
      ∑ a ∈ f.row l r, f.fire l r a n ((f.prev l).pins a.1 x) := by
  rw [pins, update, f.incoming h.has, Finset.sum_image (wire_injective _).injOn]
  rw [← Finset.sum_subset (s₁ := f.row l r) (fun _ => recipe_of_row)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Spec.line, h.recv_row ha, h.src ha]
    rfl
  · intro a ha nh
    rw [Spec.line, h.recv ha, ite_eq_right nh]

end Rows

/-! ## Filling -/

section
variable [UIdx]

def paste (x y : Arr) : Arr :=
  fun i t => if Γ t.gate i then x i t else y i t

variable [Cabinet]

def overwrite (n : Fld) (d x y : Arr) : Arr :=
  paste x (update n y + d)

def fill (n : Fld) (d x : Arr) : Arr :=
  (overwrite n d x)^[depth] 0

private lemma stable (hc : board.Valid) (n d x) (k : ℕ) (i t) (h : rank t.gate < k) :
    (overwrite n d x)^[k+1] 0 i t = (overwrite n d x)^[k] 0 i t := by
  induction k generalizing i t with
  | zero => cases h
  | succ k ih =>
    rw [Function.iterate_succ_apply', overwrite, paste]
    conv => rhs; rw [Function.iterate_succ_apply', overwrite, paste]
    split
    · rfl
    next ng =>
      congrm ?_ + _
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨mem, rfl⟩ := Finset.mem_filter.mp hw
      unfold Spec.line
      split
      · rfl
      next j y hr =>
        exact congrArg _ (funext fun _ => ih j _ (lt_of_lt_of_le
          (rank_recv hc mem hr ng) (Nat.le_of_lt_succ h)))

lemma fill_eq (hc : board.Valid) (n d x) :
    fill n d x = overwrite n d x (fill n d x) := by
  rw [fill, ← Function.iterate_succ_apply' (overwrite n d x)]
  funext i t; exact (stable hc _ _ _ _ _ _ (rank_lt _)).symm

lemma fill_at (hc : board.Valid) (n d x) {i t} (h : Γ t.gate i) :
    fill n d x i t = x i t := by
  rw [fill_eq hc, overwrite, paste, ite_eq_left h]

lemma fill_update (hc : board.Valid) (n d x) {i t} (h : ¬Γ t.gate i) :
    fill n d x i t = (update n (fill n d x) + d) i t := by
  conv => lhs; rw [fill_eq hc, overwrite, paste, ite_eq_right h]

/-- Exact off Γ (for zero additive source). -/
def Wired (n : Fld) (x : Arr) : Prop :=
  ∀ i t, (¬ Γ t.gate i) → x i t = update n x i t

lemma wired_fill (hc : board.Valid) (n x) : Wired n (fill n 0 x) :=
  fun _ _ h => by simpa only [add_zero] using fill_update hc n 0 x h

lemma Wired.pins {n x} (hx : Wired n x) {l : Label} (ns : ¬l.state) (f : Tick) :
    f.pins l x = f.pins l (update n x) :=
  funext fun _ => hx _ _ fun h => ns (by simpa [Tick.port] using h.2)

end

/-! ## Locating decoder blocks -/

namespace Block

def node (b : Block) : Dot → Label
  | .d j => .d b j
  | .p j => .pow b j

def label (b : Block) (p : Port) : Label := p.elim b.exit fun x => b.node x.1
def input (b : Block) (p : Port) : Fin 4 := p.elim b.slot Prod.snd

def opcode (b : Block) : Decoder.Op → Op
  | .rise .. => .id
  | .fall .. => .powered
  | .direct j _ k => .direct j k
  | .out => .exit b.target.isSome

section
omit [Device] [Press]

lemma not_state_exit (b : Block) : ¬ b.exit.state := by
  rcases b with ⟨_, _|_⟩ <;> exact Bool.false_ne_true

lemma not_state (b : Block) (p) : ¬ (b.label p).state := by
  rcases p with _ | ⟨(_|_), _⟩
  · exact b.not_state_exit
  all_goals exact Bool.false_ne_true

lemma logic (b : Block) (p) : (b.label p).kind ≠ .write := by
  rcases p with _ | ⟨(_|_), _⟩
  · rcases b with ⟨_, _|_⟩ <;> intro h <;> cases h
  all_goals intro h; cases h

lemma node_kind (b : Block) (x) : (b.node x).kind = .ordinary := by cases x <;> rfl

lemma node_ap (b : Block) (x i) : (b.node x).aperture i = x.ap := by cases x <;> rfl

end

variable [UIdx] {b : Block}

def atom (b : Block) (o : Decoder.Op) : Atom :=
  (b.node o.src, b.opcode o)

def link (b : Block) (f : Tick) (o : Decoder.Op) : Wire :=
  f.edge (b.label o.dst) (b.input o.dst) (b.atom o)

def gain (b : Block) : ℂ :=
  (if b.target.isSome then grid.guardGain else printGain) finalM

section
variable (hb : board.block b)
include hb

section
omit [Device]

lemma has_node {x} (hx : x ∈ Decoder.dots) : board.has (b.node x) := by
  cases x with
  | d => exact ⟨hb, (Decoder.d_mem _).mp hx⟩
  | p => exact ⟨hb, (Decoder.p_mem _).mp hx⟩

lemma has {p} (hp : p ∈ Decoder.ports) : board.has (b.label p) := by
  cases p
  · exact board.block_exit hb
  · exact has_node hb ((Decoder.some_mem _).mp hp)

lemma ap (p) : (b.label p).aperture (b.input p) = Decoder.portAp p := by
  cases p with
  | some x => exact node_ap ..
  | none =>
    rcases b with ⟨_, _ | ⟨n, i⟩⟩
    · rfl
    · exact ite_eq_right (hb.2 n i rfl).2

end

lemma in_row (f : Tick) {o} (ho : o ∈ Decoder.ops) :
    b.atom o ∈ f.row (b.label o.dst) (b.input o.dst) := by
  rw [Tick.row, ite_eq_right (fun h => b.not_state _ h.1)]
  cases o with
  | rise => exact Finset.mem_singleton_self _
  | fall => exact Finset.mem_insert_self ..
  | direct j r k =>
      have hk := ((Decoder.direct_mem j r k).mp ho).2
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  | out =>
      change _ ∈ board.home b.exit b.slot
      rw [board.exit_home hb]
      exact Finset.mem_singleton_self _

end

omit [Device] [Press] in
lemma src_link (b : Block) (f : Tick) (o) :
    (b.link f o).src = f.gate (b.node o.src) := by
  change pin (fromBank f.bank (b.node o.src)) (b.node o.src) = _
  rw [fromBank, node_kind, ite_eq_right (by decide)]
  rfl

omit [Device] [Press] in
lemma op_link (b : Block) (f : Tick) (o) : op (b.link f o) = b.opcode o :=
  op_wire ..

omit [Device] in
lemma coeff_link (b : Block) (f : Tick) (o) : coeff (b.link f o) = o.factor b.gain := by
  change (op _).coeff grid board = _
  rw [op_link]
  cases o with
  | fall => exact (neg_div ..).symm
  | _ => rfl

omit [Device] [Press] in
lemma next_link (b : Block) (f : Tick) (o) : (b.link f o).src.nextY f.y = f.y := by
  rw [src_link, Gate.nextY, Tick.gate, kind_pin, node_kind, ite_eq_right (by decide)]

lemma frame_link (hb : board.block b) (f : Tick) (o) :
    pulseFrame (b.link f o) f.y = o.frame f.y := by
  have dst : layout.aperture (b.link f o).dst = _ :=
    (f.aperture ..).trans (ap hb _)
  have src (r) : layout.aperture ⟨(b.link f o).src, r⟩ = o.src.ap := by
    rw [src_link]; exact (f.aperture ..).trans (node_ap ..)
  dsimp only [pulseFrame, Decoder.Op.frame]
  simp only [next_link, dst, src]
  congr 1
  · change Op.dil grid _ _ = _
    rw [op_link]
    cases o <;> rfl
  · change Op.shift grid _ _ = _
    rw [op_link, Op.shift, Op.wave_grid]
    cases o <;> first | rfl | exact mul_zero _

/-! ## Script

Extract a decoder object corresponding to one physical occurrence.
Its action on each instruction is precisely the corresponding wire firing.
-/

variable [Cabinet] [Pilot]

def script (b : Block) (f : Tick) (n : Fld) : Decoder where
  tag p := f.tags (b.label p) (b.input p)
  joinCoeff x := f.join (b.node x)
  table o := if o ∈ Decoder.ops then
    patch (b.link f o) (f.time (b.node o.src)) f.y n else 0

lemma table_script (b : Block) (f : Tick) (n : Fld) {o} (ho : o ∈ Decoder.ops) :
    (b.script f n).table o = patch (b.link f o) (f.time (b.node o.src)) f.y n :=
  ite_eq_left ho

lemma act (hb : board.block b) (f : Tick) (n : Fld) {o} (ho : o ∈ Decoder.ops) :
    (b.script f n).act f.y o = f.fire (b.label o.dst) (b.input o.dst) (b.atom o) n := by
  rw [Decoder.act, table_script _ _ _ ho, Tick.fire, f.prev_eq (b.not_state _),
    ← frame_link hb f]
  rfl

lemma act_rise (hb : board.block b) (f : Tick) (n : Fld)
    {j} (hj : j < cpOrder) (s) :
    (b.script f n).act f.y (.rise j s) = f.fire (.pow b j) s (.d b j, .id) n :=
  act hb f n ((Decoder.rise_mem j s).mpr hj)

end Block

section
variable [UIdx]

/-- At frames where the scheduler runs in full, every nonspecial
label is regular. -/
structure Full (f : Tick) : Prop where
  run : f.Run
  ready : Ready f.y
  valid : board.Valid

variable {f : Tick}

lemma Full.regular (hf : Full f) {l} (hl : board.has l) (hk : l.kind ≠ .write)
    (ns : ¬l.state) : Regular f l := by
  have s := hf.run.seat hl hk
  exact ⟨⟨s, hf.ready.warm _ rfl _ s⟩, hf.ready, by rw [f.prev_eq ns]; exact hf.ready, hf.valid⟩

variable [Cabinet] {n : Fld} {x : Arr}

lemma Wired.home (h : Wired n x) (hf : Full f) {l} (hl : board.has l)
    (hk : l.kind ≠ .write) (ns : ¬l.state) (s) :
    f.pins l x s = ∑ a ∈ board.home l s, f.fire l s a n (f.pins a.1 x) := by
  rw [h.pins ns, (hf.regular hl hk ns).pins_update,
    Tick.row, ite_eq_right (fun e => ns e.1), f.prev_eq ns]

namespace Wired

variable [Pilot] {b : Block} (h : Wired n x) (hf : Full f) (hb : board.block b)
include h hf hb

lemma halfway {j} (hj : j < cpOrder) :
    f.pins (.pow b j) x =
      ((b.script f n).act f.y).halfway j (f.pins (.d b j) x) := by
  funext s
  rw [h.home hf (l := .pow b j) ⟨hb, hj⟩, Board.home, Finset.sum_singleton,
    Decoder.Runner.halfway, Block.act_rise hb f n hj]
  all_goals intro e; cases e

lemma reset {j} (hj : j < cpOrder) :
    f.pins (.d b (j+1)) x =
      ((b.script f n).act f.y).reset j (f.pins (.d b j) x) := by
  funext s
  rw [h.home hf (l := .d b (j+1)) ⟨hb, hj⟩ (by intro e; cases e) (by intro e; cases e),
    Board.home, Board.direct, Finset.sum_insert, Finset.sum_image,
    Decoder.Runner.reset, ← h.halfway hf hb hj, Decoder.Runner.bypass]
  · rw [Block.act hb f n ((Decoder.fall_mem j s).mpr hj)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro k hk
    rw [Block.act hb f n ((Decoder.direct_mem j s k).mpr ⟨hj, hk⟩)]
    rfl
  · intro k _ k' _ e; cases e; rfl
  · simp

lemma stage {j} (hj : j ≤ cpOrder) :
    f.pins (.d b j) x =
      ((b.script f n).act f.y).stage (f.pins (.d b 0) x) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [h.reset hf hb hj, ih (Nat.le_of_succ_le hj)]
    rfl

/-- The block is consistent: it delivers the result of running the script
on the actual seed. -/
lemma run :
    f.pins b.exit x b.slot = (b.script f n).run f.y (f.pins (.d b 0) x) := by
  rw [h.home hf (board.block_exit hb) (b.logic none) b.not_state_exit,
    board.exit_home hb, Finset.sum_singleton, Decoder.run, Decoder.Runner.run,
    ← h.stage hf hb le_rfl, Block.act hb f n Decoder.out_mem]
  rfl

end Wired
end

attribute [local instance] hardwareOK writerOK pacingOK

section
variable [Scale]

lemma Step.full [DeviceOK] [PressOK] {f : Hy Tick} (h : Step f) : Ev (Full f) :=
  filter_all _ => ⟨¡h.run, ¡(ready h.year), ¡board_valid⟩

/-- A block performance in one frame. -/
structure Showing (f : Hy Tick) (b : Hy Block) : Prop where
  step : Step f
  valid : Ev (board.block b)

namespace Showing

variable {f : Hy Tick} {b : Hy Block} (h : Showing f b)
include h

lemma pr : Ev (board.pr b.p) := h.valid.mono And.left

lemma slot {p : Hy Port} (hp : Ev (p ∈ Decoder.ports)) : Slot f (b.label p) :=
  h.step.slot (filter_all _ => Block.has ¡h.valid ¡hp)
    (.of_forall (b.logic p))

lemma exit : Slot f b.exit :=
  h.slot (.of_forall Decoder.none_mem)

lemma node {x : Hy Dot} (hx : Ev (x ∈ Decoder.dots)) : Slot f (b.node x) :=
  h.slot (p := some (x, 0)) (hx.mono (fun e => (Decoder.some_mem _).mpr e))

lemma seed : Slot f (.d b 0) :=
  h.node (x := .d 0) (.of_forall ((Decoder.d_mem _).mpr (Nat.zero_le _)))

lemma enabled {x : Hy Dot} (hx : Ev (x ∈ Decoder.dots)) :
    Ev (f.Enabled (b.node x)) := by
  filter_upwards [hx, h.step.run, (h.node hx).has] with _ hx hr ha
  refine ⟨ha, hr, by rw [Block.node_kind]; decide, ?_, ?_⟩
  · cases x <;> intro e <;> cases e
  · rw [Block.node_kind]; intro e; cases e

variable {o : Hy Decoder.Op} (ho : Ev (o ∈ Decoder.ops))
include ho

lemma dst : Slot f (b.label o.dst) := h.slot (ho.mono Decoder.dst_mem)

variable [DeviceOK] [PressOK]

lemma receives :
    Recv (b.link f o) (f.time (b.label o.dst)) (f.time (b.node o.src)) f.y := by
  have hr := (h.dst ho).receives (filter_all _ => Block.in_row ¡h.valid f ¡ho)
  refine ⟨hr.mem, hr.alive, ?_⟩
  filter_upwards [hr.eq] with _ e
  rw [f.prev_eq (b.not_state _)] at e
  exact e

lemma sends : Send (b.link f o) (f.time (b.node o.src)) f.y :=
  (h.receives ho).sends

lemma arrive :
    Ev (arrive (b.link f o) (f.time (b.node o.src)) f.y = f.time (b.label o.dst)) :=
  (h.receives ho).at_arrival.mono Eq.symm

end Showing

end

/-! ## The decoding window at a write -/

def editor [UIdx] (k : ℤ) (l : Lane) (i j : Fin 4) : Block :=
  ⟨((cal.pen k l, i), j), none⟩

lemma editing [Scale] {k : Hy ℤ} {l : Hy Lane} (h : Job k l) (i j : Hy (Fin 4)) :
    Showing (task k) (editor k l i j) :=
  ⟨task_step h, filter_all _ => board.print ¡h.pen_mem⟩

/-- Duration from seed to exit (atoms). -/
def delay [UIdx] : ℤ := (board.gap : ℤ) + board.depthTime cpOrder

omit [Device] in
lemma Block.exit_offset [UIdx] (b : Block) : board.offset b.exit = board.endTime b := by
  rcases b with ⟨_, _|_⟩ <;> rfl

omit [Device] in
lemma Block.label_offset [UIdx] (b : Block) {p} (hp : p ∈ Decoder.ports) :
    board.offset b.exit - delay ≤ board.offset (b.label p) ∧
    board.offset (b.label p) ≤ board.offset b.exit := by
  have pos j : 0 ≤ board.depthTime j := by unfold Board.depthTime; positivity
  have mono : Monotone board.depthTime := fun _ _ h =>
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by positivity)
  cases p with
  | none =>
    refine ⟨sub_le_self _ (add_nonneg (by omega) (pos _)), le_rfl⟩
  | some x =>
    have hx := (Decoder.some_mem x).mp hp
    rw [exit_offset, delay]
    rcases x with ⟨(j|j), s⟩
    · rw [show b.label _ = .d b j from rfl, Board.offset, Board.seedTime,
        show board.resets = cpOrder from rfl]
      have := mono ((Decoder.d_mem j).mp hx)
      have := pos j
      omega
    · rw [show b.label _ = .pow b j from rfl, Board.offset, Board.seedTime,
        show board.resets = cpOrder from rfl]
      have := mono ((Decoder.p_mem j).mp hx).le
      have := pos j
      omega

lemma delay_bound : Ev (∀ k l, readBeg k l ≤
    cal.ending k l - delay * cal.slip (cal.yearOfStack k)) := by
  have u : Ev (5 * m * (6*r) + (gapAtoms + cpOrder * (2*gapAtoms)) ≤ D0 * m * (6*r)) := by upar
  filter_upwards [u] with _ h k l
  have h' : 5 * (cal.m : ℤ) * cal.stackAtoms + delay ≤ D0 * (m : ℤ) * cal.stackAtoms := by
    unfold delay Board.depthTime
    exact_mod_cast h
  rw [readBeg, Calendar.ending, sub_sub, Calendar.stackCycles, Int.natCast_mul,
    ← mul_assoc, ← mul_assoc (5 * (cal.m : ℤ)), ← add_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h' (by positivity)) _

lemma Block.window [UIdx] (b : Block) (f : Tick) {p} (hp : p ∈ Decoder.ports) :
    f.time b.exit - delay * cal.slip f.y ≤ f.time (b.label p) ∧
    f.time (b.label p) ≤ f.time b.exit := by
  rw [Tick.time_eq, Tick.time_eq, add_sub_assoc, ← sub_mul]
  have g := Int.natCast_nonneg (cal.slip f.y)
  have v := b.label_offset hp
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right v.1 g),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right v.2 g)⟩

lemma editor_time [UIdx] (k) (l i j) :
    (task k).time (editor k l i j).exit = cal.ending k l :=
  task_end k l i

lemma editor_window :
    Ev (∀ k l i j, ∀ p ∈ Decoder.ports,
      readBeg k l ≤ (task k).time ((editor k l i j).label p) ∧
      (task k).time ((editor k l i j).label p) ≤ cal.write k) := by
  filter_upwards [delay_bound] with _ g k l i j p hp
  have v := (editor k l i j).window (task k) hp
  rw [editor_time] at v
  exact ⟨(g k l).trans v.1,
    v.2.trans ((cal.ending_lt_sense k l).trans (cal.sense_lt_write k l)).le⟩

/-! ## Calendar inputs throughout a decoding -/

open Feas
variable [Session]

structure Visible (W : Work) (f : Var Tick) (b : Hy Block) (bank : Hy Bool)
    (orig : Var ℤ) : Prop where
  showAt [Point] : Active W → Showing f b
  bank : Here W (f.bank = bank)
  year : YearHere W f.y
  offset {p : Hy Port} : Ev (p ∈ Decoder.ports) →
    Comp (plan .low) W (E := ℝ) ((f.time (b.label p) : ℝ) - orig)
  plate {p : Hy Port} : Ev (p ∈ Decoder.ports) →
    PlateHere W (cal.label (f.time (b.label p)))

variable {W : Work} {bank : Hy Bool}

namespace Visible
variable {f : Var Tick} {b : Hy Block} {orig : Var ℤ}
  (h : Visible W f b bank orig)
include h

lemma fixed_gate (l : Hy Label) : Here W (f.gate l = pin bank l) :=
  h.bank.map (congrArg (pin · _))

lemma fixed_link (o : Hy Decoder.Op) :
    ∃ w : Hy Wire, Here W (b.link f o = w) :=
  ⟨wire ⟨pin bank (b.label o.dst), b.input o.dst⟩ (b.atom o),
    (h.fixed_gate _).map (congrArg (fun g => wire ⟨g, _⟩ _))⟩

end Visible

lemma visible_editor [DeviceOK] [PressOK] {k : Var ℤ} {s : Hy ℕ} (h : WriteHere W k bank s)
    {l : Hy Lane} (hl : Ev (l ∈ lanes laneN laneR)) (i j : Hy (Fin 4)) :
    ∃ b : Hy Block, Here W (editor k l i j = b) ∧ Visible W (task k) b bank (cal.write k) := by
  let b : Hy Block := ⟨(((s, l), i), j), none⟩
  have eq : Here W (editor k l i j = b) :=
    h.pen.map (congrArg (fun u => Block.mk ((u, i), j) none))
  have valid : Ev (board.block b) :=
    filter_all _ => board.print ¡(h.mem_pen hl)
  have he : Here W ((task k).time b.exit = cal.ending k l) := by
    filter_upwards [eq] with _ e _ a
    rw [← e a]
    exact editor_time _ _ _ _
  have C (v : Hy Label) (hv : Ev (board.has v)) :
      Comp (plan .low) W (E := ℝ)
        (((task k).time v : ℝ) - cal.write k) := by
    have hs : Std TicketLvl (board.offset v - board.offset b.exit) := by
      refine Std.mono ?_ YY_le_TicketLvl
      ustd [std_label hv, std_label (valid.mono board.block_exit), std_board]
    refine ((h.ending (std_lane hl)).add ((Comp.int_std hs).mul h.year.slip)).congr ?_
    filter_upwards [he] with _ e _ a
    rw [← e a, Tick.time_eq, Tick.time_eq]
    push_cast
    dsimp only [task]
    rw [sub_mul]
    abel
  have has {p : Hy Port} (hp : Ev (p ∈ Decoder.ports)) : Ev (board.has (b.label p)) :=
    filter_all _ => Block.has ¡valid ¡hp
  refine ⟨b, eq, fun a => ⟨task_step (h.job hl a), valid⟩, h.bank, h.year,
    fun hp => C _ (has hp), ?_⟩
  intro p hp
  refine h.plate_decoder hl ?_ (C _ (has hp))
  filter_upwards [editor_window, eq, hp] with _ win e hp _ a
  rw [← e a]
  exact win _ _ _ _ _ hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Compile.program_exec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile
