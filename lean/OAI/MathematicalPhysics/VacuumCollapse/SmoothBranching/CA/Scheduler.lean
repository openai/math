module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA.Machine
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# Universal CA: command scheduler

Task: a sequence of events, to be executed at given epochs, sufficiently
far apart. At each event and on each site we have a packet: output
slots, one bit of execution date and final-event flag. There is a Tiny
command producing packets, using as input event and site indices,
advice and compiled program bits ("self").

Here we implement an appropriate scheduler. We show that its output is
correct given a successful command with event dates well separated
relative to the time bound. And that each scheduling step is a finite
two-way scan on a tape of length n with **fixed** alphabet and scanners
(even across different Tiny commands). Thus compatible with local
evolution, one step per epoch of n CA ticks, with outputs at the
promised epochs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open Exec hiding Program

/-! ## Alphabet -/

/-- Immutable tape tracks: workspace and row marks, with advice and
self bits at those marks. Self is one-hot encoding of program text. -/
structure ROM where
  area : Bool
  mark : Bool
  advice : Bool
  code : Op → Bool
deriving Fintype

/-- Boot data: repeated endpoint markers and ROM tracks, repeated
at granularity d. -/
structure Boot where
  left : Bool
  right : Bool
  rom : ROM
deriving Fintype

structure Out where
  print : Bool
  guard : Bool
  tx : Boot
deriving Fintype

structure Packet where
  date : Bool
  last : Bool
  slot : Fin 4 → Out
deriving Fintype

structure Frame where
  base : Out
  slot : Fin 4 → Out
deriving Fintype

instance : Zero ROM := ⟨⟨false, false, false, fun _ => false⟩⟩
instance : Zero Boot := ⟨⟨false, false, 0⟩⟩
instance : Zero Out := ⟨⟨false, false, 0⟩⟩
instance : Zero Packet := ⟨⟨false, false, fun _ => 0⟩⟩
instance : Nonempty Packet := ⟨0⟩
instance : Zero Frame := ⟨⟨0, fun _ => 0⟩⟩

/-! ## Command input/output encoding -/

def Packet.encode (p : Packet) : ℕ := (Fintype.equivFin Packet p).val

/-- Decode by equality with packet codes (modulo word capacity). No guarantee
if width too small. -/
def decode {w} (x : Word w) : Packet :=
  Classical.epsilon (fun p : Packet => x = ofNat w p.encode)

theorem decode_spec {w} {x : Word w} (hw : Fintype.card Packet ≤ 2^w)
    {p : Packet} (e : x.val = p.encode) : decode x = p := by
  have val q : (ofNat w (Packet.encode q)).val = q.encode :=
    Nat.mod_eq_of_lt ((Fintype.equivFin Packet q).isLt.trans_le hw)
  have h : x = ofNat w (decode x).encode :=
    Classical.epsilon_spec (p := fun p : Packet => x = ofNat w p.encode)
      ⟨p, Fin.ext (e.trans (val p).symm)⟩
  exact (Fintype.equivFin Packet).injective
    (Fin.ext ((val _).symm.trans ((congrArg Fin.val h).symm.trans e)))

inductive Field
| advice | code (o : Op) | event | site
deriving Fintype

def arity := Fintype.card Field

def field : Fin arity ≃ Field := (Fintype.equivFin Field).symm

def input (a : ℕ) (src : Op → ℕ) (b i : ℕ) : Field → ℕ
| .advice => a
| .code o => src o
| .event => b
| .site => i

def args (w a : ℕ) (src : Op → ℕ) (b i : ℕ) : Tuple w arity :=
  fun j => ofNat w (input a src b i (field j))

def source (p : Program) (o : Op) : ℕ :=
  p.foldr (fun a x => 2^1 * x + (decide (a = o)).toNat) 0

lemma source_bit (p : Program) (o : Op) (j : ℕ) :
    (source p o).testBit j = decide (p[j]? = some o) := by
  induction p generalizing j with
  | nil => simp [source]
  | cons a p ih =>
    change (2^1 * source p o + (decide (a = o)).toNat).testBit j = _
    rw [Nat.testBit_two_pow_mul_add _ (by cases decide (a = o) <;> decide)]
    cases j with
    | zero =>
      rw [ite_eq_left (by decide), Nat.testBit_bool_toNat]
      simp
    | succ j => simp [ih]

lemma bit_ofNat {w j} (h : j < w) (k) : bit (ofNat w k) j = k.testBit j := by
  change (k % 2^w).testBit j = _
  simp [h]

/-! ## Hardware -/

structure HW where
  n : ℕ
  w : ℕ
  advice : ℕ
  prog : Program

namespace HW

variable (h : HW)

structure OK : Prop where
  pos : 0 < h.w
  fit : h.w * h.w ≤ h.n
  length : h.prog.length ≤ h.w

def args (b i) := CA.args h.w h.advice (source h.prog) b i

def rom (i : ℕ) : ROM :=
  let row := Work.row h.w
  ⟨Work.area h.w i,
   row.mark i,
   row.bin (ofNat _ h.advice) i,
   fun o => row.bin (ofNat _ (source h.prog o)) i⟩

lemma rom_text {i} (m : (Work.row h.w).mark i = true) (o) :
    (h.rom i).code o = decide (h.prog[(Work.row h.w).pos i]? = some o) := by
  have r : (Work.row h.w).pos i < h.w :=
    lt_of_le_of_lt (min_le_left ..) (of_decide_eq_true ((Work.mark ..).mp m).1)
  simp only [rom, Lane.bin, m, bit_ofNat r, source_bit, Bool.true_and]

end HW

/-! ## Scheduler evolution -/

namespace HW

/-- State variables (in addition to epoch counter and immutable hardware).

When not halted, we are preparing for event `b`. The buffer up to `site` is
done. When site < n, next task is to issue this site's packet (`busy` if
computation ongoing). Otherwise we are waiting for the event. -/
structure State (h : HW) where
  frame : ℕ → Frame
  halt : Bool
  b : ℕ
  site : ℕ
  buf : ℕ → Packet
  busy : Bool
  cpu : CPU h.w

def init (h : HW) : State h :=
  ⟨fun _ => 0, false, 0, 0, fun _ => 0, false, CPU.start []⟩

namespace State

variable {h : HW} (s : h.State)

def hold := { s with
  frame := fun i => ⟨(s.frame i).slot 3, fun _ => (s.frame i).slot 3⟩ }

def loading := { s.hold with
  busy := true
  cpu := CPU.start (List.ofFn (h.args s.b s.site)) }

def deposit := { s.hold with
  site := s.site + 1
  busy := false
  buf := fun i => if i = s.site then decode (CPU.top s.cpu.a) else s.buf i }

def executing (o : Op) := { s.hold with cpu := s.cpu.exec o }

def process : Option Op → h.State
| none => s.deposit
| some o => s.executing o

def work := if s.busy then s.process h.prog[s.cpu.pc]? else s.loading

def fire := { s with
  frame := fun i => ⟨(s.frame i).slot 3, (s.buf i).slot⟩
  halt := (s.buf 0).last
  b := s.b + 1
  site := 0 }

/-- Current epoch is k + 1; next epoch fires? (if buffer ready) -/
def Due (k : ℕ) := ∀ i < h.n, (k+2).testBit i = (s.buf i).date

open Classical in
/-- One scheduling step per epoch. If halted, the computation ends
and this value is immaterial. -/
def step (k) :=
  if s.site < h.n then s.work else if s.Due k then s.fire else s.hold

end State

/-- State at epoch k + 1. -/
def sched (h : HW) : ℕ → h.State := Nat.rec h.init (fun k s => s.step k)

end HW

/-! ## One step is a pair of finite scans -/

namespace HW
open Work

-- Sigma chain in deriving, TC proof-size estimate loose with sharing.

set_option synthInstance.maxSize 4096 in
/-- Scheduler tape symbol. -/
structure Symbol where
  rom : ROM
  count : Bool
  frame : Frame
  halt : Bool
  b : Bool
  site : Bool
  siteUnary : Bool
  buf : Packet
  busy : Bool
  cpu : CPU.Bits
deriving Fintype

def symbol (h : HW) (k : ℕ) (s : h.State) (i : ℕ) : Symbol :=
  ⟨h.rom i,
   (Lane.full h.n).bin (ofNat _ k) i,
   s.frame i,
   s.halt,
   (row h.w).bin (ofNat _ s.b) i,
   (row h.w).bin (ofNat _ s.site) i,
   (Lane.full h.n).unary s.site i,
   s.buf i,
   s.busy,
   s.cpu.bits i⟩

/-- Initial tape, locally determined by immutable tracks. -/
def Symbol.init (r : ROM) : Symbol :=
  ⟨r, false, 0, false, false, false, false, 0, false, .clear⟩

lemma symbol_init (h : HW) (i) :
    h.symbol 0 h.init i = Symbol.init (h.rom i) := by
  simp [symbol, init, ofNat, CPU.bits_clear, Symbol.init]

structure Scenario where
  h : HW
  k : ℕ
  s : h.State
  ok : h.OK

def tapes : Tapes Scenario where
  n g := g.h.n
  Symbol := Symbol
  symbol g := g.h.symbol g.k g.s

def next (g : Scenario) := g.h.symbol (g.k+1) (g.s.step g.k)

end HW

end
end

noncomputable section
namespace HW
namespace Auto
open Exec hiding Program
open Work
lemma rom : Read tapes (fun g => g.h.rom) := tapes.read.map Symbol.rom

lemma workOK : Work.OK tapes (fun g => g.h.w) :=
  ⟨fun g => g.ok.pos, fun g => g.ok.fit, rom.map ROM.area, rom.map ROM.mark⟩

lemma full : Lane.OK tapes (fun g => Lane.full g.h.n) := Lane.full_ok _

lemma count :
    Read tapes (fun g => (Lane.full g.h.n).bin (ofNat _ (g.k + 1))) := by
  simp only [ofNat_succ]
  exact full.inc (tapes.read.map Symbol.count)

abbrev bin (x : Scenario → ℕ) :=
  Read tapes (fun g => (row g.h.w).bin (ofNat _ (x g)))

lemma inc {x} (a : bin x) : bin (fun g => x g + 1) := by
  simpa only [bin, ofNat_succ] using workOK.lane.inc a

lemma frame : Read tapes (fun g => g.s.frame) := tapes.read.map Symbol.frame
lemma halt : Read tapes (fun g _ => g.s.halt) := tapes.read.map Symbol.halt
lemma b : bin (fun g => g.s.b) := tapes.read.map Symbol.b
lemma site : bin (fun g => g.s.site) := tapes.read.map Symbol.site
lemma siteUnary : Read tapes (fun g => (Lane.full g.h.n).unary g.s.site) :=
  tapes.read.map Symbol.siteUnary
lemma buf : Read tapes (fun g => g.s.buf) := tapes.read.map Symbol.buf
lemma busy : Read tapes (fun g _ => g.s.busy) := tapes.read.map Symbol.busy
lemma cpu : CPU.Can tapes (fun g => g.s.cpu) := tapes.read.map Symbol.cpu

lemma here : Read tapes (fun g i => i = g.s.site) :=
  (full.here siteUnary).congr (by simp [Lane.full])

lemma due : Read tapes (fun g _ => g.s.Due g.k) := by
  suffices r : Read tapes (fun g i => (g.k+2).testBit i) from
    ((r.pair buf).map (fun x : Bool × Packet => x.1 = x.2.date)).all
  refine (full.inc count).congr fun g i hi => ?_
  rw [← ofNat_succ]
  change (true && bit _ i) = _
  rw [Bool.true_and]; exact bit_ofNat hi _

lemma result : Read tapes (fun g _ => decode (CPU.top g.s.cpu.a)) := by
  have r : Read tapes (fun g _ p => CPU.top g.s.cpu.a = ofNat _ (Packet.encode p)) :=
    Read.pi fun p => workOK.lane.equal (cpu.top workOK) (workOK.lane.ofNat p.encode)
  exact r.map Classical.epsilon

def target (g : Scenario) := g.h.symbol (g.k+1)

abbrev Can (s : ∀ g : Scenario, g.h.State) := Read tapes (fun g => target g (s g))

lemma make {s : ∀ g : Scenario, g.h.State}
    (f : Read tapes (fun g => (s g).frame))
    (h : Read tapes (fun g _ => (s g).halt))
    (b : bin (fun g => (s g).b)) (j : bin (fun g => (s g).site))
    (u : Read tapes (fun g => (Lane.full g.h.n).unary (s g).site))
    (p : Read tapes (fun g => (s g).buf))
    (v : Read tapes (fun g _ => (s g).busy))
    (c : CPU.Can tapes (fun g => (s g).cpu)) :
    Can s :=
  (((rom.pair count).pair (f.pair h)).pair
    ((b.pair j).pair ((u.pair p).pair (v.pair c)))).map
    fun (((r,k),f,h),(b,j),(u,p),v,c) => (⟨r,k,f,h,b,j,u,p,v,c⟩ : Symbol)

lemma held : Read tapes (fun g => g.s.hold.frame) :=
  frame.map (fun f => (⟨f.slot 3, fun _ => f.slot 3⟩ : Frame))

lemma hold : Can (fun g => g.s.hold) :=
  make held halt b site siteUnary buf busy cpu

lemma loading : Can (fun g => g.s.loading) := by
  refine make held halt b site siteUnary buf (.const true)
    (CPU.Can.load workOK (fun g => g.h.args g.s.b g.s.site) ?_)
  intro j
  unfold HW.args CA.args
  cases field j with
  | advice => exact rom.map ROM.advice
  | code o => exact rom.map (fun r => r.code o)
  | event => exact b
  | site => exact site

lemma deposit : Can (fun g => g.s.deposit) := by
  classical
  refine make held halt b (inc site) (full.unary_succ siteUnary) ?_ (.const false) cpu
  refine (here.pair (result.pair buf)).via (fun (e,p,q) => if e then p else q) ?_
  intro g i _
  by_cases h : i = g.s.site <;> simp [State.deposit, h]

lemma executing (o) : Can (fun g => g.s.executing o) :=
  make held halt b site siteUnary buf busy (cpu.exec workOK o)

lemma process (o) : Can (fun g => g.s.process o) := by
  cases o with
  | none => exact deposit
  | some o => exact executing o

def hot (x : Option Op) (o : Op) := decide (x = some o)

lemma injective : Function.Injective hot := by
  rintro (_|o) (_|p) e
  · rfl
  · simpa [hot] using congrFun e p
  · simpa [hot] using congrFun e o
  · simpa [hot] using congrFun e p

lemma fetch : Read tapes (fun g _ => g.h.prog[g.s.cpu.pc]?) := by
  refine cpu.fetch workOK _ (fun g => g.ok.length) ?_
  refine rom.via (fun r => if r.mark then Function.invFun hot r.code else none) ?_
  intro g i _
  have m : (g.h.rom i).mark = (row g.h.w).mark i := rfl
  rw [m]
  split
  · rename_i h
    rw [show _ = hot _ from funext (g.h.rom_text h)]
    exact Function.leftInverse_invFun injective _
  · rfl

lemma work : Can (fun g => g.s.work) :=
  (busy.map (· = true)).branch target
    (fetch.select (z := fun o g => target g (g.s.process o)) process) loading

lemma firstLast : Read tapes (fun g _ => (g.s.buf 0).last) := by
  refine Read.of_eq fun c => ?_
  refine ((Read.first.pair buf).map
    (fun x : Prop × Packet => x.1 ∧ x.2.last = c)).some.congr ?_
  intro g i hi
  simp [Nat.zero_lt_of_lt hi]

lemma fire : Can (fun g => g.s.fire) := by
  refine make ?_ firstLast (inc b) (workOK.lane.ofNat 0) full.unary_zero buf busy cpu
  exact (frame.pair buf).map (fun (f,p) => (⟨f.slot 3, p.slot⟩ : Frame))

lemma more : Read tapes (fun g _ => g.s.site < g.h.n) :=
  here.some.congr (by simp [tapes])

end Auto

open Auto in
/-- Next-symbol channel readable uniformly. -/
public lemma read : Read tapes next := by
  classical
  exact more.branch target work (due.branch target fire hold)

end HW
end

/-! ## Jobs and compilation -/

@[expose] public section
noncomputable section

open Exec hiding Program

/-- Sequence of events, b = 0 through last, with dates (epoch numbers)
and outputs for each site and slot. -/
structure Job where
  last : ℕ
  date : ℕ → ℕ
  slot : ℕ → ℕ → Fin 4 → Out

namespace Job

variable (j : Job)

def packet (b i : ℕ) : Packet :=
  ⟨(j.date b).testBit i, decide (b = j.last), j.slot b i⟩

/-- Timing constraints. -/
structure Timing (n work : ℕ) : Prop where
  start : 1 + n * (work + 2) < j.date 0
  gap (b) : b < j.last → j.date b + n * (work + 2) < j.date (b+1)
  fit : j.date j.last < 2^n

/-- Job implemented by calling the processor on standard arguments. -/
structure Runs (h : HW) (time : ℕ) : Prop where
  hw : h.OK
  timing : j.Timing h.n time
  run (b i) : b ≤ j.last → i < h.n →
    ∃ s, CPU.Run h.prog time (CPU.start (List.ofFn (h.args b i))) s ∧
      s.pc = h.prog.length ∧ decode (CPU.top s.a) = j.packet b i

end Job

abbrev Command := Fn arity 1

/-- Compilation product. -/
structure Build where
  prog : Program
  reserve : ℕ
  exponent : ℕ

namespace Build

variable (c : Build)

def hw (n w advice : ℕ) : HW := ⟨n, w, advice, c.prog⟩

/-- Compiler guarantee: the built program implements any job so long
as the command is correct, subject to width and timing constraints. -/
def Correct (f : Command) : Prop :=
  ∀ (j : Job) (n w advice : ℕ), c.reserve ≤ w → w*w ≤ n →
    j.Timing n ((2^w)^c.exponent) →
    (∀ b i, b ≤ j.last → i < n → (f w (args w advice (source c.prog) b i) 0).val =
      (j.packet b i).encode) →
    ∃ time, j.Runs (c.hw n w advice) time

end Build

lemma Job.Timing.mono {j : Job} {n t t'} (a : j.Timing n t) (e : t' ≤ t) : j.Timing n t' :=
  have m k : k + n*(t'+2) ≤ k + n*(t+2) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.add_le_add_right e _)) _
  ⟨(m _).trans_lt a.start, fun b l => (m _).trans_lt (a.gap b l), a.fit⟩

theorem compile {f : Command} (hf : Tiny f) : ∃ c : Build, c.Correct f := by
  obtain ⟨p, t, r, e, h⟩ := CPU.compile hf
  refine ⟨⟨p, r + Fintype.card Packet + 1, e⟩, ?_⟩
  intro j n w a hw hn hj goal
  change r + Fintype.card Packet + 1 ≤ w at hw
  obtain ⟨len, time, run⟩ := h w (by omega)
  refine ⟨t w, ⟨show 0 < w by omega, hn, len⟩, hj.mono time, ?_⟩
  intro b i hb hi
  refine ⟨_, run _, rfl, ?_⟩
  have size : Fintype.card Packet ≤ 2^w :=
    le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := w)))
  simp only [List.ofFn_succ]
  exact decode_spec size (goal b i hb hi)

/-! ## Emission guarantee -/

namespace Job

variable (j : Job)

/-- Scheduler observations at epoch k+1. -/
structure Emits (k : ℕ) {h : HW} (s : h.State) : Prop where
  halt : s.halt = true ↔ k + 1 = j.date j.last
  event (b) : b ≤ j.last → k + 1 = j.date b → ∀ i, i < h.n →
    (s.frame i).slot = j.slot b i
  hold : (¬∃ b ≤ j.last, k + 1 = j.date b) → ∀ i a,
    (s.frame i).slot a = (s.frame i).base

namespace Timing

variable {j} {n t : ℕ} (tm : j.Timing n t)
include tm

lemma strict {a b} (e : a < b) (l : b ≤ j.last) : j.date a < j.date b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := tm.gap b l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|e
    · omega
    · exact (ih e (by omega)).trans (by omega)

lemma mono_date {a b} (e : a ≤ b) (l : b ≤ j.last) : j.date a ≤ j.date b :=
  e.eq_or_lt.elim (fun e => le_of_eq (congrArg _ e)) (fun e => (tm.strict e l).le)

lemma one_lt {a} (e : a ≤ j.last) : 1 < j.date a :=
  (lt_of_le_of_lt (Nat.le_add_right ..) tm.start).trans_le (tm.mono_date (Nat.zero_le a) e)

end Timing
end Job

end
end

/-! ## Scheduler proof -/

noncomputable section

lemma CPU.Run.cases_first {w} {p : Program} {k} {s t : CPU w} (r : Run p k s t) :
    (k = 0 ∧ s = t) ∨ ∃ o k', k = k'+1 ∧ p[s.pc]? = some o ∧ Run p k' (s.exec o) t := by
  induction r with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc _ f ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | ⟨o,k,rfl,h,r⟩
    · exact ⟨_,_,rfl,f,.nil _⟩
    · exact ⟨o,_,rfl,h,r.snoc f⟩

namespace Job
open HW

variable {h : HW}

/-- Progress invariant at epoch k+1 before halt. Either idle with
full per-site budget for each remaining site, or with a suffix of CPU
execution plus one deposit step budgeted for the current site. We always
budget one final firing step. -/
structure Live (j : Job) (t k : ℕ) (s : h.State) : Prop where
  halt : s.halt = false
  active : s.b ≤ j.last
  past : ∀ b < s.b, j.date b ≤ k+1
  buf : ∀ i < s.site, s.buf i = j.packet s.b i
  progress :
    (s.busy = false ∧ k+1 + (h.n-s.site)*(t+2) < j.date s.b) ∨
    (s.busy = true ∧ s.site < h.n ∧ ∃ m u,
      k+1 + (m+1) + (h.n-(s.site+1))*(t+2) < j.date s.b ∧
      CPU.Run h.prog m s.cpu u ∧ u.pc = h.prog.length ∧
      decode (CPU.top u.a) = j.packet s.b s.site)

def Inv (j : Job) (t k : ℕ) (s : h.State) : Prop :=
  j.Emits k s ∧ (k+1 < j.date j.last → j.Live t k s)

variable {j : Job} {t : ℕ} {k : ℕ} {s : h.State}

lemma Inv.init (r : j.Runs h t) : Inv j t 0 h.init := by
  constructor
  · refine ⟨iff_of_false Bool.false_ne_true (r.timing.one_lt le_rfl).ne, ?_,
      fun _ _ _ => rfl⟩
    exact fun b e bad => ((r.timing.one_lt e).ne bad).elim
  · exact fun _ => ⟨rfl, Nat.zero_le _, fun _ e => (Nat.not_lt_zero _ e).elim,
      fun _ e => (Nat.not_lt_zero _ e).elim, .inl ⟨rfl, r.timing.start⟩⟩

namespace Live

lemma future (v : Live j t k s) : k+1 < j.date s.b := by
  rcases v.progress with ⟨_,g⟩|⟨_,_,_,_,g,_⟩ <;> omega

variable (r : j.Runs h t) (v : Live j t k s)
include r v

lemma quiet {s' : h.State} (b : s'.b = s.b) (f : s'.frame = s.hold.frame)
    (v' : Live j t (k+1) s') : Inv j t (k+1) s' := by
  have no a (e : a ≤ j.last) : k+1+1 ≠ j.date a := by
    rcases lt_or_ge a s.b with l|l
    · have := v.past a l
      omega
    · exact (v'.future.trans_le (r.timing.mono_date (by rwa [b]) e)).ne
  refine ⟨⟨iff_of_false (by simp [v'.halt]) (no _ le_rfl),
    fun a e bad => (no a e bad).elim, ?_⟩, fun _ => v'⟩
  rw [f]
  exact fun _ _ _ => rfl

omit r in
lemma past' : ∀ b < s.b, j.date b ≤ k+1+1 :=
  fun b e => Nat.le_succ_of_le (v.past b e)

lemma work (i : s.site < h.n) : Inv j t (k+1) s.work := by
  unfold State.work
  rcases v.progress with ⟨idle, g⟩|⟨busy, _, m, u, g, run, pc, out⟩
  · rw [idle, ite_eq_right Bool.false_ne_true]
    obtain ⟨u,run,pc,out⟩ := r.run _ _ v.active i
    refine quiet r v rfl rfl ⟨v.halt, v.active, v.past', v.buf,
      .inr ⟨rfl, i, t, u, ?_, run, pc, out⟩⟩
    rw [show h.n-s.site = h.n-(s.site+1)+1 by omega, Nat.succ_mul] at g
    dsimp only [State.loading, State.hold]
    omega
  · rw [ite_eq_left busy]
    rcases run.cases_first with ⟨rfl,rfl⟩|⟨o,m',rfl,fetch,run'⟩
    · rw [pc, List.getElem?_eq_none le_rfl, State.process]
      refine quiet r v rfl rfl ⟨v.halt, v.active, v.past', ?_, .inl ⟨rfl, g⟩⟩
      dsimp only [State.deposit, State.hold]
      intro i l
      split
      · subst i; exact out
      · exact v.buf _ (by omega)
    · rw [fetch, State.process]
      refine quiet r v rfl rfl ⟨v.halt, v.active, v.past', v.buf,
        .inr ⟨busy, i, m', u, ?_, run', pc, out⟩⟩
      dsimp only [State.executing, State.hold]
      omega

variable (done : h.n ≤ s.site)
include done

omit r in
lemma idle : s.busy = false := by
  rcases v.progress with ⟨e,_⟩|⟨_,e,_⟩
  · exact e
  · omega

lemma due : s.Due k ↔ k+2 = j.date s.b := by
  constructor
  · intro p
    apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_or_ge i h.n with l|l
    · rw [p i l, v.buf _ (l.trans_le done)]
      rfl
    · have hi := lt_of_lt_of_le r.timing.fit (Nat.pow_le_pow_right (by decide) l)
      have g := (r.timing.mono_date v.active le_rfl).trans_lt hi
      rw [Nat.testBit_lt_two_pow g,
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (show k+2 ≤ _ from v.future) g)]
  · intro e i l
    rw [e, v.buf _ (l.trans_le done)]
    rfl

lemma wait (d : ¬ s.Due k) : Inv j t (k+1) s.hold := by
  refine quiet r v rfl rfl ⟨v.halt, v.active, v.past', v.buf,
    .inl ⟨v.idle done, ?_⟩⟩
  dsimp only [State.hold]
  rw [Nat.sub_eq_zero_of_le done, Nat.zero_mul, Nat.add_zero]
  exact lt_of_le_of_ne v.future (mt (due r v done).mpr d)

lemma fire (d : s.Due k) : Inv j t (k+1) s.fire := by
  have e := (due r v done).mp d
  have finish : s.fire.halt = decide (s.b = j.last) := by
    dsimp only [State.fire]
    have pos := (Nat.mul_pos r.hw.pos r.hw.pos).trans_le r.hw.fit
    rw [v.buf 0 (pos.trans_le done)]
    rfl
  have iff_event b (l : b ≤ j.last) : k+1+1 = j.date b ↔ s.b = b := by
    change k+2 = _ ↔ _
    rw [e]
    refine ⟨fun h => ?_, congrArg _⟩
    rcases lt_trichotomy s.b b with a|a|a
    · exact ((r.timing.strict a l).ne h).elim
    · exact a
    · exact ((r.timing.strict a v.active).ne h.symm).elim
  constructor
  · refine ⟨?_, ?_, fun no => (no ⟨s.b, v.active, e⟩).elim⟩
    · rw [finish, decide_eq_true_eq, iff_event _ le_rfl]
    intro b l now i hi
    dsimp only [State.fire]
    rw [← (iff_event _ l).mp now, v.buf _ (hi.trans_le done)]
    rfl
  · intro more
    have next := lt_of_le_of_ne v.active (mt (iff_event _ le_rfl).mpr more.ne)
    refine ⟨finish.trans (decide_eq_false next.ne), next, ?_,
      fun _ l => (Nat.not_lt_zero _ l).elim, .inl ⟨v.idle done, ?_⟩⟩
    · exact fun _ l => (r.timing.mono_date (Nat.le_of_lt_succ l) v.active).trans e.ge
    · change k+2 + h.n*(t+2) < j.date (s.b+1)
      rw [e]
      exact r.timing.gap _ next

omit done in
lemma step : Inv j t (k+1) (s.step k) := by
  unfold State.step
  split
  · exact work r v (by assumption)
  split
  · exact fire r v (by omega) (by assumption)
  · exact wait r v (by omega) (by assumption)

end Live

lemma Runs.inv (r : j.Runs h t) (l : k+1 ≤ j.date j.last) : Inv j t k (h.sched k) := by
  induction k with
  | zero => exact Inv.init r
  | succ k ih => exact Live.step r ((ih (Nat.le_of_lt l)).2 l)

public lemma Runs.emits (r : j.Runs h t) (l : k+1 ≤ j.date j.last) :
    j.Emits k (h.sched k) :=
  (r.inv l).1

end Job

public lemma HW.State.base {h : HW} (s : h.State) (k i) :
    ((s.step k).frame i).base = (s.frame i).slot 3 := by
  unfold step
  split
  · unfold work
    split
    · cases h.prog[s.cpu.pc]? <;> rfl
    · rfl
  · split <;> rfl

end

/-! ## Timing within epochs

A slot at the event date K takes effect at tick Kn-3 through Kn,
then held until next event. `Plan`: intended complete output sequence
compatible with this rule.

For CA implementation, positive-numbered epoch K has n ticks, with
offset u in [0,n); tick + d - 2 = Kn + u. This also describes an
initial truncated epoch zero. Epoch (k+1) thus uses `sched k`.
-/

@[expose] public section
noncomputable section

namespace Frame

def slotIndex (d u : ℕ) : Fin 4 :=
  ⟨min 3 (u+5-d), lt_of_le_of_lt (min_le_left ..) (by decide)⟩

/-- Output at offset u in an epoch. -/
def out (f : Frame) (d u : ℕ) := if u+5 < d then f.base else f.slot (slotIndex d u)

variable (f : Frame) {d u : ℕ}

lemma early (l : u+5 < d) : f.out d u = f.base := ite_eq_left l

lemma late (l : d ≤ u+2) : f.out d u = f.slot 3 := by
  rw [out, ite_eq_right (by omega)]
  congr 1
  exact Fin.ext (min_eq_left (by omega))

lemma out_min (d u) : f.out d (min d u) = f.out d u := by
  rcases le_total u d with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, late _ (by omega), late _ (by omega)]

lemma change (ne : f.out d (u+1) ≠ f.out d u) :
    d ≤ u+6 ∧ u+3 ≤ d := by
  constructor
  · by_contra e
    rw [early _ (by omega), early _ (by omega)] at ne
    contradiction
  · by_contra e
    rw [late _ (by omega), late _ (by omega)] at ne
    contradiction

lemma constant (h : ∀ a, f.slot a = f.base) (d u) : f.out d u = f.base := by
  simp [out, h]

end Frame

def HW.frame (h : HW) : ℕ → ℕ → Frame
| 0 => fun _ => 0
| k+1 => (h.sched k).frame

lemma HW.frame_base (h : HW) (k i) : (h.frame (k+1) i).base = (h.frame k i).slot 3 := by
  cases k with
  | zero => rfl
  | succ k => exact (h.sched k).base k i

namespace Job

/-- Intended output sequence. -/
structure Plan (j : Job) (n : ℕ) (goal : ℕ → ℕ → Out) : Prop where
  init (i) : i < n → goal 0 i = 0
  slot (i) : i < n → ∀ b, b ≤ j.last → ∀ a : Fin 4,
    goal (j.date b * n - 3 + a.val) i = j.slot b i a
  change (t i) : i < n → goal (t+1) i ≠ goal t i →
    ∃ b ≤ j.last, j.date b * n ≤ t+4 ∧ t+1 ≤ j.date b * n
  off (t i) : i < n → j.date j.last * n ≤ t → goal t i = 0

namespace Plan

variable {h : HW} {j : Job} {d time t k u i : ℕ} {goal : ℕ → ℕ → Out}
variable (p : Plan j h.n goal) (r : j.Runs h time)
variable (lo : 6 ≤ d) (hi : d ≤ h.n)
variable (eqn : t+d = k*h.n + u+2) (hu : u < h.n)
variable (site : i < h.n) (live : k ≤ j.date j.last)

include p lo hi site in
private lemma unchanged (e : t+1+d = k*h.n + u+2) (ul : u < h.n)
    (no : ¬(d ≤ u+5 ∧ u+2 ≤ d ∧ ∃ b ≤ j.last, k = j.date b)) :
    goal (t+1) i = goal t i := by
  by_contra bad
  obtain ⟨b,l,l₁,l₂⟩ := p.change _ _ site bad
  rcases lt_trichotomy k (j.date b) with lt|rfl|gt
  · have f := Nat.mul_le_mul_right h.n lt
    change (k+1)*_ ≤ _ at f
    rw [Nat.succ_mul] at f
    omega
  · exact no ⟨by omega, by omega, b,l,rfl⟩
  · have f := Nat.mul_le_mul_right h.n gt
    change (_+1)*_ ≤ _ at f
    rw [Nat.succ_mul] at f
    omega

include r lo hi p eqn site live in
private lemma effect (yes : d ≤ u+5 ∧ u+2 ≤ d ∧ ∃ b ≤ j.last, k = j.date b) :
    (h.frame k i).out d u = goal t i := by
  obtain ⟨l₁,l₂,b,l,eq⟩ := yes
  have big := r.timing.one_lt l
  cases k with
  | zero => omega
  | succ k =>
    rw [HW.frame, Frame.out, ite_eq_right l₁.not_gt, (r.emits live).event b l eq i site,
      ← p.slot i site b l, ← eq]
    have large := Nat.mul_le_mul_right h.n (show 1 ≤ k+1 by omega)
    congr 1
    dsimp only [Frame.slotIndex]
    omega

include p r lo hi eqn hu site live in
/-- Frame timing gives exactly the intended outputs. -/
lemma output : (h.frame k i).out d u = goal t i := by
  induction t generalizing k u with
  | zero =>
    cases k with
    | zero =>
      rw [p.init i site, Frame.constant _ (fun _ => rfl)]
      rfl
    | succ =>
      rw [Nat.succ_mul] at eqn
      omega
  | succ t ih =>
    by_cases yes : d ≤ u+5 ∧ u+2 ≤ d ∧ ∃ b ≤ j.last, k = j.date b
    · exact p.effect r lo hi eqn site live yes
    rw [p.unchanged lo hi site eqn hu yes]
    cases u with
    | zero =>
      cases k with
      | zero => simp at eqn; omega
      | succ k =>
        rw [Frame.early _ (by omega), HW.frame_base,
          ← Frame.late (u := h.n-1) (d := d) _ (by omega)]
        rw [Nat.succ_mul] at eqn
        exact ih (by omega) (by omega) (by omega)
    | succ u =>
      rw [← ih (k := k) (u := u) (by omega) (by omega) live]
      by_contra ne
      obtain ⟨a,b⟩ := Frame.change _ ne
      have c : ∀ x, (h.frame k i).slot x = (h.frame k i).base := by
        cases k with
        | zero => exact fun _ => rfl
        | succ k => exact (r.emits live).hold (fun e => yes ⟨a,b,e⟩) _
      exact ne (by rw [Frame.constant _ c, Frame.constant _ c])

end Plan
end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA
