module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Wall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Execute

/-!
# Realizing one rule

Given a Wall and a prepared rewrite rule, at an admissible step
the stack transition trimming-then-rewriting can be performed.
The result meets the new energy target, has the required precision,
and carries a trace/log with structural bounds
to feed into the next step.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

open Clock
variable {p : Params} {b : Board} {τ K R M i X : ℕ} {P : Type} {s : Stack p P}
variable {u v : Checkpoint} {r : Rule u v} {k : Book r.m}

structure Today (b : Board) (τ K R M i X : ℕ) (s : Stack p P) (r : Rule u v)
    (k : Book r.m) : Prop extends Day p b τ K R M (i+1) where
  lo : base p ≤ X
  hi : X ≤ Clock.radius p (rounds p)
  bound : r.Bounds τ
  ok : k.Ok r.D R M
  safe : Safe b τ i s
  energy : s.Met u X

abbrev cut (s : Stack p P) (τ X) := s.trim (trim p τ X)

structure Launch (b : Board) (τ K R M i X : ℕ) (s : Stack p P) (r : Rule u v)
    (k : Book r.m) extends Today b τ K R M i X s r k where
  f : Frame r.m s.shape
  probe : Probe s.shape
  layout (ω : (cut s τ X).Ω) : Layout f ((cut s τ X).n ω).g
  frame : FitsFrame r.C v.d f
  probeFits : FitsProbe r.C probe
  possible : ∃ g, Nonempty (Layout f g)
  read : Reads (b.tier r.C) (fun ω => request probe ((cut s τ X).n ω)) (fun ω => layoutCode (layout ω))
  holds (ω : (cut s τ X).Ω) :
    let j : Job f P s.code := ⟨(cut s τ X).n ω,layout ω⟩
    ∀ t : j.Answers k, (j.bid t).Kept r.B X → v.Holds X f.dst (j.bid t).outWidth

namespace Today
variable (d : Today b τ K R M i X s r k)
include d

lemma trim_board : trim p τ X < 2^b.H :=
  lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left τ d.hi) _) d.board_trim

lemma price_board : X < 2^b.H := by
  have := d.trim_board
  unfold trim at this
  exact lt_of_le_of_lt (by trop [d.big]) this

lemma cap : r.C ≤ b.H := d.bound.cap.trans d.board_τ
lemma small : Small b s.shape := d.prev.small d.safe

lemma size : M * s.shape.a * τ ≤ X := (d.prev.mass_cost d.safe).trans d.lo

lemma launch : Nonempty (Launch b τ K R M i X s r k) := by
  obtain ⟨f,y,hf,hy,pos,L,read,h⟩ := r.apply (S:=s.shape) (a:=s.code) b ((cut s τ X).n) k d.cap d.energy.degree
    (d.bound.cap.trans (d.enough_high d.safe)) d.small d.safe.possible
    (d.base_pos.trans d.lo) d.price_board
    ((Nat.mul_le_mul_left _ d.bound.charge).trans d.size)
    d.ok d.energy.trim.holds
    (fun ω e => (d.prev.width d.safe ω.val e).trans (d.word.trans d.board_word))
  exact ⟨⟨d,f,y,L,hf,hy,pos,read,h⟩⟩

lemma volume (ω) : (s.n ω).volume ≤ τ * X :=
  (s.n ω).volume_le (d.energy.holds ω) (by trop [d.big]) d.bound.energy

lemma near_cut : s.Near (7 * tick p) (cut s τ X) :=
  (d.prev.few_stack d.safe).near_trim fun _ => Nat.add_le_add_right (d.volume _) _

lemma seats : τ^3 ≤ b.H := by trop [d.big,d.seedBig,d.seedPeak,d.board_peak]
lemma ports : τ^3 + 1 ≤ p.portCount := by trop [d.big,d.seedBig,d.seedPeak,d.slots]
lemma ports' : τ + 1 ≤ p.portCount := (Nat.add_le_add_right (by trop [d.big]) _).trans d.ports

end Today

namespace Launch
variable (l : Launch b τ K R M i X s r k)

def plan : Plan (cut s τ X).Ω l.f P s.code k where
  job ω := ⟨(cut s τ X).n ω, l.layout ω⟩
  e := (cut s τ X).e
  probe := l.probe
  B := r.B
  X := X
  h := p.h

lemma constants : Constants τ l.f where
  big := l.big
  src := l.safe.degree
  dst := le_trans l.frame.degree.le l.bound.nd
  points := l.bound.points
  demands := l.bound.demands
  supplies := l.bound.supplies
  crowd := l.frame.crowd.trans l.bound.cap

lemma tables : Tables τ (growth p τ i) l.f k r.D R M :=
  ⟨l.constants,l.bound.cost,l.ok,l.prev.headroom⟩

lemma count : l.plan.probe.count ≤ τ := l.probeFits.count.trans l.bound.cap

lemma occ : Nat.card l.f.O ≤ 2 * rowCount s.shape := by
  obtain ⟨_,⟨g⟩⟩ := l.possible
  exact g.card_rows

lemma desk : Desk b l.f where
  src := l.small.manageable
  dst := l.frame.manageable l.small l.cap (l.bound.nd.trans l.board_τ)
  points := l.bound.points.trans l.board_τ
  demands := l.bound.demands.trans l.board_τ
  supplies := l.bound.supplies.trans l.board_τ
  ports := l.constants.ports.trans l.seats
  seats := l.constants.seats.trans l.seats
  panel := l.constants.panel.trans (l.prev.headroom.panel.trans l.prev.growth_board)
  mask := l.constants.mask.trans (l.prev.headroom.mask.trans l.prev.growth_board)
  badge := l.constants.badge.trans (l.prev.headroom.small.trans l.prev.growth_board)
  rows := l.occ.trans (by have := l.small.row_arc; board_size)

lemma permit : Permit b l.f P s.Z where
  desk := l.desk
  pins := (l.safe.pins.trans l.length_board).trans (by board_size)
  slots := l.safe.slots.trans l.prev.growth_board
  port := l.room.port
  stat := l.board_stat
  offer := (Nat.add_le_add_right l.bound.demands _).trans l.ports'
  merge := (Nat.add_le_add_right l.constants.seats _).trans l.ports
  six := by trop [l.big,l.ports']

lemma width (ω e) : (l.plan.n ω).w e ≤ growth p τ i * p.w :=
  l.safe.widths ω.val e

lemma demand {x} (hx : x ∈ l.plan.offer.range) (j) :
    x.dem j ≤ growth p τ i * p.w := by
  rcases hx with ⟨ω,o,c,rfl⟩
  exact l.width ω _

lemma ready : l.plan.Ready b r.C (2 ^ growth p τ i) (2 ^ growth p τ (i+1)) where
  permit := l.permit
  probe_tag := (l.constants.tag _ l.count).trans
    (l.prev.headroom.small.trans l.prev.growth_board)
  probe_rows := (l.probeFits.light l.small l.cap).trans (by board_size)
  probe_arity := (Nat.add_le_add_right l.count _).trans l.ports'
  probe_value ω := l.prev.headroom.probe_value (l.width ω) l.count
  read := l.read
  keys := l.safe.keys.mono (s.trim_keys _)
  pieces := l.tables.pieces.mono (fun _ hx => l.demand hx)
  stats _ hx := l.tables.pieceStat (l.demand hx)
  merge_stat := Headroom.statCap p
  cost := by rw [growth_step]; exact l.prev.headroom.keyCost l.constants
  mem := Nat.pow_le_pow_right (by decide) l.prev.bits_ok
  newMem := Nat.pow_le_pow_right (by decide) l.bits_ok
  power ω := (s.trim_power _ ω).trans_lt l.trim_board
  rate := (l.bound.charge.trans l.board_τ).trans_lt Nat.lt_two_pow_self
  budget := l.price_board


/-! ## Precision and energy -/

def result (log : Log p l.plan.Next) : Stack p P :=
  l.plan.after (cut s τ X).j log

lemma met (log) : (l.result log).Met v X :=
  ⟨l.frame.degree, fun x => by
    change v.Holds X l.f.dst ((l.plan.bid x.1.1).next _ x.2).w
    rw [Bid.next_width]
    exact l.holds _ x.1.1.2 x.1.prop⟩

lemma budget (ω) :
    8 * tick p + 3 * (l.plan.n ω).volume + (l.plan.e ω).natAbs ≤ rate τ K * X := by
  have h : (l.plan.n ω).volume ≤ τ * X := l.volume ω.val
  have g : (l.plan.e ω).natAbs ≤ τ * X + 8 * tick p := s.trim_power _ ω
  have := l.tick_hi.trans (Nat.mul_le_mul_left K l.lo)
  rw [rate,add_mul,mul_assoc,mul_assoc]
  omega

lemma near (log) : s.Near (6 * tick p) (l.result log) := by
  have rle : Expansion.rate (τ^4) (rate τ K) l.plan.B ≤ R :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ l.bound.charge) _) l.rate_ok
  have step : (cut s τ X).Near (7 * tick p) (l.result log) :=
    l.plan.near (cut s τ X).j _ _
      (l.prev.few_stack l.safe).trim
      rle l.ok.valid
      (fun ω => (l.plan.job ω).mass_le l.big l.bound.cost l.ok
        (by change M * s.shape.a ≤ X; trop [l.size,l.big]) (l.volume ω.val))
      (fun t => l.tables.canMerge (l.width t.1))
      l.budget
  have := l.time
  exact (l.near_cut.trans step).mono (by omega)

lemma newWidth (x e) :
    (l.plan.out x).w e ≤ growth p τ (i+1) * p.w := by
  rw [growth_step]
  exact l.tables.volume (v:=l.plan.bid x.1.1) (l.width x.1.1.1) _


/-! ## Propagation of structural invariant -/

lemma newHigh : p.rHi ≤ l.f.dst.h + τ * (i+1) := by
  have := l.safe.remaining
  have := l.frame.high_ge
  have := l.bound.cap
  rw [Nat.mul_succ]
  omega

lemma newSlots : Nat.card (l.f.Seat × s.Z) ≤ growth p τ (i+1) := by
  rw [Nat.card_prod,growth_step,boost]
  trop [l.big,l.constants.seats,l.safe.slots]

lemma dstRows : rowCount l.f.dst ≤ τ * growth p τ i * length p := by
  trop [l.bound.cap,l.frame.rows,l.safe.rows]

lemma newRows : rowCount l.f.dst ≤ growth p τ (i+1) * length p := by
  rw [growth_step,boost]
  trop [l.dstRows,l.big]

lemma probeRows : Nat.card l.plan.probe.I ≤ τ * growth p τ i ^ 2 * length p := by
  have bits : p.rLo + s.shape.h + 1 ≤ growth p τ i := by
    have := l.safe.high
    have := l.bits.trans (l.seed_le i)
    omega
  refine l.probeFits.size.trans ?_
  rw [pow_two,←mul_assoc,mul_assoc (τ*_)]
  exact Nat.mul_le_mul (Nat.mul_le_mul l.bound.cap bits) l.safe.rows

abbrev fee (p : Params) (b : Board) (τ i : ℕ) := growth p τ i * toll b τ + b.tier 4

abbrev Runs (log) :=
  l.plan.Execution b (cut s τ X).log log (cut s τ X).j (fee p b τ i)
    r.C (2^growth p τ (i+1))

lemma runs [Finite P] : ∃ log, l.Runs log :=
  l.ready.execute (le_trans (l.prev.logSmall (s:=s) l.safe) (by board_size))
    (l.safe.plays.trim l.safe.power l.trim_board)

include l in
lemma fee_le : fee p b τ i + b.tier (r.C+500) ≤ growth p τ (i+1) * toll b τ := by
  have := l.bound.cap
  have a : b.tier (r.C+500) ≤ toll b τ := b.tier_mono (by omega)
  have c : b.tier 4 ≤ toll b τ := b.tier_mono (by omega)
  rw [growth_step,boost,fee]
  trop [l.big,l.prev.headroom.growth]

lemma newTags {log} (run : l.Runs log) :
    Nat.card log.H ≤ growth p τ (i+1) * vault p := by
  refine run.tags.trans ?_
  change Nat.card s.log.H + _ ≤ _
  rw [growth_step,boost]
  trop [l.safe.tags,l.texts,l.big,l.prev.headroom.growth]

lemma newStorage {log} (run : l.Runs log) :
    Nat.card log.V ≤ growth p τ (i+1)^3 * length p := by
  rw [run.rows]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l.safe.storage l.probeRows)
    (l.occ.trans (Nat.mul_le_mul_left _ l.safe.rows)))
      ((cell_rows_le _).trans l.dstRows)).trans ?_
  rw [growth_step,boost]
  trop [l.big,l.prev.headroom.growth]

lemma safe' {log} (run : l.Runs log) : Safe b τ (i+1) (l.result log) where
  degree := l.constants.dst
  possible := by obtain ⟨_,⟨L⟩⟩ := l.possible; exact ⟨(L.rt false).grid⟩
  high := l.frame.high_le.trans l.safe.high
  remaining := l.newHigh
  pins := l.safe.pins
  slots := l.newSlots
  rows := l.newRows
  storage := l.newStorage run
  tags := l.newTags run
  plays := run.plays.mono l.fee_le
  widths := l.newWidth
  keys := run.keys
  power := run.power
end Launch

theorem Today.step [Finite P] (d : Today b τ K R M i X s r k) :
    ∃ s', Safe b τ (i+1) s' ∧ s'.Met v X ∧ s.Near (6 * tick p) s' := by
  obtain ⟨l⟩ := d.launch
  obtain ⟨log,run⟩ := l.runs
  exact ⟨l.result log,l.safe' run,l.met log,l.near log⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
