module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.EngineStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Defs

/-!
# Realizing one script rule: interface

A family of devices with powers, indexed by histories, has public data
`brief`: power, grid, docking. We ask for a certified log also caching
the local keys.

A plan describes one step on this family: jobs with layouts; in the sum
we keep answers meeting the budgets, then the local digit choices.
We specify what suffices to transport the log. Key bounds (support size)
and exponent bounds are included in this interface.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

/-! ## Public data -/

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}

def Device.brief (n : Device S P a) (e : ℤ) :=
  (e, gridCode n.g, rows p.Low n.dock)

def Device.keys (n : Ω → Device S P a) : Set a.Key :=
  {v | ∃ ω x, (n ω).key x = v}

namespace Log

structure Plays (l : Log p Ω) (b : Board) (c : ℕ) (j : Ω → p.InExp)
    (n : Ω → Device S P a) (e : Ω → ℤ) : Prop where
  cert : l.Cert b c j (fun ω => (n ω).brief (e ω))
  cache : l.Cached (fun ω => (n ω).key)

variable {c : ℕ} {l : Log p Ω} {j : Ω → p.InExp} {n : Ω → Device S P a} {e : Ω → ℤ}

lemma Plays.mono {d : ℕ} (h : l.Plays b c j n e) (le : c ≤ d) :
    l.Plays b d j n e :=
  ⟨h.cert.mono le,h.cache⟩

end Log

lemma Source.Pay.bound {s : Source b Ω} {t d : ℕ} {x : Ω → ℤ} (hx : s.Pay t d x) (ω) :
    (x ω).natAbs < b.cap d := by
  have hp : (x ω).toNat < _ := hx.pos.bound ω ()
  have hm : (-x ω).toNat < _ := hx.neg.bound ω ()
  omega

lemma Source.Got.pay_cap {s : Source b Ω} {t d : ℕ} {x : Ω → ℤ}
    (hx : s.Got t x) (bound : ∀ ω, (x ω).natAbs < b.cap d) :
    s.Pay t d x := by
  have h : s.Got t (fun ω => ((x ω).toNat, (-x ω).toNat)) :=
    hx.map (f:=fun z => (z.toNat, (-z).toNat)) fun q h => .inl ⟨q,h,rfl⟩
  refine ⟨(h.fst.repeatOn Unit).amt fun ω _ => ?_,
    (h.snd.repeatOn Unit).amt fun ω _ => ?_⟩ <;> (specialize bound ω; omega)

/-- Cut histories to powers in given range, updating the tests only. -/
lemma Log.Plays.clip {c r : ℕ} {l : Log p Ω} {j : Ω → p.InExp}
    {n : Ω → Device S P a} {e : Ω → ℤ}
    (h : l.Plays b c j n e) (bound : ∀ ω, (e ω).natAbs < b.cap 10) (hr : r < 2 ^ b.H) :
    let f := Subtype.val (p := fun ω => (e ω).natAbs ≤ r)
    (l.pull f).Plays b (c+b.tier 4) (j ∘ f) (n ∘ f) (e ∘ f) :=
  let s := Source.of b (fun ω => (n ω).brief (e ω))
  ⟨h.cert.cut _ ((s.input.fst.pay_cap bound).test hr), l.keeps_pull _ h.cache⟩


/-! ## Tags and board capacity -/

abbrev Probe.Tag (y : Probe S) := Fin y.count → Fin S.d

abbrev Motif.Badge (m : Motif) (S : Shape p.rLo) := m.D → S.Slot

namespace Frame
variable (f)

abbrev Label := Workshop.Label f.dst f.Seat (m.Port S)
abbrev Panel := m.Port S → Option f.Label

/-- Per merge-slot tag: present?, old or occurrence-point, and panel. -/
abbrev SlotTag := Bool × Option m.P × f.Panel

abbrev Mask := f.Seat → f.SlotTag
end Frame

/-- Board capacity for this rewrite's geometry. -/
structure Desk (b : Board) (f : Frame m S) : Prop where
  src : Manageable b S
  dst : Manageable b f.dst
  points : Nat.card m.P ≤ b.H
  demands : Nat.card m.D ≤ b.H
  supplies : Nat.card m.E ≤ b.H
  ports : Nat.card (m.Port S) ≤ b.H
  seats : Nat.card f.Seat ≤ b.H
  panel : Nat.card f.Panel ≤ b.H
  mask : Nat.card f.Mask ≤ b.H
  badge : Nat.card (m.Badge S) ≤ b.H
  rows : Nat.card f.O ≤ b.W 16400


/-- Board and plate capacity for this rewrite (except starting log size). -/
structure Permit (b : Board) (f : Frame m S) (P Z : Type) : Prop where
  desk : Desk b f
  pins : Nat.card P ≤ b.W 16450
  slots : Nat.card Z ≤ b.H
  port : Nat.card p.Port ≤ b.H
  stat : p.statMax < 2^b.H
  offer : Nat.card m.D + 1 ≤ p.portCount
  merge : Nat.card f.Seat + 1 ≤ p.portCount
  six : 6 ≤ p.portCount


/-- Merge key count bound (given ≤ K distinct old keys and
≤ K distinct pieces). -/
def Frame.keyCost (f : Frame m S) (h K : ℕ) :=
  ((K + Nat.card m.P * K) * Nat.card f.Panel + 1) ^ Nat.card f.Seat * (h+1)

abbrev Book.Counters := Bool ⊕ Bool ⊕ Bool

def Book.Piece.stats (u : k.Piece) (f : Frame m S) : Book.Counters → ℕ
  | .inl t => u.charge t
  | .inr (.inl t) => ∑ e, if f.keep t e then u.width e ^ 2 else 0
  | .inr (.inr false) => u.power.toNat
  | .inr (.inr true) => (-u.power).toNat


/-! ## Plan -/

structure Plan (Ω : Type) (f : Frame m S) (P : Type) (a : ISA S.Slot Z) (_k : Book m)
    where
  job : Ω → Job f P a
  e : Ω → ℤ
  probe : Probe S
  B : ℕ
  X : ℕ
  h : ℕ

namespace Plan
variable (r : Plan Ω f P a k)

def n (ω) := (r.job ω).n

def offer : Trial Ω f.Occ k.Piece Book.Counters where
  Choice ω o := (k.page ((r.job ω).dem o)).Choice
  val ω o x := ⟨(r.job ω).dem o, x⟩
  stat ω o x := (⟨(r.job ω).dem o, x⟩ : k.Piece).stats f

abbrev Offer := (ω : Ω) × (r.job ω).Answers k

def bid (t : r.Offer) := (r.job t.1).bid t.2
def subtotal (t : r.Offer) := r.e t.1 + (r.bid t).power

abbrev OK (t : r.Offer) := (r.bid t).Kept r.B r.X

abbrev Chosen := {t // r.OK t}

abbrev Next := (_v : r.Chosen) × (f.dst.Cell → Fin (r.h+1))

def out (v : r.Next) := (r.bid v.1.1).next r.h v.2
def total (v : r.Next) := r.e v.1.1.1 + (r.bid v.1.1).raise v.2


/-- Hypotheses for execution at board level, with layout-readable
tier C and support bounds K,K'. -/
structure Ready (b : Board) (C K K' : ℕ) : Prop where
  permit : Permit b f P Z
  probe_tag : Nat.card r.probe.Tag ≤ b.H
  probe_rows : Nat.card r.probe.I ≤ b.W 16400
  probe_arity : r.probe.count + 1 ≤ p.portCount
  probe_value (ω i l) : r.probe.laneTotal (r.n ω).w i l ^ 2 ≤ p.statMax
  read : Reads (b.tier C) (fun ω => request r.probe (r.n ω))
    (fun ω => layoutCode (r.job ω).l)
  keys : Support (Device.keys r.n) K
  pieces : Support r.offer.range K
  stats (x : k.Piece) : x ∈ r.offer.range → ∀ c, x.stats f c ≤ p.statMax
  merge_stat : r.h ≤ p.statMax
  cost : f.keyCost r.h K ≤ K'
  mem : K ≤ 2 ^ memBits p
  newMem : K' ≤ 2 ^ memBits p
  power (ω) : (r.e ω).natAbs < 2^b.H
  rate : r.B < 2^b.H
  budget : r.X < 2^b.H


/-- Conditions transported through a step. -/
structure Execution (b : Board) (l : Log p Ω) (l' : Log p r.Next) (j : Ω → p.InExp)
    (c C K' : ℕ) : Prop where
  plays : l'.Plays b (c + b.tier (C+500)) (fun v => j v.1.1.1) r.out r.total
  tags : Nat.card l'.H ≤ Nat.card l.H + 3*b.H
  rows : Nat.card l'.V = Nat.card l.V + Nat.card r.probe.I + Nat.card f.O +
    Nat.card (Row p.Low f.dst.Cell)
  keys : Support (Device.keys r.out) K'
  power (v) : (r.total v).natAbs < b.cap 10
end Plan


/-! ## Starting the execution: probes and layout recovery -/

namespace Probe
variable (y : Probe S)

def tag (i : y.I) : y.Tag := fun j => (y.arcs i j).1

def scan {l : Log p Ω} (ptr : S.Cell → l.V × p.Low) (sh : ShiftEq p.Low ptr) :
    l.Scan (y.I × p.Low) y.Tag (Fin y.count) where
  tag _ x := y.tag x.1
  addr _ j x := ptr (shift (y.arcs x.1 j).2 x.2)
  tag_shift _ _ _ := rfl
  addr_shift _ _ _ _ := (congrArg ptr (shift_add _ _ _)).trans (sh _ _)

def stat (n : Device S P a) (x : y.I × p.Low) : Bool → ℕ
  | false => y.laneTotal n.w x.1 x.2
  | true => y.laneTotal n.w x.1 x.2 ^ 2

lemma stat_local (n n' : Device S P a) (x x' : y.I × p.Low)
    (tag : y.tag x.1 = y.tag x'.1)
    (mem : ∀ j, n.key (shift (y.arcs x.1 j).2 x.2) = n'.key (shift (y.arcs x'.1 j).2 x'.2)) :
    y.stat n x = y.stat n' x' := by
  have h : y.laneTotal n.w x.1 x.2 = y.laneTotal n'.w x'.1 x'.2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact (n.width _ (false,y.tag x.1 j)).symm.trans
      ((congrArg₂ a.width (mem j) (congrArg _ (congrFun tag j))).trans (n'.width ..))
  funext j; cases j <;> simp [stat,h]
end Probe


namespace Plan
variable {c C K K' : ℕ} {r : Plan Ω f P a k} (q : r.Ready b C K K')

def startInfo (r : Plan Ω f P a k) (ω : Ω) :=
  ((r.n ω).brief (r.e ω), layoutCode (r.job ω).l)

include q

lemma Ready.start {l : Log p Ω} {j : Ω → p.InExp} (small : Nat.card l.V ≤ b.L)
    (h : l.Plays b c j r.n r.e) :
    ∃ l', l.Added id l' r.probe.Tag r.probe.I ∧
      l'.Cert b (c + b.tier (C+10)) j r.startInfo := by
  obtain ⟨ptr,sh,mem⟩ := h.cache
  let s := r.probe.scan ptr sh
  let z := Source.of b (fun ω => (r.n ω).brief (r.e ω))
  have tag := q.probe_tag
  have rows := q.probe_rows
  have low := q.permit.desk.src.low
  have port := q.permit.port
  have feas : Log.Feasible s z 0 :=
    ⟨⟨z.static r.probe.tag, fun j => z.address p.Low
      (fun i => ptr (shift (r.probe.arcs i j).2 (0:p.Low)))⟩,
     by board_size, by board_size, small, by board_size, by board_size,
     by rw [Nat.card_fin]; exact q.probe_arity⟩
  have output := h.cert.append_stats feas (fun ω => r.probe.stat (r.n ω)) (fun ω ω' _ _ _ t g =>
      r.probe.stat_local _ _ _ _ t fun j => mem ω ω' _ _ (g j))
    (by rintro _ _ (_|_)
        · exact le_trans (Nat.le_self_pow (by decide) _) (q.probe_value ..)
        exact q.probe_value ..)
    (le_trans (by simp) q.permit.six)
  obtain ⟨l',added,cert⟩ := output
  refine ⟨l',added,?_⟩
  let w := Source.of b (fun ω => (z.key ω, fun i : r.probe.I => fun j =>
    ∑ lane, r.probe.stat (r.n ω) (i,lane) j))
  have sums := w.input.snd
  have req : w.Got 2 (fun ω => request r.probe (r.n ω)) :=
    w.input.fst.snd.fst.pair ((sums.each (Wired.id.app false)).pair (sums.each (Wired.id.app true)))
  have info : w.Got (C+6) r.startInfo := (w.input.fst.pair (req.trans q.read)).up
  refine (cert.then_got info).mono ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((b.tier_add ..).trans (b.tier_mono (by tier_le))) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan
