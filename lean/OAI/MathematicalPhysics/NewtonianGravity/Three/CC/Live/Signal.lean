module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live.Packing

/-!
# Reading and writing the live packet

To simulate one digital step we need to extract a pointer and a handful
of bits; we do so by reversible scans. This file defines our register
states and proves, as NC statements, that the required transitions are
reversible on visible data. We also verify stability under erasures.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
open Filter NC Mask

abbrev wires (D : Dim) := arity (Cmd D.d)

abbrev Input (D : Dim) := Priv D × State

/-- Family to compile at a fixed knob choice. -/
structure Problem (D : Dim) (k : Knobs) where
  S : Setup D
  c : Priv D → Controller (Cmd D.d)
  out : Output (Priv.ctx S k) k Cmd.blank Cmd.hatch c
  many : wires D ≤ k.K
  small : slope k < k.ν / 1000

variable {D : Dim} {k : Knobs}

namespace Problem

variable (P : Problem D k)

def M (p : Priv D) := Packet.machine k p (P.c p)

abbrev base := Priv.ctx P.S k

theorem easy : Mealy.Easy P.base P.M := P.out.machine

structure Ready (p : Priv D) : Prop where
  ok : (P.c p).prog.OK (capacity k p.n)
  ptr : (P.M p).len.size ≤ span k p.n

theorem ready : ∀ᶠ p in P.base.l, P.Ready p :=
  (P.out.ok.and (P.easy.short.rate.eventually_lt_mul (Priv.tendsto ..)
    (slope_pos k))).mono fun p h =>
    ⟨h.1.prog, Nat.cast_le.mp (h.2.le.trans (span_lower k p.n))⟩

structure Valid (x : Input D) : Prop where
  ready : P.Ready x.1
  call : (P.M x.1).Valid x.2

def full : Ctx (Input D) where
  n x := x.1.n
  l := calls P.base.l P.M
  inp := code
  small := by
    have ht : Tendsto Prod.fst (calls P.base.l P.M) P.base.l := calls_fst
    apply (P.base.small.pull ht).weave
    apply ((P.easy.short.poly.pull ht).mono
      (calls_valid.mono fun _ h => Nat.size_le_size h.1.le)).weave
    exact (((NC.IsPoly.const k.segments).mul P.easy.small).pull ht).mono
      (calls_valid.mono fun _ h => h.2)

theorem self : Runs .nc P.full (fun i => i) := Runs.inp (C := P.full)

theorem valid : ∀ᶠ x in P.full.l, P.Valid x :=
  eventually_calls.mpr (P.ready.mono fun _ h _ hx => ⟨h, hx⟩)

/-- Sight sufficient to recover the controller. -/
structure Sight {α : Type} (C : Ctx α) (x : α → Input D) : Prop where
  ext : Ext P.base C (fun i => (x i).1)
  tendsto : Tendsto x C.l P.full.l

theorem sight : P.Sight P.full (fun i => i) :=
  ⟨⟨fun _ => rfl, calls_fst, P.self.fst⟩, tendsto_id⟩

def W : CD.World (Job D) (Input D) :=
  ⟨Job.ctx D, P.full, fun x => x.1.job,
    (Priv.ext_job ..).trans P.sight.ext, Job.tendsto D⟩

theorem ext {α : Type} {C : Ctx α} {p x}
    (e : Ext P.base C p) (hx : Runs .nc C x)
    (v : ∀ᶠ i in C.l, (P.M (p i)).Valid (x i)) :
    Ext P.full C (fun i => (p i, x i)) :=
  ⟨e.n, tendsto_calls.mpr ⟨e.tendsto, v⟩, e.inp.pair hx⟩

end Problem

/-! ## Phases and spine

In blocks for this pulse, the digital state is always either that
before or that after stepping. We need to be able to set hatch flags
for either, so we protect the segments read for both emissions. This
costs at most twice the arity, depending on pointer but independent
of the private memory.
-/

inductive Phase | old | new

def erase (s : Finset (Seg k)) (x : Input D) : Input D :=
  (x.1, deletion k x.1.n s x.2)

namespace Problem
variable (P : Problem D k)

def view (b : Phase) (x : Input D) : State :=
  match b with
  | .old => x.2
  | .new => (P.M x.1).step x.2

def pulse (a : Phase) (x : Input D) : Pulse (wires D) (Cmd D.d) :=
  (P.c x.1).prog.pulse Cmd.blank (P.view a x).1

def bits (b a : Phase) (x : Input D) : Bits (wires D) :=
  (P.pulse a x).read (P.view b x).2

def cmd (b : Phase) (x : Input D) : Cmd D.d :=
  (P.pulse b x).emit (P.bits b b x)

def spine (p : Priv D) (ptr : ℕ) : Finset (Seg k) :=
  if ptr < (P.M p).len then (P.M p).dep ptr ∪ (P.M p).dep ((P.M p).inc ptr) else ∅

structure Free (x : Input D) (s : Finset (Seg k)) : Prop extends Valid P x where
  disj : Disjoint (P.spine x.1 x.2.1) s

variable {P} {p : Priv D} {x : Input D} {s : Finset (Seg k)}

theorem Ready.machine (h : P.Ready p) : (P.M p).OK (wires D) :=
  h.ok.toMealy Cmd.blank

theorem Ready.card (h : P.Ready p) (ptr : ℕ) :
    (P.spine p ptr).card ≤ k.K + k.K := by
  unfold spine
  split
  · rename_i he
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      ((h.machine.card_dep he).trans P.many)
      ((h.machine.card_dep (Mealy.inc_lt he)).trans P.many))
  · exact Nat.zero_le _

theorem Valid.view (h : P.Valid x) (b : Phase) : (P.M x.1).Valid (P.view b x) := by
  cases b
  · exact h.call
  · exact h.ready.machine.step h.call

theorem Valid.ptr (h : P.Valid x) (b : Phase) :
    (P.view b x).1.size ≤ span k x.1.n :=
  (Nat.size_le_size (h.view b).1.le).trans h.ready.ptr

theorem Valid.pulse (h : P.Valid x) (a : Phase) :
    (P.pulse a x).OK (capacity k x.1.n) :=
  h.ready.ok.pulse _ (h.view a).1

theorem pulse_erase (P : Problem D k) (a : Phase) (x) (s : Finset (Seg k)) :
    P.pulse a (erase s x) = P.pulse a x := by cases a <;> rfl

private theorem step_eq {A : Type} {d : ℕ} (G : Program d A) (b : A) (K m : ℕ) (x : State) :
    (G.toMealy K m b).step x = ((G.toMealy K m b).inc x.1, (G.pulse b x.1).fwd x.2) := rfl

theorem view_new (P : Problem D k) (x : Input D) :
    P.view .new x = ((P.M x.1).inc x.2.1, (P.pulse .old x).fwd x.2.2) :=
  step_eq (P.c x.1).prog Cmd.blank _ _ x.2

namespace Free
variable (h : P.Free x s)
include h

theorem notMem (a : Phase) (i : Fin (wires D)) :
    seg ((h.toValid.pulse a).lt i) ∉ s := by
  apply Finset.disjoint_left.mp h.disj
  rewrite [spine, ite_eq_left h.call.1]
  have m := (P.pulse a x).mem_dep i ((h.toValid.pulse a).lt i)
  cases a
  · exact Finset.mem_union_left _ m
  · exact Finset.mem_union_right _ m

theorem read (a : Phase) (y : State) :
    (P.pulse a x).read (deletion k x.1.n s y).2 = (P.pulse a x).read y.2 := by
  funext i
  exact (testBit_deletion y s ((h.toValid.pulse a).lt i)).trans
    (ite_eq_right (h.notMem a i))

omit h in
private theorem fwd_delete {A : Type} {d n : ℕ} {g : Pulse d A}
    (hg : g.OK (capacity k n)) (hs : ∀ i, seg (hg.lt i) ∉ s)
    (y : State) (ptr : ℕ) (read : g.read (deletion k n s y).2 = g.read y.2) :
    (ptr, g.fwd (deletion k n s y).2) = deletion k n s (ptr, g.fwd y.2) := by
  refine Prod.ext rfl ?_
  dsimp only
  refine Agrees.eq ?_ (hg.size_fwd (size_retain ..)) (size_retain ..)
  intro j hj _
  rewrite [testBit_deletion _ _ hj]
  dsimp only
  unfold Pulse.fwd
  rewrite [read]
  by_cases touch : ∃ i, g.addr i = j
  · obtain ⟨i, rfl⟩ := touch
    rw [hg.write_addr, hg.write_addr, ite_eq_right (hs i)]
  have ht := not_exists.mp touch
  rw [g.write_other _ _ ht, g.write_other _ _ ht, testBit_deletion _ _ hj]

theorem view (b : Phase) :
    P.view b (erase s x) = deletion k x.1.n s (P.view b x) := by
  cases b
  · rfl
  rewrite [view_new, view_new, pulse_erase]
  unfold erase
  dsimp only
  have e : (deletion k x.1.n s x.2).1 = x.2.1 := rfl
  rewrite [e]
  exact fwd_delete (h.toValid.pulse .old) (h.notMem .old) x.2 ((P.M x.1).inc x.2.1) (h.read _ _)

theorem bits (b a : Phase) :
    P.bits b a (erase s x) = P.bits b a x := by
  unfold Problem.bits
  rw [pulse_erase, h.view, h.read]

theorem cmd (b : Phase) : P.cmd b (erase s x) = P.cmd b x := by
  unfold Problem.cmd
  rw [pulse_erase, h.bits]

end Free

variable (P)

theorem runs_view (b : Phase) : Runs .nc P.full (P.view b) := by
  cases b
  · exact P.self.snd
  · exact P.easy.step P.sight.ext P.self.snd

theorem runs_cmd (b : Phase) : Runs .nc P.full (P.cmd b) :=
  P.easy.emit P.sight.ext (P.runs_view b)

end Problem

/-! ## Register snapshots

We do not vary the register layout based on digital data.
A capture can store

* the pointer before stepping, and
* the bits at the addresses of one pulse, masked beyond a fixed
  prefix of chunks.

It can use the addresses from either phase and, independently,
the data from either phase at those addresses.
-/

inductive Flag
  | zero
  | hatch (b : Phase)

inductive Capture
  | off
  | scan (data addr : Phase) (prefixLen : ℕ)

def Capture.progress (b a : Phase) : ℕ → Capture
  | 0 => .off
  | j + 1 => .scan b a j

abbrev Capture.whole (k : Knobs) (b a : Phase) : Capture :=
  .scan b a k.K

structure Snap where
  flag : Flag
  capture : Capture

/-- The register contains the snapshot, and optionally one chunk. -/
structure Reg (k : Knobs) where
  snap : Snap
  stage : Option (Phase × Idx k)

def Reg.scope (r : Reg k) : Finset (Seg k) :=
  match r.stage with
  | none => ∅
  | some (_, i) => protects k i

theorem Reg.card (r : Reg k) : r.scope.card ≤ k.K := by
  unfold scope
  split
  · exact Nat.zero_le _
  · exact protects_card ..

namespace Problem
variable (P : Problem D k)

def flag : Flag → Input D → Bool
  | .zero => fun _ => false
  | .hatch b => fun x => (P.cmd b x).isHatch

/-- Bits so far. -/
def sample (b a : Phase) (j : ℕ) (x : Input D) : Bits (wires D) :=
  fun l => if (P.pulse a x).addr l < j * span k x.1.n then P.bits b a x l else false

def signal : Capture → Input D → ℕ
  | .off => fun _ => 0
  | .scan b a j => fun x => code (x.2.1, P.sample b a j x)

def piece (b : Phase) (i : Idx k) (x : Input D) : ℕ :=
  chunk k x.1.n (P.view b x) i

def cargo (r : Reg k) : Input D → ℕ :=
  match r.stage with
  | none => fun _ => 0
  | some (b, i) => P.piece b i

def reg (r : Reg k) (x : Input D) : ℕ :=
  code (P.flag r.snap.flag x, P.signal r.snap.capture x, P.cargo r x)

private theorem weave_flag (b : Bool) : weave b.toNat 0 = b.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rewrite [testBit_weave]
  cases b
  · simp
  · simp
    match i with
    | 0 | 1 => rfl
    | n + 2 => simp [Nat.add_div_right, Nat.testBit_succ]

theorem reg_flag (f : Flag) (x : Input D) :
    P.reg ⟨⟨f, .off⟩, none⟩ x = (P.flag f x).toNat := by
  change weave _ (weave false.toNat 0) = _
  rewrite [weave_flag]
  exact weave_flag _

variable {P} {x : Input D}

theorem Valid.whole (h : P.Valid x) (b a : Phase) :
    P.sample b a k.K x = P.bits b a x := by
  funext i
  exact ite_eq_left ((capacity_eq k x.1.n) ▸ (h.pulse a).lt i)

namespace Free
variable {s} (h : P.Free x s)
include h

theorem flag (f : Flag) : P.flag f (erase s x) = P.flag f x := by
  cases f
  · rfl
  · exact congrArg Cmd.isHatch (h.cmd _)

theorem signal (c : Capture) : P.signal c (erase s x) = P.signal c x := by
  cases c
  · rfl
  · simp only [Problem.signal]
    unfold sample
    rewrite [pulse_erase, h.bits]
    rfl

theorem cargo {r : Reg k} (hr : Disjoint r.scope s) :
    P.cargo r (erase s x) = P.cargo r x := by
  obtain ⟨_, _ | ⟨b, i⟩⟩ := r
  · rfl
  · simp only [Problem.cargo, piece, h.view]
    exact chunk_stable _ _ hr

theorem reg {r : Reg k} (hr : Disjoint r.scope s) :
    P.reg r (erase s x) = P.reg r x := by
  unfold Problem.reg
  rw [h.flag, h.signal, h.cargo hr]

end Free

private theorem size_reg (hx : P.Valid x)
    (hb : ∀ y : Bits (wires D), (code y).size ≤ span k x.1.n)
    (hf : ∀ f : Bool, (code f).size ≤ span k x.1.n)
    (r : Reg k) :
    (P.reg r x).size ≤ 8 * span k x.1.n := by
  have hs (c : Capture) : (P.signal c x).size ≤ 2 * span k x.1.n := by
    cases c
    · exact Nat.zero_le _
    · exact (size_weave ..).trans (Nat.mul_le_mul_left _ (max_le (hx.ptr .old) (hb _)))
  have hc : (P.cargo r x).size ≤ span k x.1.n := by
    obtain ⟨_, _ | ⟨b, i⟩⟩ := r
    · exact Nat.zero_le _
    · exact size_chunk ..
  rewrite [reg, code_pair, code_pair, code_nat, code_nat]
  specialize hs r.snap.capture
  specialize hf (P.flag r.snap.flag x)
  have h := size_weave (P.signal r.snap.capture x) (P.cargo r x)
  exact (size_weave ..).trans (by omega)

variable (P)

theorem size (r : Reg k) : ∀ᶠ x in P.full.l, (P.reg r x).size ≤ Static.spare k x.1.n := by
  have bits (α : Type) [Encode α] [Finite α] : ∀ᶠ n in atTop, ∀ y : α,
      (code y).size ≤ span k n :=
    eventually_all.mpr fun y =>
      ((RateBound.const _).eventually_lt_mul tendsto_id (slope_pos k)).mono fun n hn =>
        Nat.cast_le.mp (hn.le.trans (span_lower k n))
  have spare : ∀ᶠ n in atTop, 8 * span k n ≤ Static.spare k n := by
    have lt : (↑(32 : ℕ) : ℝ) * slope k < k.ν := by
      push_cast
      linarith [P.small, slope_pos k]
    refine (((rate_span k).nsmul 32).eventually_lt_mul tendsto_id lt).mono fun n hn => ?_
    have : 32 * span k n ≤ k.width n :=
      Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _))
    unfold Static.spare
    omega
  have t : Tendsto (fun x => x.1.n) P.full.l atTop :=
    (Priv.tendsto ..).comp P.sight.ext.tendsto
  filter_upwards [P.valid, t.eventually (bits (Bits (wires D))), t.eventually (bits Bool),
    t.eventually spare] with x hx hb hf hs
  exact (size_reg hx hb hf r).trans hs

end Problem

/-! ## Information and reversible edits -/

namespace Problem

variable (P : Problem D k) {α : Type} {C : Ctx α} {x : α → Input D}

def Known (C : Ctx α) (x : α → Input D) (s : Snap) : Prop :=
  Runs .nc C (fun i => P.flag s.flag (x i)) ∧
    Runs .nc C (fun i => P.signal s.capture (x i))

theorem known_iff (r : Reg k) :
    Runs .nc C (fun i => P.reg r (x i)) ↔
      P.Known C x r.snap ∧ Runs .nc C (fun i => P.cargo r (x i)) := by
  unfold reg
  change Runs .nc C (fun i => (P.flag r.snap.flag (x i),
    P.signal r.snap.capture (x i), P.cargo r (x i))) ↔ _
  exact ⟨fun h => ⟨⟨h.fst, h.snd.fst⟩, h.snd.snd⟩,
    fun h => h.1.1.pair (h.1.2.pair h.2)⟩

theorem no_stage (s : Snap) :
    Runs .nc C (fun i => P.reg ⟨s, none⟩ (x i)) ↔ P.Known C x s :=
  (P.known_iff _).trans (and_iff_left (.const 0))

theorem loaded (s : Snap) {b : Phase} {j} (h : Runs .nc C (fun i => P.piece b j (x i))) :
    Runs .nc C (fun i => P.reg ⟨s, some (b, j)⟩ (x i)) ↔ P.Known C x s := by
  refine (P.known_iff _).trans ?_
  exact and_iff_left h

private theorem runs_scan (b a : Phase) (j : ℕ) :
    Runs .nc C (fun i => P.signal (.scan b a j) (x i)) ↔
      Runs .nc C (fun i => (x i).2.1) ∧ Runs .nc C (fun i => P.sample b a j (x i)) := by
  change Runs .nc C (fun i => ((x i).2.1, P.sample b a j (x i))) ↔ _
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.pair h.2⟩

variable {P}

namespace Sight
variable (v : P.Sight C x)
include v

theorem valid : ∀ᶠ i in C.l, P.Valid (x i) := v.tendsto.eventually P.valid

theorem runs_n : Runs .nc C (fun i => (x i).1.n) :=
  (Runs.n (C := P.base)).lift v.ext

theorem poly_n : C.Poly (fun i => (x i).1.n) := v.ext.poly .self

private theorem ptr (b : Phase) :
    Runs .nc C (fun i => (P.view b (x i)).1) ↔ Runs .nc C (fun i => (x i).2.1) := by
  cases b
  · rfl
  exact ⟨fun h => (P.easy.dec v.ext h).congr (v.valid.mono fun _ hi => Mealy.dec_inc hi.call.1),
    fun h => P.easy.inc v.ext h⟩

private theorem pulse (a : Phase) (h : Runs .nc C (fun i => (x i).2.1)) :
    Runs .nc C (fun i => P.pulse a (x i)) :=
  P.out.easy.prog.pulse Cmd.blank v.ext ((v.ptr a).mpr h)

end Sight

variable (P)

theorem register (r : Reg k) : Static.Register P.W k (P.reg r) := by
  refine ⟨(P.known_iff (C := P.full) (x := fun i => i) r).mpr ⟨⟨?_, ?_⟩, ?_⟩, P.size r⟩
  · cases r.snap.flag
    · exact Runs.const _
    · exact (P.runs_cmd _).finite Cmd.isHatch
  · cases r.snap.capture with
    | off => exact Runs.const _
    | scan b a j =>
        have h := P.self.snd.fst
        have g := P.sight.pulse a h
        have m := Pulse.runs_read g (P.runs_view b).snd
        refine (P.runs_scan ..).mpr ⟨h, Runs.pi fun l => ?_⟩
        exact (((Pulse.runs_addr g).eval l).lt
          ((Runs.const j).mul (runs_span k P.sight.runs_n))).ite
          (m.eval l) (.const false)
  · obtain ⟨_, _ | ⟨b, i⟩⟩ := r
    · exact Runs.const _
    · exact runs_chunk k i P.sight.runs_n (P.runs_view b)

variable {P}

namespace Sight
variable (v : P.Sight C x)
include v

private theorem whole (b a : Phase) :
    Runs .nc C (fun i => P.signal (.whole k b a) (x i)) ↔
      Runs .nc C (fun i => (x i).2.1) ∧ Runs .nc C (fun i => P.bits b a (x i)) :=
  (P.runs_scan ..).trans (and_congr_right fun _ =>
    ⟨fun h => h.congr (v.valid.mono fun _ hi => hi.whole b a),
      fun h => h.congr (v.valid.mono fun _ hi => (hi.whole b a).symm)⟩)

/-- The appropriate snapshot reveals the emission. -/
theorem cmd {f b} (h : P.Known C x ⟨f, .whole k b b⟩) :
    Runs .nc C (fun i => P.cmd b (x i)) := by
  obtain ⟨hp, hm⟩ := (v.whole b b).mp h.2
  exact (Pulse.runs_emit (v.pulse b hp)).app hm

theorem hatch (b : Phase) :
    P.Known C x ⟨.zero, .whole k b b⟩ ↔ P.Known C x ⟨.hatch b, .whole k b b⟩ :=
  ⟨fun h => ⟨(v.cmd h).finite Cmd.isHatch, h.2⟩, fun h => ⟨.const _, h.2⟩⟩

private theorem sample_step (b a : Phase) (j : Fin k.K)
    (hc : Runs .nc C (fun i => P.piece b j.succ (x i)))
    (hp : Runs .nc C (fun i => (x i).2.1)) :
    Runs .nc C (fun i => P.sample b a j.val (x i)) ↔
      Runs .nc C (fun i => P.sample b a (j.val + 1) (x i)) := by
  have lo := (Runs.const j.val).mul (runs_span k v.runs_n)
  have hi := (Runs.const (j.val + 1)).mul (runs_span k v.runs_n)
  have ad := (Pulse.runs_addr (v.pulse a hp)).eval
  constructor <;> intro h <;> refine Runs.pi fun l => ?_
  · refine (((ad l).lt hi).ite (((ad l).lt lo).ite (h.eval l)
      (hc.testBit ((ad l).sub lo))) (.const false)).congr (Eventually.of_forall fun i => ?_)
    simp only [sample]
    split
    next h₁ =>
      split
      · rfl
      next h₂ =>
        rewrite [Nat.succ_mul] at h₁
        rewrite [piece, testBit_chunk _ _ (by omega), Nat.add_sub_of_le (le_of_not_gt h₂)]
        rfl
    · rfl
  · refine (((ad l).lt lo).ite (h.eval l) (.const false)).congr (Eventually.of_forall fun i => ?_)
    simp only [sample, Nat.succ_mul]
    split
    · exact ite_eq_left (by omega)
    · rfl

/-- Reversible update of a capture, given access to the current chunk. -/
theorem progress (b a : Phase) (f : Flag) (j : Idx k)
    (hc : Runs .nc C (fun i => P.piece b j (x i))) :
    P.Known C x ⟨f, .progress b a j.val⟩ ↔ P.Known C x ⟨f, .progress b a (j.val + 1)⟩ := by
  refine and_congr_right fun _ => ?_
  dsimp only
  cases j using Fin.cases with
  | zero =>
      refine iff_of_true (.const _) ((P.runs_scan b a 0).mpr ⟨(v.ptr b).mp ?_, ?_⟩)
      · exact hc.congr (v.valid.mono fun _ h => chunk_zero (h.ptr b))
      · exact (Runs.const (fun _ => false)).congr
          (Eventually.of_forall fun i => funext fun l => by simp [sample])
  | succ j =>
      exact (P.runs_scan b a j.val).trans ((and_congr_right (v.sample_step b a j hc)).trans
        (P.runs_scan b a (j.val + 1)).symm)

end Sight

/-! ## Effect of stepping -/

def face (P : Problem D k) (b : Phase) (y : Input D) : State :=
  ((P.view b y).1, (P.pulse .old y).write 0 (P.bits b .old y))

private theorem pair_ptr (x : State) (y : ℕ) : (x.1, y).1 = x.1 := rfl

private theorem Valid.rect {y} (h : P.Valid y) :
    Rect k y.1.n (P.face .new y) (P.face .old y) (P.view .new y) (P.view .old y) := by
  have ptr (b) : (P.face b y).1 = (P.view b y).1 :=
    pair_ptr _ ((P.pulse .old y).write 0 (P.bits b .old y))
  refine ⟨ptr _, ptr _, fun j _ => ?_⟩
  dsimp only [face]
  by_cases a : ∃ i, (P.pulse .old y).addr i = j
  · obtain ⟨i, rfl⟩ := a
    have write := (h.pulse .old).write_addr
    exact .inl ⟨write .., write ..⟩
  · have same := fun z f => (P.pulse .old y).write_other z f (not_exists.mp a)
    refine .inr ⟨(same ..).trans (same ..).symm, ?_⟩
    rewrite [view_new]
    dsimp only
    exact same ..

private theorem Valid.gate {y} (h : P.Valid y) :
    P.bits .new .old y = (P.pulse .old y).gate (P.bits .old .old y) := by
  rewrite [bits, view_new]
  dsimp only
  exact (h.pulse .old).read_write ..

namespace Sight
variable (v : P.Sight C x)
include v

/-- Reversible progression of the observation through a step. -/
theorem gate (f : Flag) :
    P.Known C x ⟨f, .whole k .old .old⟩ ↔ P.Known C x ⟨f, .whole k .new .old⟩ := by
  refine and_congr_right fun _ =>
    (v.whole .old .old).trans ((and_congr_right fun hp => ?_).trans (v.whole .new .old).symm)
  have hg := v.pulse .old hp
  constructor <;> intro h
  · exact ((Pulse.runs_gate hg).app h).congr (v.valid.mono fun _ hi => hi.gate.symm)
  · exact ((Pulse.runs_gate_inv hg).app h).congr
      (v.valid.mono fun _ hi => by rw [hi.gate, Equiv.symm_apply_apply])

private theorem face {b f} (h : P.Known C x ⟨f, .whole k b .old⟩) :
    Runs .nc C (fun i => P.face b (x i)) := by
  obtain ⟨hp, hm⟩ := (v.whole b .old).mp h.2
  exact ((v.ptr b).mpr hp).pair
    (Pulse.runs_write (v.pulse .old hp)
      (((NC.IsPoly.const k.segments).mul (k.poly_segWidth v.poly_n)).mono
        (v.valid.mono fun _ hi => (hi.pulse .old).bound))
      (.const 0) hm)

/-- Current observation determines the required change of packet displacement. -/
theorem change {f} (h : P.Known C x ⟨f, .whole k .old .old⟩) (R : Rail k) :
    RunsQ .nc C (fun i =>
      amount k (x i).1.n R (P.view .new (x i)) - amount k (x i).1.n R (P.view .old (x i))) :=
  ((runs_amount k R v.runs_n v.poly_n (v.face ((v.gate _).mp h))).sub
    (runs_amount k R v.runs_n v.poly_n (v.face h))).congr
      (v.valid.mono fun _ hi => hi.rect.amount_diff R)

end Sight

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
