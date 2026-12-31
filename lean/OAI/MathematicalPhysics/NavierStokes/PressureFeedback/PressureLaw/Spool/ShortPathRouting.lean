module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Bobbin

/-!
# Routing via short paths

Intermediate language between Fabric (virtual memory/spindle)
and Channel (physical gates). A circuit of short spatial paths,
each with an input and output level. Each path will compile to
four wires, including possible dummy wires.

This modularizes error accounting: the bus accepts candidates
with **per-path** faults, of a slightly larger allowed price than
the **per-wire** faults of a channel. We never accumulate prices
by following dependencies from path to path.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.PressureLaw.Spool

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

open Loom Scatter

variable [Scale] [Params] [Loom]

/-- A silent profile has zero readout. -/
public lemma silent (i : Station) (z) :
    EqOn (g.readout start finish (fun _ => fixed i) 0 z) 0 Ω := by
  intro x hx
  have n := natural_integrate board start_mem (E := 𝓡)
  refine n.zero_at finish_mem hx (fun t ht => ?_)
  have hp : (t, x) ∈ b.dom := ⟨n.sub_interval finish_mem ht, hx⟩
  have zz (i) : (0 : AsymptoticMatrix3).col i = 0 := rfl
  simp [Vie.watch, Shot.watch, slice, zz, (station_natural day finish_mem i).zero hp]

@[expose] public section

/-! ## Circuit language -/

/-- A circuit of paths with sensing, mixing, signal and actuation as in a channel. -/
structure RoutingCircuit (ι κ : Type) where
  node : ι → Node
  phase : ι → Fin 2
  src : ι → Terminal
  dst : ι → Terminal
  path : ι → Pathway
  sense : ι → FieldOn Duo
  mix : ι → ι → AsymptoticVector3 → 𝓡
  pin : ι → Pin n → AsymptoticVector3 → 𝓡
  taps : κ → ι
  act : κ → FieldOn Duo

variable {ι κ : Type} [Index ι] [Index κ]

namespace RoutingCircuit
variable (B : RoutingCircuit ι κ)

abbrev box := Channel.spec.spatial Ω

abbrev epoch (i : ι) := time (B.node i)

def Before (i j : ι) : Prop :=
  B.epoch i < B.epoch j ∨ B.epoch i = B.epoch j ∧ B.phase i < B.phase j

structure OK : Prop where
  size : ‖Index.size ι‖ ≤ cost 675
  delivery_size : ‖Index.size κ‖ ≤ cost 675
  index : Change B.node
  phase : Select B.phase
  paths : Strand box v.Q (cost 674) B.src B.dst B.path
  taps : Change B.taps
  sense : Bill (Channel.spec.box b) B.sense (cost 674)
  act : Bill (Channel.spec.box b) B.act (cost 674)
  mix : Bill box (Function.uncurry B.mix) (cost 674)
  pin : Bill box (Function.uncurry B.pin) (cost 674)
  sense_support : ∀ i, b.Holds v.Q (B.sense i)
  act_support : ∀ k, b.Holds v.R (B.act k)
  connect : ∀ i j, ∀ x ∈ Ω, B.mix i j x ≠ 0 → B.dst j = B.src i ∧ B.Before j i
  reads : ∀ i, ∀ p ∈ b.slab wide, B.sense i p ≠ 0 →
    (B.src i).level ≤ 3 ∧ p.1 < B.epoch i - gap 686
  plays : ∀ k, ∀ p ∈ b.slab wide, B.act k p ≠ 0 →
    5 ≤ (B.dst (B.taps k)).level ∧ B.epoch (B.taps k) + gap 686 < p.1

def command (k : κ) :=
  g.L.cmd start (fun _ => fixed (B.dst (B.taps k)).station) (B.act k)

def stress (ret : ι → AsymptoticVector3 → 𝓡) (p : Event) : AsymptoticMatrix3 :=
  total (fun k => ret (B.taps k) p.2 • B.command k p)

def external (c : Contest (Pin n)) (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  total (fun a => B.pin i a x * c.signal a)

variable (c : Contest (Pin n)) (s : Team)

def send (z₀ : FieldOn AsymptoticVector3) (ret : ι → AsymptoticVector3 → 𝓡)
    (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  g.readout start finish (fun _ => fixed (B.src i).station) (B.sense i)
    (g.response Ω start s.Q z₀) x + B.external c i x +
    total (fun j => B.mix i j x * ret j x)

abbrev port (t : Terminal) := (plain t.level).spatial Ω

/-- Per-path simulation. A perturbation of the send is still mapped,
by the exact path, close to the return. -/
def Tracks (i : ι) (send ret : AsymptoticVector3 → 𝓡) (e : ℝ) : Prop :=
  ∀ {δ}, e ≤ δ → ∀ {f}, RegularOn f Ω → Tab (port (B.src i)) (send - f) δ →
    Tab (port (B.dst i)) (ret - (B.path i).run (g.shot (B.epoch i)) Ω f)
      (cost 674.15 * δ)

/-- Runs with errors in the state and per-path faults (Tracks). -/
structure Candidate (z₀ : FieldOn AsymptoticVector3)
    (ret : ι → AsymptoticVector3 → 𝓡) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  reg : RegularOn z₀ b.dom
  support : b.Holds v.R z₀
  store : Store Ω ret
  momentum : ∃ err, Tab ((plain 4).box b) err e ∧ b.Holds v.R err ∧
    EqOn z₀ (g.L.passive start
      (g.force (g.vo Ω s.Q z₀) (B.stress ret) + err))
      (b.slab span)
  tracks : ∀ i, B.Tracks i (B.send c s z₀ ret i) (ret i) e

/-- It suffices to bound the state and the sends and to win; all other estimates
can be recovered path-by-path. -/
structure Estimate (z₀ : FieldOn AsymptoticVector3)
    (ret : ι → AsymptoticVector3 → 𝓡) (e : ℝ) : Prop where
  state : Tab ((plain 4).box b) z₀ (cost 675 * (c.size ⊔ e))
  sends : ∀ i, Tab (port (B.src i)) (B.send c s z₀ ret i) (cost 674.9 * (c.size ⊔ e))
  win : c.Win v s z₀ (cost 675 * e)

def Stable : Prop :=
  ∀ z₀ ret e, B.Candidate c s z₀ ret e → B.Estimate c s z₀ ret e

end RoutingCircuit
end

/-! ## Expand: four wires per path, padding with dummies if shorter

A delivery taps the last *active* wire in a path. The time of every wire in
a path is the decision time; the stage is determined by path phase and position.

The first wire gets exactly the prescribed send (given the returns on
last-active wires). Each subsequent active wire gets exactly the
preceding return. Dummy wires send zero; we don't care about their returns
(but they'll need to be priced in any case).
-/

namespace RoutingCircuit
variable {ι κ : Type}

variable (B : RoutingCircuit ι κ)

omit [Scale] [Params] [Loom] in
lemma val_slot {k} (hk : k < 4) : (Fin.ofNat 4 k).val = k := Nat.mod_eq_of_lt hk

def last (i : ι) : Fin 4 := Fin.ofNat 4 ((B.path i).length - 1)

def plug (i : ι) := (i, B.last i)

def edge (x : ι × Fin 4) := wire (B.path x.1) x.2.val

def priority (x : ι × Fin 4) := 4 * (B.phase x.1).val + x.2.val

def prev (x : ι × Fin 4) : ι × Fin 4 := (x.1, Fin.ofNat 4 (x.2.val - 1))

open Classical in
def expand : Channel (ι × Fin 4) κ (Pin n) where
  time x := B.epoch x.1
  stage x := 4 ^ B.priority x
  src x := (B.edge x).src.station
  dst x := (B.edge x).dst.station
  lower x := (B.edge x).src.level
  upper x := (B.edge x).dst.level
  degree x := (B.edge x).degree
  axis x := (B.edge x).axis
  pre x := (B.edge x).pre
  post x := (B.edge x).post
  taps k := B.plug (B.taps k)
  act := B.act
  sense x := if x.2 = 0 then B.sense x.1 else 0
  pin x a := if x.2 = 0 then B.pin x.1 a else 0
  mix x y :=
    if x.2 = 0 then
      if y.2 = B.last y.1 then B.mix x.1 y.1 else 0
    else if x.2.val < (B.path x.1).length then
      if y = prev x then 1 else 0
    else 0

omit [Scale] [Params] [Loom] in
lemma prev_succ (i : ι) (k : Fin 4) (hk : k ≠ 0) :
    (prev (i, k)).2.val + 1 = k.val := by
  change (Fin.ofNat 4 (k.val - 1)).val + 1 = k.val
  rw [val_slot ((Nat.sub_le ..).trans_lt k.isLt)]
  exact Nat.sub_add_cancel (Fin.pos_iff_ne_zero.mpr hk)

variable [Index ι] [Index κ] {B}

omit [Params] [Loom] in
lemma wire_count (m : ℕ) [NeZero m] : ‖Index.size (ι × Fin m)‖ = ‖Index.size ι‖ := by
  rw [Index.size_prod, norm_mul, Index.size_fin, norm_natCast_col (NeZero.ne m), mul_one]

variable {c : Contest (Pin n)} {s : Team}
  {z₀ : FieldOn AsymptoticVector3} {r : ι × Fin 4 → AsymptoticVector3 → 𝓡}

namespace OK
variable (h : B.OK)
include h

lemma last_succ (i) : (B.last i).val + 1 = (B.path i).length := by
  obtain ⟨l, u⟩ := h.paths.length i
  rw [last, val_slot ((Nat.sub_lt l Nat.zero_lt_one).trans_le u)]
  exact Nat.sub_add_cancel l

lemma first_src (i) : (B.edge (i, 0)).src = B.src i :=
  (wire_spec (h.paths.ok i) (h.paths.length i).1).1

lemma last_dst (i) : (B.edge (B.plug i)).dst = B.dst i := by
  change boundary (B.src i) (B.path i) ((B.last i).val + 1) = B.dst i
  rw [h.last_succ]
  exact boundary_end (h.paths.ok i)

lemma last_var : Select B.last :=
  h.paths.varies.map fun n => Fin.ofNat 4 (n - 1)

lemma plug_var : Change B.plug := Change.id.prod (h.last_var.choice id)

lemma thread : Thread box v.Q (cost 674) B.edge :=
  (h.paths.pull Change.id.fst).fees_at (Change.id.snd.select.map Fin.val)

lemma links (x y) {z} (hz : z ∈ Ω) (hne : B.expand.mix x y z ≠ 0) :
    (B.edge y).dst = (B.edge x).src ∧ B.expand.Before y x := by
  rcases x with ⟨i, k⟩; rcases y with ⟨j, l⟩
  dsimp [expand] at hne
  split_ifs at hne with h0 ht ha hy <;> try exact (hne rfl).elim
  · subst k l
    obtain ⟨e, bef⟩ := h.connect i j z hz hne
    refine ⟨(h.last_dst j).trans (e.trans (h.first_src i).symm), ?_⟩
    rcases bef with t | ⟨t, p⟩
    · exact Or.inl t
    refine Or.inr ⟨t, pow_lt_pow_right₀ Nat.one_lt_ofNat ?_⟩
    dsimp [priority]; omega
  · rw [hy]
    have e := prev_succ i k h0
    constructor
    · change boundary (B.src i) (B.path i) ((prev (i, k)).2.val + 1) = _
      rw [e]
      exact (wire_spec (h.paths.ok i) ha).1.symm
    · refine Or.inr ⟨rfl, pow_lt_pow_right₀ Nat.one_lt_ofNat ?_⟩
      exact Nat.add_lt_add_left (Nat.lt_of_succ_le e.le) _

lemma mix_bill :
    Bill box (Function.uncurry B.expand.mix) (cost 674) := by
  classical
  let Z := (ι × Fin 4) × (ι × Fin 4)
  have k : Select (fun z : Z => z.1.2) := Change.id.fst.snd.select
  have l : Select (fun z : Z => z.2.2) := Change.id.snd.snd.select
  have p : Change (fun z : Z => prev z.1) :=
    Change.id.fst.fst.prod (k.choice (fun x => Fin.ofNat 4 (x.val - 1)))
  have hz : Bill box (fun _ : Z => (0 : AsymptoticVector3 → 𝓡)) (cost 674) :=
    Bill.zero.mono (Real.exp_pos _).le
  have one : Bill box (fun _ : Z => (1 : AsymptoticVector3 → 𝓡)) (cost 674) :=
    Bill.varies (Varies.const 1) fun _ => norm_one.trans_le (one_le_cost _)
  refine (k.map (· = 0)).bill_ite ?_ ?_
  · exact ((l.prod (h.last_var.pull Change.id.snd.fst)).map (fun x => x.1 = x.2)).bill_ite
      (h.mix.pull (Change.id.fst.fst.prod Change.id.snd.fst)) hz
  · have test := (k.prod (h.paths.varies.pull Change.id.fst.fst)).map (fun x => x.1.val < x.2)
    exact test.bill_ite ((Change.id.snd.select_eq p).bill_ite one hz) hz

lemma expand_ok [HarmonicTransfer.FarApart] : B.expand.OK v where
  wire_size := (wire_count 4).trans_le h.size
  delivery_size := h.delivery_size
  signal_size := by
    rw [wire_count n]
    trop [norm_size_node]
  time_var := time_varies.pull (h.index.comp Change.id.fst)
  stage_var := ((h.phase.pull Change.id.fst).prod Change.id.snd.select).varies
    (fun x : Fin 2 × Fin 4 => 4 ^ (4 * x.1.val + x.2.val))
  src_var := h.thread.src.map Terminal.station
  dst_var := h.thread.dst.map Terminal.station
  degree_var := h.thread.degree
  axis_var := h.thread.axis
  taps_var := h.plug_var.comp h.taps
  bill_pre := h.thread.pre.bill
  bill_post := h.thread.post.bill
  bill_sense := (Change.id.snd.select.map (· = 0)).bill_ite
    (h.sense.pull Change.id.fst) (Bill.zero.mono h.sense.nonneg)
  bill_act := h.act
  bill_mix := h.mix_bill
  bill_pin := (Change.id.fst.snd.select.map (· = 0)).bill_ite
    (h.pin.pull (Change.id.fst.fst.prod Change.id.snd))
    (Bill.zero.mono h.pin.nonneg)
  pre_support := h.thread.pre.inside
  post_support := h.thread.post.inside
  sense_support x := by
    dsimp [expand]; split
    · exact h.sense_support _
    · exact fun _ _ _ _ hn => (hn rfl).elim
  act_support := h.act_support
  decision x := time_decision _
  stage_one x := one_le_pow₀ Nat.one_lt_ofNat.le
  stage_unit x := by rw [expand, norm_pow, norm_ofNat_col, one_pow]
  stage_gap x y hlt := by
    dsimp [expand] at hlt ⊢
    rw [← pow_succ']
    exact pow_le_pow_right₀ Nat.one_lt_ofNat.le
      ((pow_lt_pow_iff_right₀ Nat.one_lt_ofNat).mp hlt)
  lower x := (h.paths.edge x.1 x.2).lower
  upper x := (h.paths.edge x.1 x.2).upper
  degree x := (h.paths.edge x.1 x.2).degree
  gain x := (h.paths.edge x.1 x.2).gain
  axis x := (h.paths.edge x.1 x.2).axis
  connect x y _ hz hn :=
    let g := h.links x y hz hn
    ⟨congrArg Terminal.station g.1, le_of_eq (congrArg Terminal.level g.1.symm), g.2⟩
  reads x p hp hn := by
    rcases x with ⟨i, k⟩
    dsimp [expand] at hn ⊢
    split at hn
    · subst k; rw [h.first_src]; exact h.reads i p hp hn
    · exact (hn rfl).elim
  plays k p hp hn := by
    dsimp [expand]; rw [h.last_dst]
    exact h.plays k p hp hn

lemma expand_stress :
    B.expand.stress (smoothView g) r = B.stress (r ∘ B.plug) := by
  funext p
  simp only [Channel.stress, Channel.deliver, expand, h.last_dst]
  rfl

lemma expand_first (hr : Store Ω r) (i) :
    EqOn (B.expand.send v (smoothView g) c s z₀ r (i, 0))
      (B.send c s z₀ (r ∘ B.plug) i) Ω := by
  intro x hx
  have mix : total (fun j => B.expand.mix (i, 0) j x * r j x) =
      total (fun j => B.mix i j x * (r ∘ B.plug) j x) := by
    have hm : Store Ω (B.expand.mix (i, 0)) :=
      h.mix_bill.store.pull ((Change.const (i, 0)).prod Change.id)
    rw [total_prod ((hm.mul hr).varies hx)]
    refine congrArg total (funext fun j => ?_)
    rw [total_single (B.last j)]
    · simp [expand, plug]
    · exact fun k hk => by simp [expand, hk]
  rw [Channel.send, Channel.source, mix]
  simp only [send, Channel.external, expand, h.first_src, ite_eq_left]
  rfl

end OK

section
variable (B c s z₀ r)

omit [Index κ] in
lemma expand_next (i) (k : Fin 4) (hk : k ≠ 0) :
    EqOn (B.expand.send v (smoothView g) c s z₀ r (i, k))
      (if k.val < (B.path i).length then r (prev (i, k)) else 0) Ω := by
  intro x hx
  rw [Channel.send, Channel.source]
  simp only [Channel.external, expand, hk, ite_false, Pi.zero_apply, zero_mul, total_zero,
    smoothView, silent _ _ hx]
  simp only [zero_add]
  split
  · rw [total_single (prev (i, k))]
    · simp
    · exact fun j hj => by simp [hj]
  · simp [total_zero]

end

/-! ## Simulation

At each path boundary, compare the ideal field (exact execution
from any given input) with the field actually sent/returned there.
Gate bounds on the difference applied inside a *single short path*
let us both discharge the Tracks condition and recover all the
bounds on actual internal wires from an input bound.
-/

namespace OK

variable {e : ℝ}

def rate (δ : ℝ) (k : ℕ) := cost 674.1 ^ k * δ

omit [Scale] [Loom] in
lemma ceiling [HarmonicTransfer.FarApart] {δ} (hδ : 0 ≤ δ) {k} (hk : k ≤ 4) :
    rate δ k ≤ cost 674.15 * δ :=
  mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (one_le_cost _) hk).trans (by trop)) hδ

omit [Scale] [Loom] in
lemma step {δ} (he : 0 ≤ e) (le : e ≤ δ) (k) :
    e ⊔ cost 674.1 * rate δ k ≤ rate δ (k + 1) := by
  apply max_le
  · exact le.trans (le_mul_of_one_le_left (he.trans le) (one_le_pow₀ (one_le_cost _)))
  · rw [rate, rate, pow_succ', mul_assoc]

section
variable (B c s z₀ r)

/-- Actual field at a path boundary. -/
def actual (i : ι) : ℕ → (AsymptoticVector3 → 𝓡)
  | 0 => B.send c s z₀ (r ∘ B.plug) i
  | k + 1 => r (i, Fin.ofNat 4 k)

end

variable (ok : B.OK) (run : B.expand.Candidate v g c s z₀ r e)

include ok

lemma gate [HarmonicTransfer.FarApart] [GateTheory] (x : ι × Fin 4) :
    Kernel.Level Ω (B.edge x).src.level (B.edge x).dst.level
      (B.expand.gate v (smoothView g) x) (cost 674.1) :=
  have h := ok.expand_ok
  day.fitted (time_wide (B.node x.1)) _ _
    ⟨h.pre_support x, h.bill_pre.tab x⟩ ⟨h.post_support x, h.bill_post.tab x⟩
    (h.axis x) ⟨h.degree x, (h.lower x).1, (h.lower x).2, h.gain x⟩

include run

lemma now {i k} (hk : k < (B.path i).length) :
    EqOn (B.expand.send v (smoothView g) c s z₀ r (i, Fin.ofNat 4 k)) (actual B c s z₀ r i k) Ω := by
  have val := val_slot (hk.trans_le (ok.paths.length i).2)
  cases k with
  | zero => exact ok.expand_first run.store i
  | succ k =>
    have t := expand_next B c s z₀ r i (Fin.ofNat 4 (k + 1)) (by omega)
    rw [ite_eq_left (by omega)] at t
    simpa only [prev, actual, val, Nat.add_sub_cancel] using t

variable [HarmonicTransfer.FarApart] [GateTheory] [Projection]

/-- Propagate a local discrepancy from the entrance along all active wires. -/
lemma propagate (i : ι) {δ} (le : e ≤ δ) {u} (hu : RegularOn u Ω)
    (hs : Tab (port (B.src i)) (actual B c s z₀ r i 0 - u) δ)
    {k} (hk : k ≤ (B.path i).length) :
    let ideal := Way.run ((B.path i).take k) (g.shot (B.epoch i)) Ω u
    RegularOn ideal Ω ∧
    Tab (port (boundary (B.src i) (B.path i) k)) (actual B c s z₀ r i k - ideal) (rate δ k) ∧
    (u = 0 → EqOn ideal 0 Ω) := by
  induction k with
  | zero =>
    simp only [List.take_zero, Way.run_nil, rate, pow_zero, one_mul]
    exact ⟨hu, hs, fun hz _ _ => congrFun hz _⟩
  | succ k ih =>
    let x : ι × Fin 4 := (i, Fin.ofNat 4 k)
    let w := Way.run ((B.path i).take k) (g.shot (B.epoch i)) Ω u
    have edge : wire (B.path i) k = B.edge x := by
      simp only [RoutingCircuit.edge, x, val_slot (lt_of_lt_of_le hk (ok.paths.length i).2)]
    obtain ⟨src, legal⟩ := wire_spec (ok.paths.source venue.law QΩ i) hk
    rw [edge] at src legal
    obtain ⟨reg, t, zero⟩ := ih (le_of_lt hk)
    rw [← src] at t
    -- Bound the difference at the wire's entrance.
    let z := B.expand.send v (smoothView g) c s z₀ r x
    have d : Tab (port (B.edge x).src) (z - w) (rate δ k) :=
      t.congr op (fun _ hy => congrArg (· - _) (ok.now run hk hy))
    have rz : RegularOn z Ω := (d.reg.add reg).congr (by intro y _; simp [w])
    rw [take_succ hk, boundary, edge, Way.run_append]
    -- Pass the difference through the linear gate; add a small fault.
    let G := B.expand.gate v (smoothView g) x
    have a : Act Ω (fun u => RegularOn u Ω) G := by
      exact (legal.runs (vie.shot (time_mem (B.node i))) openΩ).toAct
    refine ⟨show RegularOn (G w) _ from a.reg reg, ?_,
      fun hz => (a.congr (zero hz)).trans a.zero⟩
    change Tab (port (B.edge x).dst) (r x - G w) _
    have p := ((run.faults x).add (ok.gate x d)).mono (step run.nonneg le k)
    apply p.congr op
    intro y hy
    have lin : G (z - w) y = G z y - G w y := a.sub rz reg hy
    change _ = r x y - G z y + G (z - w) y
    rw [lin]; exact (sub_add_sub_cancel ..).symm

lemma candidate : B.Candidate c s z₀ (r ∘ B.plug) e where
  nonneg := run.nonneg
  reg := run.reg
  support := run.support
  store := run.store.pull ok.plug_var
  momentum := by rw [← ok.expand_stress]; exact run.momentum
  tracks i := by
    intro δ le u hu hs
    have t := (ok.propagate run i le hu hs le_rfl).2.1.mono
      (ceiling (run.nonneg.trans le) (ok.paths.length i).2)
    have endpt : actual B c s z₀ r i (B.path i).length = (r ∘ B.plug) i := by
      rw [← ok.last_succ i, actual, Fin.ofNat_val_eq_self]
      rfl
    rwa [boundary_end (ok.paths.ok i), List.take_length, endpt] at t

/-- Retreat from path conclusions to estimates inside every path. -/
lemma sends {i : ι} {δ} (le : e ≤ δ)
    (hs : Tab (port (B.src i)) (B.send c s z₀ (r ∘ B.plug) i) δ) (k : Fin 4) :
    Tab (port (B.edge (i, k)).src) (B.expand.send v (smoothView g) c s z₀ r (i, k))
      (cost 674.15 * δ) := by
  by_cases hk : k.val < (B.path i).length
  · have d : Tab (port (B.src i)) (actual B c s z₀ r i 0 - 0) δ := by rw [sub_zero]; exact hs
    obtain ⟨-, t, z⟩ := ok.propagate run i le (show RegularOn 0 _ from RegularOn.const _) d hk.le
    have now := ok.now run hk
    rw [Fin.ofNat_val_eq_self] at now
    rw [edge, (wire_spec (ok.paths.ok i) hk).1]
    refine (t.congr op ?_).mono (ceiling (run.nonneg.trans le) k.isLt.le)
    intro x hx
    rw [Pi.sub_apply, z rfl hx, Pi.zero_apply, sub_zero]
    exact now hx
  · have k0 : k ≠ 0 := by rintro rfl; exact hk (ok.paths.length i).1
    have now : EqOn (B.expand.send v (smoothView g) c s z₀ r (i, k)) 0 Ω := by
      simpa only [ite_eq_right hk] using expand_next B c s z₀ r i k k0
    exact (Tab.zero.congr op now).mono (mul_nonneg (Real.exp_pos _).le (run.nonneg.trans le))

lemma estimate (stable : B.Stable c s) :
    B.expand.Estimate v g c s z₀ r e := by
  obtain ⟨state, send, win⟩ := stable _ _ _ (ok.candidate run)
  have he := run.nonneg
  have sent (x : ι × Fin 4) := ok.sends run (by trop [he]) (send x.1) x.2
  refine ⟨state, fun x => ?_, fun x => (sent x).mono (by trop [he]), win⟩
  refine (((run.faults x).add (ok.gate x (sent x))).congr op ?_).mono (by trop [he])
  intro y _
  exact (sub_add_cancel _ _).symm

end OK

/-- Compile path stability to a channel. -/
public theorem OK.result [HarmonicTransfer.FarApart] [GateTheory] [Projection]
    (h : B.OK)
    (stable : ∀ c s d, Trial v g a c s d → B.Stable c s) :
    Result v g a :=
  ⟨_, _, _, _, B.expand, h.expand_ok, fun _ _ _ trial _ _ _ run =>
    h.estimate run (stable _ _ _ trial)⟩

end RoutingCircuit
end PressureFeedback.PressureLaw.Spool

end

end OAI.MathematicalPhysics.NavierStokes
