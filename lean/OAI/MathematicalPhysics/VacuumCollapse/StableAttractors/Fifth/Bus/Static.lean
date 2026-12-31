module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusHardware
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.Pocket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusRoutes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft.ResetPairExample
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Check
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayCheck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Bus layout: static certificates

Layout part of Bus.1–2:
* assembling the wiring plan out of vertices;
* star ports and tokens realizing each prescribed interface;
* pricing and delays;
* layout size parameters (e.g. route counts);
* kinematic and filter checks;
* assembly.

This is an implementation file behind `Pass`, `Spacing`, `Metadata`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Static

set_option autoImplicit false

open scoped Accelerate

open scoped Price Tactic.Generic

open Far Finset
open Logic (sum_singletons)
open Ep (K B beatShift wBus χ)

variable [Epoch]

public lemma last_ge : 8 ≤ last := by
  unfold last Ep.resetCount
  have := Epoch.num_pos 5000000
  omega

public lemma start_range (s : Stream) : 1 ≤ s.start ∧ s.start ≤ 4 := by
  rcases s with ((_ | _) | _) <;> simp [Stream.start]

lemma start_lt (s : Stream) : s.start < last :=
  lt_of_le_of_lt (start_range s).2 (lt_of_lt_of_le (by decide) last_ge)

public lemma steps {s : Stream} {n} : n ∈ s.steps ↔ s.start ≤ n ∧ n < last :=
  mem_Ico

/-! ## Wiring plan

Work at the interface level (`Pulse`, `Routes`); no gate details.
We certify a `JoinPlan` for a fold whose blocks will be computing
nodes (gate with token supplies) or cables. For socket balance,
compute the sum over the node list by node type; collect fibers of
source/destination of routes; split off first or last slots in streams.
Separately, assign stage indices ensuring inputs are available. -/

section

variable [Cur]

/-- Includes cut wires (`memory`), which are to be exposed on both sides. -/
def allWires : Finset Wire :=
  streams.biUnion (fun s => (Icc s.start last).image (.chain s)) ∪
  routes.image .send ∪ routes.image .drain

variable {M : Type*} [AddCommMonoid M]

section Reindex
omit [Epoch] [Cur]
variable {α β γ : Type*} [DecidableEq γ]

theorem sum_arm {f : γ → M} {s : Finset γ} {t : Finset α} {g : α → γ}
    (inj : Function.Injective g) (disj : ∀ a, g a ∉ s) :
    ∑ x ∈ s ∪ t.image g, f x = (∑ x ∈ s, f x) + ∑ a ∈ t, f (g a) := by
  rw [sum_union, sum_image inj.injOn]
  apply disjoint_right.mpr
  rintro _ h
  obtain ⟨a, -, rfl⟩ := mem_image.mp h
  exact disj a

theorem sum_grid {f : γ → M} {s : Finset α} {t : α → Finset β} {g : α → β → γ}
    (inj : ∀ {a b a' b'}, g a b = g a' b' → a = a' ∧ b = b') :
    ∑ x ∈ s.biUnion (fun a => (t a).image (g a)), f x =
      ∑ a ∈ s, ∑ b ∈ t a, f (g a b) := by
  rw [sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image fun _ _ _ _ h => (inj h).2
  · refine fun a _ a' _ ne => disjoint_left.mpr ?_
    intro _ hx hx'
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx
    obtain ⟨_, _, e⟩ := mem_image.mp hx'
    exact ne (inj e.symm).1

end Reindex

theorem sum_streams (f : Stream → M) :
    ∑ s ∈ streams, f s =
      (∑ i, f (.head i)) + ∑ o ∈ targets, f (.tail o) := by
  rw [streams, sum_arm (@Stream.tail.inj _) (by simp),
    sum_image (Function.Injective.injOn (@Stream.head.inj _))]

/-- Bag of sockets indexed by the entries of `allWires`. -/
def inventory : Multiset Socket := ∑ w ∈ allWires, ({w.slot} : Multiset Socket)

theorem slot_sum : inventory =
    (∑ s ∈ streams, ∑ n ∈ Icc s.start last, ({s.slot n} : Multiset Socket)) +
    (∑ r ∈ routes, ({r.send} : Multiset Socket)) +
    ∑ r ∈ routes, ({r.drain} : Multiset Socket) := by
  rw [inventory, allWires,
    sum_arm (@Wire.drain.inj _) (by simp), sum_arm (@Wire.send.inj _) (by simp),
    sum_grid (@Wire.chain.inj _)]
  rfl

theorem sum_nodes (f : Node → M) :
    ∑ t ∈ nodes, f t =
      (∑ s ∈ streams, ∑ n ∈ s.steps, f (.inl (.one s n))) +
        (∑ p, f (.inl (.detect p))) +
        (∑ i, f (.inl (.fan i))) +
        (∑ o ∈ targets, f (.inl (.collect o))) +
      ((∑ r ∈ routes, f (.inr (.branch r))) +
        ∑ o ∈ targets, f (.inr (.restore o))) := by
  rw [nodes, sum_disjSum, calcs,
    sum_arm (@Calc.collect.inj _) (by simp),
    sum_arm (@Calc.fan.inj _) (by simp),
    union_comm (univ.image Calc.detect),
    sum_arm (@Calc.detect.inj _) (by simp),
    sum_grid (@Calc.one.inj _),
    cables, sum_arm (@Cable.restore.inj _) (by simp),
    sum_image (Function.Injective.injOn (@Cable.branch.inj _))]

theorem sum_in : ∑ t ∈ nodes, inputs t = inventory := by
  have finish (s : Stream) (f : ℕ → Multiset Socket) :
      ∑ n ∈ Icc s.start last, f n = (∑ n ∈ s.steps, f n) + f last :=
    (sum_Ico_add_eq_sum_Icc (start_lt s).le).symm
  rw [sum_nodes, slot_sum]
  simp only [inputs, Calc.inputs, Cable.input, ← sum_singletons, sum_const_zero,
    add_zero, finish, sum_add_distrib]
  rw [sum_streams (fun s => ({s.slot last} : Multiset Socket))]
  unfold toOut
  rw [sum_fiberwise_of_maps_to (show ∀ r ∈ routes, r.dst ∈ targets from
    fun r h => ((mem_routes _).mp h).1)]
  abel

theorem sum_out : ∑ t ∈ nodes, outputs t = inventory + Ep.driveList := by
  have front (s : Stream) (f : ℕ → Multiset Socket) :
      ∑ n ∈ Icc s.start last, f n = f s.start + ∑ n ∈ s.steps, f (n+1) := by
    rw [Stream.steps, sum_Ico_add' f, Ico_add_one_add_one_eq_Ioc,
      add_sum_Ioc_eq_sum_Icc (start_lt s).le]
  have start :
      ∑ s ∈ streams, ({s.slot s.start} : Multiset Socket) =
      Ep.memList +
        (∑ p, ∑ b, ({(Stream.head (.inr (p, b))).slot 1} : Multiset Socket)) +
        ∑ o ∈ targets, ({(Stream.tail o).slot 4} : Multiset Socket) := by
    rw [sum_streams, Fintype.sum_sum_type, Fintype.sum_prod_type, Ep.memList, ← sum_singletons]
    rfl
  have exit :
      ∑ o ∈ targets, ({sink o} : Multiset Socket) = Ep.memList + Ep.driveList := by
    rw [targets, sum_disjSum, Ep.memList, Ep.driveList, ← sum_singletons, ← sum_singletons]
    rfl
  rw [sum_nodes, slot_sum]
  simp only [outputs, Calc.outputs, Cable.output, ← sum_singletons, fromIn,
    front, sum_add_distrib]
  rw [start, exit, sum_fiberwise]
  abel

end

def memory (i : Ep.FIndex) : Wire := .chain (.head (.inl i)) 4

lemma mem_inj : Function.Injective memory := by
  intro i j e
  exact Sum.inl.inj (Stream.head.inj (Wire.chain.inj e).1)

lemma wiring (w : Wire) : w.slot = w.inside ∨ w ∈ univ.image memory := by
  unfold Wire.slot
  split
  · exact .inr (mem_image_of_mem _ (mem_univ _))
  · exact .inl rfl

section
variable [Cur]

/-- Intermediate wires that we consume without exposing either end. -/
def wires : Finset Wire :=
  allWires \ (univ.image memory)

/-- Hidden socket multiset for folding. -/
def join : Multiset Socket := wires.val.map Wire.inside

lemma sum_partition : inventory = join + Ep.memList := by
  have sub : univ.image memory ⊆ allWires := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.mp hw
    apply mem_union_left
    apply mem_union_left
    apply mem_biUnion.mpr
    exact ⟨.head (.inl i), stream_head _, mem_image.mpr
      ⟨4, mem_Icc.mpr ⟨le_refl _, (start_lt (.head (.inl i))).le⟩, rfl⟩⟩
  rw [inventory, ← sum_sdiff sub, sum_image mem_inj.injOn,
    join, ← sum_singletons, Ep.memList, ← sum_singletons]
  refine congrArg₂ (· + ·) (sum_congr rfl fun w hw => ?_) rfl
  rw [(wiring w).resolve_right (mem_sdiff.mp hw).2]

lemma fresh_join : FreshWires Ep.busRoot join :=
  FreshWires.mapped _ _ (fun _ _ => ⟨rfl, rfl⟩)

end

/-- Stage on a stream. -/
def stageS : Stream → ℕ → ℕ
  | .head _, n => n
  | .tail _, n => last + n

def stage : Node → ℕ
  | .inl (.detect _) => 0
  | .inl (.one s n) => stageS s n
  | .inl (.fan _) => last
  | .inr (.branch _) => last+1
  | .inl (.collect _) => last+2
  | .inr (.restore _) => last + last

section

variable [Cur]

lemma stage_le {t} (ht : t ∈ nodes) : stage t ≤ last + last := by
  have := last_ge
  rcases t with ((_ | _ | _ | _) | (_ | _)) <;> dsimp only [stage]
  case inl.one s n =>
    have := steps.mp ((mem_one ..).mp (mem_calc.mp ht)).2
    cases s <;> dsimp only [stageS] <;> omega
  all_goals omega

/-- Input or made at an earlier stage. -/
def Available (s : Socket) (n : ℕ) : Prop :=
  s ∈ Ep.memList ∨ ∃ j ∈ nodes, stage j < n ∧ s ∈ outputs j

lemma stream_available {s : Stream} (hs : s ∈ streams)
    {n} (lo : s.start ≤ n) (hi : n ≤ last) :
    Available (s.slot n) (stageS s n) := by
  rcases lo.eq_or_lt with eq | lt
  · subst n
    rcases s with ((i | ⟨p, b⟩) | o)
    · exact .inl (Ep.memList_mem i)
    · refine .inr ⟨.inl (.detect p), mem_calc.mpr (mem_detect p), Nat.zero_lt_succ _, ?_⟩
      exact Multiset.mem_map.mpr ⟨b, mem_univ _, rfl⟩
    · refine .inr ⟨.inl (.collect o),
        mem_calc.mpr (mem_collect.mpr (stream_tail.mp hs)), ?_, Multiset.mem_singleton.mpr rfl⟩
      show last+2 < last+4
      omega
  · obtain _|n := n
    · omega
    have hn := steps.mpr ⟨Nat.le_of_lt_succ lt, hi⟩
    exact .inr ⟨.inl (.one s n), mem_calc.mpr ((mem_one ..).mpr ⟨hs, hn⟩),
      by cases s <;> exact Nat.lt_succ_self _, Multiset.mem_singleton.mpr rfl⟩

lemma available {t} (ht : t ∈ nodes) {s} (hs : s ∈ inputs t) :
    Available s (stage t) := by
  rcases t with ((_ | _ | _ | _) | (_ | _))
  case inl.detect =>
    exact (Multiset.notMem_zero _ hs).elim
  case inl.one =>
    rw [Multiset.mem_singleton.mp hs]
    obtain ⟨hx, hn⟩ := (mem_one ..).mp (mem_calc.mp ht)
    exact stream_available hx (steps.mp hn).1 (steps.mp hn).2.le
  case inl.fan i =>
    rw [Multiset.mem_singleton.mp hs]
    exact stream_available (stream_head i) (start_lt _).le le_rfl
  case inl.collect =>
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hs
    exact .inr ⟨.inr (.branch r), mem_cable.mpr (mem_branch.mpr (mem_to.mp (mem_val.mp hr)).1),
      Nat.lt_succ_self _, Multiset.mem_singleton.mpr rfl⟩
  case inr.branch r =>
    rw [Multiset.mem_singleton.mp hs]
    have hr : r ∈ fromIn r.src := mem_from.mpr ⟨mem_branch.mp (mem_cable.mp ht), rfl⟩
    exact .inr ⟨.inl (.fan r.src), mem_calc.mpr (mem_fan _), Nat.lt_succ_self _,
      Multiset.mem_map.mpr ⟨r, mem_val.mpr hr, rfl⟩⟩
  case inr.restore =>
    rw [Multiset.mem_singleton.mp hs]
    exact stream_available (stream_tail.mpr (mem_restore.mp (mem_cable.mp ht))) (start_lt _).le le_rfl

end

/-- Single-block depth allowance. -/
def depth : ℕ := Token.depth + 1

def time (t : Node) : ℕ := stage t * depth

theorem stage_total [Ladder] :
    (last + last + 1) * depth ≤ Ep.packageDepth := by
  unfold last Ep.resetCount depth
  price

theorem join_plan [Cur] [Ladder] :
    JoinPlan Ep.busRoot Ep.memList (Ep.memList + Ep.driveList)
      Ep.packageDepth nodes inputs outputs (fun _ => depth) join time where
  hin := sum_in.trans sum_partition
  hout := by rw [sum_out, sum_partition, add_assoc]
  nodup := fresh_join.1
  slots s h := (fresh_join.2 s h).1
  end_le t ht := by
    rw [time, ← Nat.succ_mul]
    exact (Nat.mul_le_mul_right depth (Nat.succ_le_succ (stage_le ht))).trans stage_total
  feed t ht s hs := by
    rcases available ht hs with h | ⟨j, hj, lt, mem⟩
    · exact .inl h
    · have le : time j + depth ≤ time t := by
        rw [time, time, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right depth lt
      have pos : 0 < depth := by unfold depth; omega
      exact .inr (.inr ⟨j, hj, by omega, le, mem⟩)

/-! ## Sockets at computing nodes

The row keys of a computing gate include one address per row (an encoded
route key at fan/collect). Ports are shared as desired, with tokens
never shared, and gate links/feed realize exactly the connections of
the plan. We compute the gate's interfaces as multisets, output first.
-/

public lemma decode (r : Route) : Route.ofKey r.key = r := by
  simp [Route.key, Route.ofKey]

public lemma key_inj : Function.Injective Route.key :=
  Function.LeftInverse.injective decode

omit [Epoch] in
public lemma pair_keys : StarGate.pair.keys = univ.image Soft.key := by decide

omit [Epoch] in
public lemma single_key : ([] : Addr) ∈ single.keys := mem_singleton_self _

section
variable [Cur]

omit [Cur] in
public lemma pair_give (p : Probe) (b : Bool) :
    (Calc.detect p).give (StarGate.pair.out (Soft.key b)) =
      (Stream.head (.inr (p, b))).slot 1 := by
  cases b <;> rfl

public lemma fan_give (i : In) (r : Route) :
    (Calc.fan i).give ((Calc.fan i).shape.out r.key) = r.send := by
  change (Route.ofKey r.key).send = _
  rw [decode]

lemma no_print {c : Calc} {a} : ¬c.gate.Printing a := by
  rintro ⟨_, _, e⟩
  cases e

public lemma links (c : Calc) : c.gate.links = c.shape.outs :=
  filter_true_of_mem (s := c.gate.outs) (fun _ _ => rfl)

lemma single_links (s : Stream) (n) : (Calc.one s n).gate.links = {[]} := by
  rw [links]
  change single.outs = {[]}
  decide

public lemma collect_links {o} (ho : o ∈ targets) :
    (Calc.collect o).gate.links = {[]} := by
  rw [links]
  exact image_const ((to_nonempty ho).image Route.key) []

/-- Output of the gate. -/
lemma give {c : Calc} (hc : c ∈ calcs) : c.gate.give = c.outputs := by
  rw [Gate.give, ← sum_singletons]
  change (∑ a ∈ c.gate.links, ({c.give a} : Multiset Socket)) = _
  cases c with
  | detect p =>
    rw [Calc.outputs, ← sum_singletons, links, Calc.shape, StarGate.outs, pair_keys,
      sum_image (StarGate.pair.out_inj (by decide)).injOn,
      sum_image (show Function.Injective Soft.key from by decide).injOn]
    simp only [pair_give]
  | one s n =>
    rw [single_links, sum_singleton]
    rfl
  | fan i =>
    have inj := (Calc.fan i).shape.out_inj (fun h => by cases h)
    have keys : (Calc.fan i).shape.keys = (fromIn i).image Route.key := rfl
    rw [Calc.outputs, ← sum_singletons, links, StarGate.outs, keys,
      sum_image inj.injOn, sum_image key_inj.injOn]
    simp only [fan_give]
  | collect o =>
    rw [collect_links (mem_collect.mp hc), sum_singleton]
    rfl

public lemma one_feed (s : Stream) (n) (j) :
    (Calc.one s n).feed (single.leaf [] j) =
      if j = 2 then some (s.slot n) else none := by
  rw [Calc.feed]
  simp only [(single.leaf_inj _).eq_iff]

public lemma fan_feed (i : In) (k) (j) :
    (Calc.fan i).feed ((Calc.fan i).shape.leaf k j) =
      if j = 0 then some ((Stream.head i).slot last) else none := by
  have iff : (Calc.fan i).shape.leaf k j = [] ↔ j = 0 :=
    ((Calc.fan i).shape.leaf_inj k).eq_iff (b := 0)
  rw [Calc.feed]
  simp only [iff]

public lemma collect_feed (o : Out) (r : Route) (j) :
    (Calc.collect o).feed ((Calc.collect o).shape.leaf r.key j) =
      if j = r.signal then some r.drain else none := by
  have tail : ((Calc.collect o).shape.leaf r.key j).tail = r.key := rfl
  rw [Calc.feed]
  simp only [tail, decode, ((Calc.collect o).shape.leaf_inj _).eq_iff]

public lemma token_mem {c : Calc} {a} :
    a ∈ c.tokens ↔ a ∈ c.shape.ins ∧ c.feed a = none :=
  mem_filter

/-- Recover the row key from any (unshared) token leaf. -/
public lemma leaf_tail {c : Calc} {k j} (hf : c.feed (c.shape.leaf k j) = none) :
    (c.shape.leaf k j).tail = k := by
  by_cases hub : c.shape.share = some (some j)
  · rw [show c.shape.leaf k j = [] from c.shape.port_hub.mpr hub] at hf
    cases c with
    | fan => cases hf
    | _ => cases hub
  rw [StarGate.leaf, ite_eq_right hub]
  rfl

lemma use_some {c : Calc} {a s} (h : c.feed a = some s) : c.gate.consumes a = s :=
  congrArg (·.getD (c.token a).out) h

public lemma use_token {c : Calc} {a} (h : c.feed a = none) :
    c.gate.consumes a = (c.token a).out :=
  congrArg (·.getD (c.token a).out) h

public lemma use_one (s : Stream) (n) : (Calc.one s n).gate.consumes (single.leaf [] 2) = s.slot n :=
  use_some (by rw [one_feed, ite_eq_left rfl])

public lemma use_fan (i : In) : (Calc.fan i).gate.consumes [] = (Stream.head i).slot last := rfl

public lemma use_collect (o : Out) (r : Route) :
    (Calc.collect o).gate.consumes ((Calc.collect o).shape.leaf r.key r.signal) = r.drain :=
  use_some (by rw [collect_feed, ite_eq_left rfl])

/-- The non-token leaves. -/
def signals (c : Calc) := c.shape.ins.filter (c.feed · ≠ none)

theorem single_signal (c : Calc) {a} (ha : a ∈ c.shape.ins) (s : Socket)
    (e : ∀ b, c.feed b = (if b = a then some s else none)) :
    signals c = {a} := by simp [signals, e, filter_eq', ha]

theorem signal_use (c : Calc) :
    (∑ a ∈ signals c, ({c.gate.consumes a} : Multiset Socket)) = c.inputs := by
  cases c with
  | detect p =>
    have emp : signals (.detect p) = ∅ := by simp [signals, Calc.feed]
    rw [emp, sum_empty]
    rfl
  | one s n =>
    have h : single.leaf [] 2 ∈ (Calc.one s n).shape.ins := single.leaf_mem single_key 2
    rw [single_signal _ h (s.slot n) (fun _ => rfl), sum_singleton, use_one]
    rfl
  | fan i =>
    obtain ⟨r, hr⟩ := from_nonempty i
    have h : [] ∈ (Calc.fan i).shape.ins :=
      (Calc.fan i).shape.leaf_mem (mem_image_of_mem Route.key hr) 0
    rw [single_signal _ h ((Stream.head i).slot last) (fun _ => rfl), sum_singleton, use_fan]
    rfl
  | collect o =>
    rw [Calc.inputs, ← sum_singletons]
    symm
    -- Reindex by incoming routes; the signal leg depends on the route.
    refine sum_nbij (fun r => (Calc.collect o).shape.leaf r.key r.signal) ?_ ?_ ?_ ?_
    · intro r hr
      refine mem_filter.mpr ⟨(Calc.collect o).shape.leaf_mem (mem_image_of_mem _ hr) _, ?_⟩
      rw [collect_feed, ite_eq_left rfl]
      nofun
    · intro r _ r' _ e
      exact key_inj (congrArg List.tail e)
    · intro a ha
      obtain ⟨ha, h⟩ := mem_filter.mp ha
      obtain ⟨k, hk, j, rfl⟩ := (Calc.collect o).shape.mem_ins.mp ha
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
      have : j = r.signal := by simpa [collect_feed] using h
      exact ⟨r, hr, by rw [this]⟩
    · intro r _
      rw [use_collect]

/-- Ties at token supplies. -/
def loads (c : Calc) : Multiset Socket :=
  ∑ a ∈ c.tokens, ({(c.token a).out} : Multiset Socket)

/-- Input of the gate. -/
lemma take (c : Calc) : c.gate.take = loads c + c.inputs := by
  rw [Gate.take, ← sum_singletons, ← signal_use]
  rw [← sum_filter_add_sum_filter_not _ (c.feed · = none)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) rfl
  intro a ha
  rw [use_token (mem_filter.mp ha).2]

lemma fresh_loads (c : Calc) : FreshWires c.root (loads c) := by
  rw [loads, sum_singletons c.tokens (fun a => (c.token a).out)]
  exact FreshWires.mapped _ _ (fun _ _ => ⟨rfl, rfl⟩)

end

/-! ## Pricing and timing

Each signal has a level n and price `priceAt n`; at a computing node
the level increments. Detector output starts at 1. After a cable:
level zero again, using a fraction of the delay budget to restore
price by pumps. Exact gain at computing rows (0 or χ/2) by choice of
token price. Also verify the zone and weak-leg disciplines. -/

lemma price_zero : priceAt 0 = wBus := by simp [priceAt]

lemma price_next (n : ℕ) : priceAt (n+1) = priceAt n + 2*wBus := by
  rw [priceAt, priceAt, Nat.cast_add, Nat.cast_one]
  ring

lemma level_le (s : Stream) (n : ℕ) (hn : s.start ≤ n) : s.level n ≤ n := by
  have h : s.first ≤ s.start := by
    rcases s with ((_ | _) | _) <;> simp [Stream.first, Stream.start]
  unfold Stream.level
  omega

open Ep (DB delay)

/-- Rounding margins, in macro delay. -/
public structure Clock [Cur] : Prop where
  unit : delay 1 ≤ 1
  beat : Ep.b ≤ delay beatShift ∧ delay beatShift ≤ Ep.b + 1
  batch : DB ≤ delay B ∧ delay B ≤ DB + 1

lemma clock : Ev Clock := by
  have small : Ev (delay.quantum ≤ 1) := delay.cv.ev (ge_mem_nhds zero_lt_one)
  evt [small]
  have bounds (b : ℝ) : let n := ⌈b * Real.log K.val / Ep.Δ⌉
      b ≤ delay n ∧ delay n ≤ b + 1 :=
    ⟨(delay.rounded b).1, (delay.rounded b).2.le.trans (add_le_add le_rfl small)⟩
  refine ⟨?_, bounds _, by rw [Ep.B_eq]; exact bounds _⟩
  simpa only [delay.eq_mul, Int.cast_one, one_mul]

/-- All principal connections, including token outputs (not pump teeth).
Exact zone and weak status unconditionally; price bounds given ladder
and macro delay margins. -/
public structure Bid [Cur] (s : Socket) : Prop where
  zone : s.zone = .bus
  weak : s.strong = false
  bounds [Ladder] : Clock → Zone.bus.floor ≤ s.price ∧ s.price ≤ DB / 1000000

/-- A signal socket, at an exact level. Cuts are confined to level zero. -/
structure AtLevel (s : Socket) (n : ℕ) : Prop where
  zone : s.zone = .bus
  weak : s.strong = false
  price : s.price = priceAt n
  uncut : 0 < n → s.cut = false
  limit : n ≤ last + 1

lemma slot {s : Stream} {n} (lo : s.start ≤ n) (hi : n ≤ last) :
    AtLevel (s.slot n) (s.level n) := by
  rcases wiring (.chain s n) with h | h
  · rw [Stream.slot, h]
    exact ⟨rfl, rfl, rfl, fun _ => rfl, ((level_le s n lo).trans hi).trans (Nat.le_succ _)⟩
  · obtain ⟨i, -, e⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Wire.chain.inj e
    exact ⟨rfl, rfl, price_zero.symm, nofun, Nat.zero_le _⟩

lemma send (r : Route) : AtLevel r.send ((Stream.head r.src).level last + 1) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, Nat.succ_le_succ (level_le _ _ (start_lt _).le)⟩

lemma drain (r : Route) : AtLevel r.drain 0 :=
  ⟨rfl, rfl, rfl, nofun, Nat.zero_le _⟩

lemma sink_zero (o : Out) : AtLevel (sink o) 0 := by
  cases o <;> exact ⟨rfl, rfl, price_zero.symm, nofun, Nat.zero_le _⟩

section
variable [Ladder]

theorem floor_b : Ep.b ≤ Zone.bus.floor := by
  rw [Zone.floor]; price

variable [Cur]

lemma Bid.accept (t : Clock) {s} (h : Bid s) : s.Accept .bus where
  allowed := by rw [h.zone]; exact Or.inl rfl
  bank := nofun
  local_cut _ := h.zone
  floor _ := (h.bounds t).1

lemma Bid.emit (t : Clock) {s} (h : Bid s) : s.Emit .bus where
  zone := h.zone
  cut _ := Or.inr rfl
  strong := by rw [h.weak]; nofun
  lower := floor_b.trans (h.bounds t).1
  upper := (h.bounds t).2.trans (by price)
  floor _ := (h.bounds t).1

end

section
variable [Cur]

lemma AtLevel.bid {s : Socket} {n} (h : AtLevel s n) : Bid s := by
  refine ⟨h.zone, h.weak, ?_⟩
  intro _ _
  have mono : Monotone priceAt := monotone_nat_of_le_succ fun k => by
    rw [price_next]; exact le_add_of_nonneg_right (by price)
  rw [h.price]
  constructor
  · refine le_trans ?_ (mono (Nat.zero_le _))
    rw [price_zero, Zone.floor]
    price
  · refine le_trans (mono h.limit) ?_
    unfold priceAt last Ep.resetCount
    price

end

lemma cable_levels (k : Cable) : ∃ n, AtLevel k.input n ∧ AtLevel k.output 0 := by
  cases k with
  | branch r => exact ⟨_, send r, drain r⟩
  | restore o => exact ⟨_, slot (start_lt _).le le_rfl, sink_zero o⟩

public lemma cable_zones (k : Cable) : k.input.zone = .bus ∧ k.output.zone = .bus :=
  let ⟨_, i, o⟩ := cable_levels k
  ⟨i.zone, o.zone⟩

section
variable [Cur]

lemma cable_bid (k : Cable) : Bid k.input ∧ Bid k.output :=
  let ⟨_, i, o⟩ := cable_levels k
  ⟨i.bid, o.bid⟩

variable [Ladder]

lemma restore_delay (t : Clock) :
    DB / 200 ≤ delay restoreTicks ∧ delay restoreTicks ≤ DB / 50 := by
  have m := delay.strictMono.monotone (show 100 * restoreTicks ≤ B by unfold restoreTicks; omega)
  have n := delay.strictMono.monotone (show B ≤ 100 * (restoreTicks + 1) by unfold restoreTicks; omega)
  rw [delay.mul] at m n
  rw [delay.add] at n
  price [t.unit, t.batch]

lemma beats_delay (t : Clock) (n : ℤ) (hn : 0 ≤ n) (hi : n ≤ last) :
    0 ≤ delay (n * beatShift) ∧ delay (n * beatShift) ≤ DB / 100 := by
  have hp : 0 ≤ delay beatShift := by price [t.beat.1]
  rw [delay.mul]
  refine ⟨mul_nonneg (by exact_mod_cast hn) hp, ?_⟩
  have hh : (n : ℝ) ≤ last := by exact_mod_cast hi
  refine le_trans (mul_le_mul hh t.beat.2 hp (Nat.cast_nonneg _)) ?_
  unfold last Ep.resetCount
  price only

lemma lag_delay (t : Clock) {d : ℤ} (h : Lag d) :
    DB / 5 ≤ delay d ∧ delay d ≤ 30 * DB := by
  have lo := delay.strictMono.monotone h.1
  have hi := delay.strictMono.monotone h.2
  rw [delay.mul] at lo hi
  price [t.batch]

/-- Enough ticks on every cable (including every branch, by lag range). -/
lemma cable_delay (t : Clock) {k} (hk : k ∈ cables) :
    DB / 200 ≤ delay k.ticks ∧ delay k.ticks ≤ 30 * DB := by
  cases k with
  | branch r =>
    have i : 0 ≤ delay (inputLag r.src) ∧ delay (inputLag r.src) ≤ DB / 100 :=
      beats_delay t _ (Int.natCast_nonneg _) (by
        exact_mod_cast level_le _ last (start_lt _).le)
    have o : 0 ≤ delay outputLag ∧ delay outputLag ≤ DB / 20 := by
      rw [outputLag, delay.add]
      price only [restore_delay t,
        beats_delay t (1 + 4 * Ep.resetCount) (by omega) (by unfold last; omega)]
    rw [Cable.ticks, Route.ticks, delay.sub, delay.sub, delay.sub]
    price [lag_delay t ((mem_routes r).mp (mem_branch.mp hk)).2, t.beat]
  | restore o =>
    rw [Cable.ticks]
    price [restore_delay t]

lemma cable_timing (t : Clock) {k} (hk : k ∈ cables) : k.line.Timing := by
  obtain ⟨i, o⟩ := cable_bid k
  obtain ⟨lo, hi⟩ := cable_delay t hk
  have diff : |k.input.price - k.output.price| ≤ DB / 1000000 :=
    abs_sub_le_iff.mpr (by price only [(i.emit t).lower, (o.emit t).lower, i.bounds t, o.bounds t])
  exact ⟨show 500 * (_ + |k.input.price - k.output.price|) ≤ delay k.ticks by
    price only [lo, diff], hi.trans (by price only)⟩

lemma cable_ends (t : Clock) (k : Cable) : Relay.Ends k.input k.output 0 := by
  obtain ⟨i, o⟩ := cable_bid k
  refine ⟨?_, i.weak, (i.emit t).upper, ?_, ?_, ?_⟩
  · rw [o.zone]; exact i.accept t
  · rw [o.zone]; nofun
  · rw [o.zone]; exact o.emit t
  · rw [abs_zero]; price

end

section

variable [Cur]

lemma token_bid (c : Calc) (a : Addr) : Bid (c.token a).out := by
  refine ⟨rfl, rfl, ?_⟩
  intro _ t
  change Zone.bus.floor ≤ c.tokenPrice ∧ c.tokenPrice ≤ _
  rw [Zone.floor, Calc.tokenPrice]
  split <;> split <;> price only [t.beat]

/-- Socket bids and exact gain exponent at one computing row. -/
public structure RowBid (c : Calc) (k : Addr) : Prop where
  leaf : ∀ j, Bid (c.gate.consumes (c.shape.leaf k j))
  out : Bid (c.give (c.shape.out k))
  uncut : (c.give (c.shape.out k)).cut = false
  gain : c.gate.gainExp k = if c.screen then χ/2 else 0

theorem row_prices (c : Calc) (k : Addr) :
    c.gate.rowInputs k = ∑ j : Fin 3, (c.gate.consumes (c.shape.leaf k j)).price :=
  rfl

theorem gain_exp (c : Calc) (k : Addr) :
    c.gate.gainExp k =
      1 - Ep.a + (c.give (c.shape.out k)).price + delay beatShift - c.gate.rowInputs k := rfl

omit [Cur] [Epoch] in
theorem three_sum (i : Fin 3) (x y : ℝ) :
    (∑ j : Fin 3, if j = i then x else y) = x + 2*y := by
  rw [sum_ite, filter_eq']
  simp [filter_ne', card_erase_of_mem]

theorem signal_bid {c : Calc} {k : Addr} (i : Fin 3) {s : Socket}
    (no : c.sensor = false)
    (leaf : ∀ j, c.feed (c.shape.leaf k j) = if j = i then some s else none)
    {n} (hs : AtLevel s n) (hd : AtLevel (c.give (c.shape.out k)) (n+1)) :
    RowBid c k := by
  have inputs (j) : let x := c.gate.consumes (c.shape.leaf k j)
      Bid x ∧ x.price = if j = i then priceAt n else c.tokenPrice := by
    dsimp only
    split
    · next h =>
      rw [use_some ((leaf j).trans (ite_eq_left h))]
      exact ⟨hs.bid, hs.price⟩
    · next h =>
      rw [use_token ((leaf j).trans (ite_eq_right h))]
      exact ⟨token_bid _ _, rfl⟩
  refine ⟨fun j => (inputs j).1, hd.bid, hd.uncut (Nat.zero_lt_succ _), ?_⟩
  rw [gain_exp, hd.price, price_next, row_prices,
    sum_congr rfl (fun j _ => (inputs j).2), three_sum,
    Calc.tokenPrice, ite_eq_right (Bool.eq_false_iff.mp no)]
  ring

theorem pair_bid (p : Probe) (b : Bool) :
    RowBid (.detect p) (Soft.key b) := by
  let c := Calc.detect p
  let s := Stream.head (.inr (p, b))
  have hd : AtLevel (c.give (c.shape.out (Soft.key b))) (0+1) := by
    rw [show c.shape = StarGate.pair from rfl, pair_give p b]
    exact slot le_rfl (start_lt s).le
  refine ⟨fun j => token_bid _ _, hd.bid, hd.uncut Nat.zero_lt_one, ?_⟩
  have total : c.gate.rowInputs (Soft.key b) = 3*c.tokenPrice := by
    rw [row_prices]
    change (∑ _j : Fin 3, c.tokenPrice) = _
    simp
  rw [gain_exp, hd.price, total, price_next, price_zero, Calc.tokenPrice,
    ite_eq_left (show c.sensor = true by rfl)]
  ring

public lemma row_bid {c : Calc} (hc : c ∈ calcs) {k : Addr}
    (hk : k ∈ c.shape.keys) : RowBid c k := by
  cases c with
  | detect p =>
    rw [Calc.shape, pair_keys] at hk
    obtain ⟨b, -, rfl⟩ := mem_image.mp hk
    exact pair_bid p b
  | one s n =>
    obtain rfl : k = [] := mem_singleton.mp hk
    obtain ⟨lo, hi⟩ := steps.mp ((mem_one ..).mp hc).2
    refine signal_bid 2 rfl (one_feed s n) (slot lo hi.le) ?_
    have lvl : s.level (n+1) = s.level n + 1 := by unfold Stream.level; omega
    rw [← lvl]
    exact slot (Nat.le.step lo) hi
  | fan i =>
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
    obtain rfl := (mem_from.mp hr).2
    refine signal_bid 0 rfl (fan_feed _ _) (slot (start_lt _).le le_rfl) ?_
    rw [fan_give]
    exact send r
  | collect o =>
    obtain ⟨r, -, rfl⟩ := mem_image.mp hk
    exact signal_bid r.signal rfl (collect_feed o r) (drain r)
      (slot le_rfl (start_lt (.tail o)).le)

public lemma input_bid {c : Calc} (hc : c ∈ calcs) {a} (ha : a ∈ c.gate.ins) :
    Bid (c.gate.consumes a) := by
  obtain ⟨_, hk, j, rfl⟩ := c.shape.mem_ins.mp ha
  exact (row_bid hc hk).leaf j

public lemma link_bid {c : Calc} (hc : c ∈ calcs) {a} (ha : a ∈ c.gate.links) :
    Bid (c.gate.sends a) ∧ (c.gate.sends a).cut = false := by
  rw [links] at ha
  obtain ⟨_, hk, rfl⟩ := c.shape.mem_outs.mp ha
  exact ⟨(row_bid hc hk).out, (row_bid hc hk).uncut⟩

lemma discipline [Ladder] (t : Clock) {c : Calc} (hc : c ∈ calcs) : c.gate.Discipline where
  input _ h := (input_bid hc h).accept t
  output _ h := (link_bid hc h).1.emit t
  detect _ := rfl
  detector_weak _ _ h := (input_bid hc h).weak
  prints _ i h := (no_print ⟨i, h⟩).elim
  print_unique _ _ h := (no_print h).elim
  printer_weak _ h := (no_print h).elim
  pump _ _ ha h := by rw [(input_bid hc ha).weak] at h; cases h
  row_weak _ _ h := ⟨(0 : Fin 3), ((row_bid hc h).leaf 0).weak⟩
  delay _ _ := show 1 ≤ delay beatShift ∧ delay beatShift ≤ 2.05 * Ep.b by price only [t.beat]
  price := by
    rintro k hk _ _ rfl
    have gain := (row_bid hc hk).gain
    unfold Gate.gainExp at gain
    split at gain <;> price only [gain]

end

/-! ## Size estimates

Cardinalities for node counts, route fibers and local port sets
are uniformly subpower by construction.
-/

section

omit [Epoch]

theorem sm_mono {m n : ℋ ℕ} (h : Small n) (le : Ev (m ≤ n)) : Small m := by
  refine Scale.Bd.mono_left h ?_
  evt [le]
  simpa using le

theorem sm_add {m n : ℋ ℕ} (h : Small m) (k : Small n) : Small (m+n) :=
  (Scale.Bd.add h k).congr (Ev.all (Nat.cast_add ..).symm)

theorem sm_mul {m n : ℋ ℕ} (h : Small m) (k : Small n) : Small (m*n) :=
  ((Scale.Bd.mul h k).mono (zero_add _).le).congr (Ev.all (Nat.cast_mul ..).symm)

end

theorem targets_small : Small targets.card := by
  simp only [targets, card_disjSum]
  exact sm_add (Small.const _) Ep.drives_bd

theorem delays_small : Small delays.card := by
  have h : Small B.toNat := Ep.B_mag.1.congr (by
    evt []
    exact_mod_cast (Int.toNat_of_nonneg Ep.B_pos.le).symm)
  refine sm_mono (sm_mul (Small.const 21) h) ?_
  evt []
  rw [delays, Int.card_Icc]
  have := Ep.B_pos
  omega

public lemma routes_small : Small routes.card := by
  unfold routes
  refine sm_mono ?_ (Ev.all card_image_le)
  simp only [card_product]
  exact sm_mul (Small.const _) (sm_mul targets_small (sm_mul delays_small (Small.const _)))

theorem streams_small : Small streams.card := by
  simp_rw [card_eq_sum_ones, sum_streams, ← card_eq_sum_ones]
  exact sm_add (Small.const _) targets_small

lemma nodes_small : Small nodes.card := by
  simp_rw [card_eq_sum_ones, sum_nodes, ← card_eq_sum_ones]
  refine sm_add (sm_add (sm_add (sm_add ?_ (Small.const _)) (Small.const _)) targets_small)
    (sm_add routes_small targets_small)
  refine Small.sum streams_small fun s _ => sm_mono (Small.const last) ?_
  evt []
  rw [Stream.steps, Nat.card_Ico]
  exact Nat.sub_le ..

theorem key_le [Cur] (c : Calc) : c.shape.keys.card ≤ 2 + routes.card := by
  cases c with
  | detect _ =>
    have two : StarGate.pair.keys.card = 2 := by decide
    rw [Calc.shape, two]; omega
  | one _ _ =>
    have one : single.keys.card = 1 := by decide
    rw [Calc.shape, one]; omega
  | fan _ | collect _ =>
    exact le_trans (card_image_le.trans (card_le_card (filter_subset ..))) (Nat.le_add_left ..)

lemma keys_small (c : ℋ Calc) : Small c.shape.keys.card :=
  sm_mono (sm_add (Small.const 2) routes_small) (Ev.all (key_le _))

lemma ports_small (c : ℋ Calc) : Small c.gate.ports.card :=
  sm_mono (sm_mul (keys_small c) (Small.const 4)) (Ev.all c.shape.card_union_bound)

lemma tokens_small (c : ℋ Calc) : Small c.tokens.card :=
  sm_mono (sm_mul (keys_small c) (Small.const 3)) (Ev.all
    ((card_le_card (filter_subset ..)).trans c.shape.card_ins))

/-! ## Kinematics

Computing nodes besides detectors use small perturbations of one
collision, realized by the star duplication factory `clear_copies`.
The detector model instead comes from `Soft.exists_pair`.
-/

omit [Epoch] in
public lemma detector_ok : detectorOK detectorLabel :=
  Classical.epsilon_spec (p := detectorOK) Soft.exists_pair

lemma detector_shape [Cur] {c : Calc} (h : c.sensor) :
    c.shape = StarGate.pair ∧ c.label = detectorLabel := by
  constructor
  · cases c with
    | detect => rfl
    | _ => cases h
  · rw [Calc.label, ite_eq_left h]

omit [Epoch] in
lemma tol_pos : Ev (0 < (Real.log K.val)⁻¹) :=
  Ev.all (inv_pos.mpr (Real.log_pos K.one_lt))

omit [Epoch] in
lemma tol_lo : K.Lo 0 ((Real.log K.val)⁻¹) := by
  simpa using K.log_mag.inv.2

lemma clear_gate (c : ℋ Calc) :
    Clear K c.shape.recipe c.shape.ins c.shape.outs c.label := by
  by_cases h : Ev (c.sensor = true)
  · apply (detector_ok.2 K).congr
    all_goals
      evt [h]
      simp only [(detector_shape h).1, (detector_shape h).2]
  · have nh := Ev.not_iff.mpr h
    have share : Ev (c.shape.share ≠ none) := by
      evt [nh]
      revert nh; cases c with
      | detect => intro h; exact (h rfl).elim
      | _ => intro; nofun
    exact (StarGate.clear_copies Relay.generic_model [] tol_pos tol_lo (keys_small c) share).congr
      (Ev.all rfl) (Ev.all rfl) (Ev.all rfl) (nh.mono fun h => by rw [Calc.label, ite_eq_right h])

section

omit [Epoch]

open Filter Topology

def dp : X 3 := ![0, 0, 1]

lemma pole_ne (l : Label) (h : Soft.pole ⬝ᵥ l.ray ≠ 0) : l.dir ≠ dp := by
  intro e
  apply h
  rw [Label.ray, e, dotProduct, Fin.sum_univ_four]
  simp [Soft.pole, dp, X.cons]

lemma ray_leg (c : Collision 3) (j : RayId 3) :
    ∃ i, (c.atLeg j).ray = Soft.rays c i := by
  cases j with
  | none => exact ⟨3, rfl⟩
  | some i =>
    refine ⟨i.castSucc, ?_⟩
    fin_cases i <;> rfl

open Far.StarGate (pair)

/-- All detector beams uniformly separated from north. -/
public lemma detector_space :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ pair.ins ∪ pair.outs, Gate.Pocket ![0, 0, 1] C (detectorLabel a) := by
  refine Gate.Pocket.at_direction dp _ _ (Ev.const_iff.mp (detector_ok.2 K).ok) ?_
  intro a ha
  apply pole_ne
  obtain ⟨k, hk, j, rfl⟩ := pair.mem_union_iff.mp ha
  rw [pair_keys] at hk
  obtain ⟨b, -, rfl⟩ := mem_image.mp hk
  rw [← pair.collision_atLeg detectorLabel]
  obtain ⟨i, e⟩ := ray_leg (pair.collision detectorLabel (Soft.key b)) j
  rw [e]
  exact detector_ok.1.1 b i

lemma model_space :
    ∃ C : ℝ, 0 < C ∧ ∃ d, len d = 1 ∧
      ∀ᶠ P in 𝓝 Relay.model, ∀ j, Gate.Pocket d C (P.atLeg j) := by
  obtain ⟨C, hC, d, hd, hp⟩ :=
    Gate.Pocket.around univ Relay.model.atLeg (fun i _ => Relay.generic_model.toOk.atLeg i)
  exact ⟨C, hC, d, hd, eventually_all.mpr fun j =>
    (Collision.continuous_atLeg j).continuousAt.eventually (hp j (mem_univ _))⟩

end

lemma gate_room (c : ℋ Calc) :
    ∃ C : ℝ, 0 < C ∧ Ev (∃ d, c.gate.Room C d) := by
  by_cases h : Ev (c.sensor = true)
  · obtain ⟨C, hC, hd⟩ := detector_space
    refine ⟨C, hC, ?_⟩
    evt [h]
    refine ⟨dp, Gate.Pocket.room (by simp [dp, len, Fin.sum_univ_three]) (fun _ => no_print) ?_⟩
    change ∀ a ∈ c.shape.ins ∪ c.shape.outs, Gate.Pocket dp C (c.label a)
    rw [(detector_shape h).1, (detector_shape h).2]
    exact hd
  · obtain ⟨C, hC, d, hd, hm⟩ := model_space
    obtain ⟨ε, hε, hm⟩ := Metric.eventually_nhds_iff.mp hm
    have small : Ev ((Real.log K.val)⁻¹ < ε) :=
      K.log_tendsto.inv_tendsto_atTop.eventually (gt_mem_nhds hε)
    refine ⟨C, hC, ?_⟩
    evt [Ev.not_iff.mpr h, tol_pos, small] with nh pos lt
    refine ⟨d, Gate.Pocket.room hd (fun _ => no_print) ?_⟩
    change ∀ a ∈ c.shape.ins ∪ c.shape.outs, Gate.Pocket d C (c.label a)
    intro a ha
    obtain ⟨k, hk, j, rfl⟩ := c.shape.mem_union_iff.mp ha
    rw [← c.shape.collision_atLeg c.label, Calc.label, ite_eq_right nh]
    exact hm (lt_of_le_of_lt (c.shape.dist_copies _ [] pos.le k hk) lt) j

omit [Epoch] in
/-- Inter-row transmissions making three consecutive broad steps
transverse, using the one-row model. -/
lemma broad_ok : broadTxOK broadTx := by
  let s : Finset Step := {broadStep}
  have hm : broadStep ∈ s := mem_singleton_self _
  have good : broadStep.Ok := by
    have h := Relay.generic_model.toOk
    exact ⟨h.leaf _, h.out, h.sep _⟩
  obtain ⟨U, V, hU, hV, d⟩ := exists_transv s (by simpa [s] using good)
  have rok := (Ev.const_iff.mp Relay.valid_basic.tx.ok).2.2
  apply Classical.epsilon_spec (p := broadTxOK)
  let u : Tx := ⟨U, 0, Relay.basic.tx.R⟩
  let v : Tx := ⟨V, 0, Relay.basic.tx.R⟩
  have hu : 0 < U.det := hU.2.symm ▸ zero_lt_one
  have hv : 0 < V.det := hV.2.symm ▸ zero_lt_one
  exact ⟨(u, v), ⟨hU.1, hu, rok⟩, ⟨hV.1, hv, rok⟩, rfl, rfl,
    d _ hm _ hm _ hm u v rfl rfl⟩

lemma tx_options (c : Calc) :
    c.tx = Relay.basic.tx ∨ c.tx = broadTx.1 ∨ c.tx = broadTx.2 := by
  cases c with
  | one =>
    rw [Calc.tx]; split
    · exact .inr (.inl rfl)
    split
    · exact .inr (.inr rfl)
    · exact .inl rfl
  | _ => exact .inl rfl

public lemma tx_good (c : ℋ Calc) : TxValid c.tx ∧ Ev (c.tx.d = 0) := by
  have aux (t : Tx) (ok : t.Ok) (center : t.d = 0) (h : Ev (c.tx = t)) :
      TxValid c.tx ∧ Ev (c.tx.d = 0) := by
    have v : TxValid t := ⟨Ev.all ok, K.const_bd _, K.const_bd _, K.const_bd _⟩
    exact ⟨v.congr (h.mono Eq.symm), by evt [h]; rwa [h]⟩
  have opts := Ev.all (tx_options c)
  rw [Ev.or_iff, Ev.or_iff] at opts
  rcases opts with h | h | h
  · exact aux _ (Ev.const_iff.mp Relay.valid_basic.tx.ok) rfl h
  · exact aux _ broad_ok.1 broad_ok.2.2.1 h
  · exact aux _ broad_ok.2.1 broad_ok.2.2.2.1 h

/-- Screen phase. -/
@[expose] public def pulse : ℋ Quad4 := .screen (X.cons 1 0) (K.val ^ χ)

lemma pulse_bd : K.Bd χ pulse :=
  Logic.screen_bd (K.const_bd _) Scale.Bd.zero

lemma collision_reg (c : ℋ Calc) (k : ℋ Addr) (hk : Ev (k ∈ c.shape.keys)) :
    Collision.Reg K (c.shape.collision c.label k) :=
  (clear_gate c).collision hk (Ev.all rfl)

lemma chirp_bd (c : ℋ Calc) (a : ℋ Addr) :
    K.Bd χ (c.chirp a) := by
  by_cases h : Ev (c.screen = true)
  · exact (StarGate.chirps_bd c.shape c.label (fun _ => pulse)
      (collision_reg c) (fun _ _ => pulse_bd) a).congr (by
        evt [h]; rw [Calc.chirp, ite_eq_left h]; rfl)
  · have nh := Ev.not_iff.mpr h
    exact Scale.Bd.zero.congr (by evt [nh]; rw [Calc.chirp, ite_eq_right nh]; rfl)

/-- Computing gate validity. -/
public lemma gate_valid [Ladder] (c : ℋ Calc) (hc : Ev (c ∈ calcs)) : GateValid c.gate where
  discipline := by evt [clock, hc] with t h; exact discipline t h
  clear := clear_gate c
  room := gate_room c
  ports := ports_small c
  keys := keys_small c
  chirp a _ := by
    obtain ⟨h1, h2, h3⟩ := (Chirp.bd_iff ..).mp (chirp_bd c a)
    exact ⟨h1, h2, h3⟩
  slow h := by
    obtain ⟨_, h⟩ := Filter.Eventually.exists h
    cases h
  tx _ _ := (tx_good c).1

public lemma mismatch_pulse {c : ℋ Calc} {k : ℋ Addr} (hk : Ev (k ∈ c.shape.keys))
    (h : Ev (c.screen = true)) :
    Ev (c.gate.mismatch k = pulse.eval) := by
  evt [hk, h, (clear_gate c).collisions_ok] with hk h ok
  change (c.shape.row k).mismatch c.label c.chirp = _
  rw [Calc.chirp, ite_eq_left h]
  exact c.shape.mismatch_chirps c.label (fun _ => pulse) hk ok

public lemma mismatch_flat {c : ℋ Calc} (k : ℋ Addr) (h : Ev (c.screen = false)) :
    Ev (c.gate.mismatch k = 0) := by
  evt [h]
  change (c.shape.row k).mismatch c.label c.chirp = _
  rw [Calc.chirp, ite_eq_right (Bool.eq_false_iff.mp h)]
  funext z
  simp [Row.mismatch]

/-! ## Triple filters and guard -/

@[expose] public def turn [Cur] (s : Stream) (n : ℕ) (b : Addr := []) : Turn :=
  ⟨(Calc.one s n).gate, single.leaf [] 2, b⟩

lemma model_one [Cur] (s : Stream) (n : ℕ) :
    single.collision (Calc.one s n).label [] = Relay.model :=
  single.copies_anchor Relay.model _ [] single_key

lemma step_one [Cur] (s : Stream) (n : ℕ) :
    (turn s n).step = broadStep := by
  rw [broadStep, ← model_one s n]
  rfl

lemma gap_one (s : ℋ Stream) (n : ℕ) (b : ℋ Addr) (hb : Ev (b = [])) :
    TurnGap (turn s n b) := by
  have fixed : Ev (∃ k, single.keys = {k} ∧
      single.collision (Calc.one s n).label k = Relay.model) :=
    Ev.all ⟨[], rfl, model_one s n⟩
  apply (StarGate.singleton (K := K) Relay.generic_model fixed).2
  · exact Ev.all (single.leaf_mem single_key 2)
  · evt [hb]; rw [hb]; exact single.out_mem single_key

public lemma turn_det (s : ℋ Stream) (n : ℕ) (hn : n % 4 = 1) :
    K.Lo 0 ((turn s n).triple (turn s (n+1)) (turn s (n+2))).det := by
  apply (K.const_mag broad_ok.2.2.2.2).2.congr
  evt []
  rw [Turn.triple, step_one, step_one, step_one]
  have h1 : (Calc.one s n).tx = broadTx.1 := by rw [Calc.tx, ite_eq_left hn]
  have h2 : (Calc.one s (n+1)).tx = broadTx.2 := by
    rw [Calc.tx, ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [← h1, ← h2]
  rfl

lemma block_le [Cur] {t} (ht : t ∈ nodes) : block t ≤ hardware :=
  single_le_sum (fun _ _ => bot_le) ht

public lemma gate_mem [Cur] {c : Calc} (hc : c ∈ calcs) : c.gate ∈ hardware :=
  Multiset.mem_of_le (block_le (mem_calc.mpr hc)) (Multiset.mem_add.mpr
    (Or.inr (Multiset.mem_singleton.mpr rfl)))

lemma ahead (i : ℋ Ep.FIndex) (n : ℕ) (hn : 4 ≤ n ∧ n < 8)
    {P : (ℋ Turn) → Prop}
    (h : ∀ b : ℋ Addr, Ev (b = []) → P (turn (.head (.inl i)) n b)) :
    Ahead hardware ((Stream.head (.inl i)).slot n) P := by
  let s : ℋ Stream := .head (.inl i)
  refine ⟨(Calc.one s n).gate, single.leaf [] 2, ?_, ?_⟩
  · evt []
    exact ⟨gate_mem ((mem_one ..).mpr ⟨stream_head _, steps.mpr
      ⟨hn.1, hn.2.trans_le last_ge⟩⟩),
      single.leaf_mem single_key 2, use_one _ _⟩
  · intro b hb
    exact h b (by evt [hb]; rwa [single_links, mem_singleton] at hb)

/-- Memory cuts guarded by the three broad steps after the first mask. -/
lemma guard_memory (i : ℋ Ep.FIndex) : Guard hardware (Ep.memSock i) := by
  apply Guard.after4
  apply ahead i 4 (by decide)
  intro b0 _
  unfold Ahead3
  apply ahead i 5 (by decide)
  intro b1 h1
  apply ahead i 6 (by decide)
  intro b2 h2
  apply ahead i 7 (by decide)
  intro b3 h3
  let s : ℋ Stream := .head (.inl i)
  refine ⟨Ev.all ⟨rfl, rfl, rfl⟩,
    gap_one s 5 _ h1, gap_one s 6 _ h2, gap_one s 7 _ h3, ?_⟩
  exact (turn_det s 5 (by decide)).congr (by
    evt [h1, h2, h3]
    rw [h1, h2, h3])

/-! ## Assembly -/

section

variable [Ladder]

public lemma token_valid (c : ℋ Calc) (a : ℋ Addr) : Token.Valid (c.token a) where
  zone := by evt []; rintro (h|h) <;> cases h
  weak := Ev.all rfl
  uncut := Ev.all rfl
  floor := clock.mono fun t => ((token_bid c a).bounds t).1
  upper := clock.mono fun t => ((token_bid c a).bounds t).2.trans (by price only)
  cfg _ := Relay.valid_basic
  amp _ := Ev.all one_ne_zero

public lemma cable_good (k : ℋ Cable) (hk : Ev (k ∈ cables)) : Relay.Good k.line where
  ends := clock.mono fun t => cable_ends t k
  timing := by evt [clock, hk] with t h; exact cable_timing t h
  cfg _ _ := Relay.valid_basic

end

/-- Detector completeness in a block. -/
def Marked [Cur] (l : Layout) : Prop :=
  ∀ g ∈ l, g.detect → ∃ p, mainAddr (.detect p) = g.addr

def Built (t : ℋ Node) : Prop :=
  Build .bus (region t) (inputs t) (outputs t) depth (block t) ∧ Ev (Marked (block t))

lemma built_eq {t u : ℋ Node} (e : Ev (t = u)) (h : Built t) : Built u :=
  ⟨h.1.of_change (by evt [e]; rw [e]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, rfl⟩),
    by evt [e, h.2] with e ht; rwa [← e]⟩

lemma marked_calc [Cur] (c : Calc)
    (quiet : ∀ a, ∀ g ∈ (c.token a).layout, g.detect = false) : Marked c.layout := by
  intro g hg hd
  rcases Multiset.mem_add.mp hg with h | h
  · obtain ⟨a, _, h⟩ := Multiset.mem_sum.mp h
    rw [quiet a g h] at hd
    cases hd
  · obtain rfl := Multiset.mem_singleton.mp h
    cases c with
    | detect p => exact ⟨p, rfl⟩
    | _ => cases hd

lemma calc_built [Ladder] (c : ℋ Calc) (hc : Ev (c ∈ calcs))
    (tp : ∀ a : ℋ Addr, Token.Pass (c.token a)) : Built (.inl c) := by
  have a : Build .bus (c.root.child false) 0 (loads c) Token.depth c.supplies :=
    (Build.par (inputs := fun _ => 0) (tokens_small c) (fun i _ => (tp i).build)).ports_congr
      (Ev.all sum_const_zero) (Ev.all rfl)
  have b : Build .bus (c.root.child true) (loads c + c.inputs) c.outputs 1 {c.gate} :=
    (Build.singleton (gate_valid c hc) (Ev.all rfl) (Ev.all (Addr.self_mem_tree _))).ports_congr
      (Ev.all (take c)) (hc.mono fun h => give h)
  constructor
  · exact (a.seq_all b (Ev.all (by intro; price)) (Ev.all (fresh_loads c))).ports_congr
      (Ev.all (zero_add _)) (Ev.all rfl)
  · have quiet : Ev (∀ a, ∀ g ∈ (c.token a).layout, g.detect = false) :=
      Ev.forall_iff.mpr fun a => (tp a).quiet.mono fun h g hg => (h g hg).1
    exact quiet.mono fun h => marked_calc c h

lemma cable_built [Ladder] (k : ℋ Cable) (hk : Ev (k ∈ cables)) :
    Built (.inr k) := by
  have rp := (cable_good k hk).pass
  have hz : Ev (k.line.output.zone = .bus) :=
    Ev.all (cable_zones k).2
  constructor
  · exact rp.build.of_change (by
      evt [hz]
      rw [hz]
      exact ⟨rfl, rfl, rfl, rfl, by unfold depth; price, rfl⟩)
  · refine Ev.forall_iff.mpr fun g => Ev.imp_iff.mpr fun hg => ?_
    evt [hg, rp.nonBank, (rp.build.gate g hg).discipline] with hg hop d
    intro hd
    have nb : g.zone ≠ .bank := by rw [d.detect hd]; nofun
    obtain ⟨_, _, e⟩ := hop g hg nb
    rw [e] at hd
    cases hd

omit [Epoch] in
lemma all_built :
    Usually (∀ t : ℋ Node, Ev (t ∈ nodes) → Built t) := by
  generic e =>
    have : Ladder := demand% ladder
    intro t ht
    simp only [nodes, mem_disjSum, Ev.or_iff, Ev.exists_iff, Ev.and_iff] at ht
    rcases ht with ⟨c, hc, eq⟩ | ⟨k, hk, eq⟩
    · exact built_eq eq (calc_built c hc (fun a => (demand% Token.pass) _ (token_valid c a)))
    · exact built_eq eq (cable_built k hk)

omit [Epoch] in
public theorem hardware_pass : Usually (Ep.BusPass hardware) := by
  generic e =>
    have : Ladder := demand% ladder
    have hb := demand% all_built
    exact ⟨Build.fold_plain (block := block) inputs outputs (fun _ => depth) join time nodes_small
      (fun t ht => (hb t ht).1) (Ev.all join_plan)
      (Ev.all (fun s h => (fresh_join.2 s h).2)), guard_memory⟩

omit [Epoch] in
public theorem marks : Usually <| Ev (∀ a : Addr,
    (∃ g ∈ hardware, g.addr = a ∧ g.detect) ↔
      a ∈ Set.range (fun p => mainAddr (.detect p))) := by
  generic e =>
    have hb := demand% all_built
    have hm : Ev (∀ t ∈ nodes, Marked (block t)) :=
      Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => (hb t ht).2
    evt [hm]
    intro a
    constructor
    · rintro ⟨g, hg, rfl, d⟩
      obtain ⟨t, ht, hg⟩ := Multiset.mem_sum.mp hg
      exact hm t ht g hg d
    · rintro ⟨p, rfl⟩
      exact ⟨_, gate_mem (mem_detect p), rfl, rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Static
