module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Static -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusRoutes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Static metadata for bus execution

Finer consequences of the layout checks, including
* information internal to the plan (`Cur`);
* inclusion of components in the assembled layout;
* validity across scales (of cables, beats, resets) under the ladder inequalities.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth.Bus

open Finset Far
open Static -- internal

/-! ## Exact wiring information -/

variable [Epoch]

/-- Which of the leaves is a signal input rather than a token. -/
@[expose] def Calc.sig : Calc → Addr → Option (Fin 3)
  | .detect .., _ => none
  | .one .., _ => some 2
  | .fan .., _ => some 0
  | .collect .., k => some (Route.ofKey k).signal

theorem Stream.start_le (s : Stream) : s.start ≤ 4 := /-impl-/
  (start_range s).2

theorem Route.decode (r : Route) : Route.ofKey r.key = r := /-impl-/
  Static.decode r

theorem Route.key_injective : Function.Injective Route.key := /-impl-/
  key_inj

theorem Cable.input_zone (k : Cable) : k.input.zone = .bus := /-impl-/
  (cable_zones k).1

theorem Cable.output_zone (k : Cable) : k.output.zone = .bus := /-impl-/
  (cable_zones k).2

section
variable [Cur]

/-- Unique-row output at this address. -/
structure OutputAt (c : Calc) (k : Addr) (s : Socket) : Prop where
  rows : c.gate.rowsFor (c.beat k).out = {k}
  output : (c.beat k).output = s

namespace Calc

-- begin internal

private lemma signal {c : Calc} {k} (hk : k ∈ c.shape.keys) (j : Fin 3) :
    c.feed (c.shape.leaf k j) = none ↔ some j ≠ c.sig k := by
  cases c with
  | detect => simp [Calc.feed, Calc.sig]
  | one s n =>
    obtain rfl : k = [] := mem_singleton.mp hk
    rw [Calc.shape, one_feed]
    simp [Calc.sig]
  | fan =>
    rw [fan_feed]
    simp [Calc.sig]
  | collect =>
    obtain ⟨r, -, rfl⟩ := mem_image.mp hk
    rw [collect_feed]
    simp [Calc.sig, decode]

private lemma outAt {c : Calc} {k s} (hk : k ∈ c.shape.keys)
    (uniq : ∀ i ∈ c.shape.keys, c.shape.out i = c.shape.out k → i = k)
    (give : c.give (c.shape.out k) = s) :
    OutputAt c k s := by
  refine ⟨?_, give⟩
  ext i
  rw [Gate.rowsFor, mem_filter, mem_singleton]
  exact ⟨fun h => uniq i h.1 h.2, by rintro rfl; exact ⟨hk, rfl⟩⟩

-- end internal

variable {c : Calc} {a k : Addr}

/-- Tokens supply the nonsignal leaves. These are never hubs;
can read the row key off the token address. -/
theorem token_leaf (hk : k ∈ c.shape.keys) {j : Fin 3} (hj : some j ≠ c.sig k) :
    (c.beat k).leaf j ∈ c.tokens ∧ ((c.beat k).leaf j).tail = k := /-impl-/ by
  have h := (signal hk j).mpr hj
  exact ⟨token_mem.mpr ⟨c.shape.leaf_mem hk _, h⟩, leaf_tail h⟩

theorem token_cover (ha : a ∈ c.tokens) :
    ∃ k ∈ c.shape.keys, ∃ j : Fin 3, some j ≠ c.sig k ∧ a = (c.beat k).leaf j := /-impl-/ by
  obtain ⟨ha, h⟩ := token_mem.mp ha
  obtain ⟨k, hk, j, rfl⟩ := c.shape.mem_ins.mp ha
  exact ⟨k, hk, j, (signal hk j).mp h, rfl⟩

theorem token_out (ha : a ∈ c.tokens) :
    (c.token a).out = c.gate.consumes a := /-impl-/
  (use_token (token_mem.mp ha).2).symm

/-- Computing gate inputs are bus sockets (including token outputs). -/
theorem input_zone (hc : c ∈ calcs) (ha : a ∈ c.gate.ins) :
    (c.gate.consumes a).zone = .bus := /-impl-/
  (input_bid hc ha).zone

/-- Computing gate outputs do not end at cuts. -/
theorem uncut (hc : c ∈ calcs) (ha : a ∈ c.gate.links) :
    (c.gate.sends a).cut = false := /-impl-/
  (link_bid hc ha).2

theorem detect_keys (p : Probe) :
    (detect p).shape.keys = univ.image Soft.key := /-impl-/
  pair_keys

theorem detect_key (p : Probe) (b : Bool) : Soft.key b ∈ (detect p).shape.keys := by
  rw [detect_keys]; exact mem_image_of_mem _ (mem_univ _)

theorem detect_output (p : Probe) (b : Bool) :
    OutputAt (.detect p) (Soft.key b) ((Stream.head (.inr (p, b))).slot 1) := /-impl-/
  outAt (detect_key p b) (fun _ _ e => StarGate.pair.out_inj (by decide) e) (pair_give p b)

theorem one_input (s : Stream) (n : ℕ) : ((one s n).beat []).input 2 = s.slot n := /-impl-/
  use_one s n

theorem one_output (s : Stream) (n : ℕ) :
    OutputAt (.one s n) [] (s.slot (n+1)) := /-impl-/
  outAt single_key (fun _ hi _ => mem_singleton.mp hi) rfl

theorem fan_input (i : In) (r : Route) :
    ((fan i).beat r.key).input 0 = (Stream.head i).slot last := /-impl-/
  use_fan _

theorem fan_output {i : In} {r : Route} (hr : r ∈ fromIn i) :
    OutputAt (.fan i) r.key r.send := /-impl-/
  outAt (mem_image_of_mem _ hr)
    (fun _ _ e => (fan i).shape.out_inj (fun h => by cases h) e) (fan_give ..)

theorem collect_rows (o : Out) :
    (collect o).gate.rowsFor [] = (toOut o).image Route.key :=
  filter_true_of_mem (fun _ _ => rfl)

theorem collect_link {o : Out} (ho : o ∈ targets) : [] ∈ (collect o).gate.links := /-impl-/ by
  rw [collect_links ho]; exact mem_singleton_self _

theorem collect_input (o : Out) (r : Route) :
    ((collect o).beat r.key).input r.signal = r.drain := /-impl-/
  use_collect o r

-- Every row of the collector has output port `[]`.

theorem collect_send (o : Out) :
    (collect o).gate.sends [] = (Stream.tail o).slot 4 := rfl

end Calc

theorem layout_eq : Ep.busLayout = hardware := /-impl-/ by rfl

end

/-! ## Component inclusions -/

section

theorem hardware_installed : Installed hardware := /-impl-/
  Ep.installed_bus

theorem cable_installed {k : ℋ Cable} (hk : Ev (k ∈ cables)) :
    Installed k.line.layout := /-impl-/
  Installed.item (L := block) hardware_installed (i := .inr k) (hk.mono mem_cable.mpr)

variable {c : ℋ Calc}

theorem calc_installed (hc : Ev (c ∈ calcs)) : Installed c.layout := /-impl-/
  Installed.item (L := block) hardware_installed (i := .inl c) (hc.mono mem_calc.mpr)

theorem supplies_installed (hc : Ev (c ∈ calcs)) : Installed c.supplies :=
  Installed.left (k := {c.gate}) (calc_installed hc)

theorem calc_gate (hc : Ev (c ∈ calcs)) : OnBoard c.gate :=
  (Installed.right (l := c.supplies) (calc_installed hc)).single

end

/-! ## Asymptotic properties -/

theorem routes_small : Small routes.card := /-impl-/
  Static.routes_small

theorem pred_step {s : ℋ Stream} {n : ℕ} (h : Ev (n ∈ s.steps)) :
    ∃ m, n = m + 1 := /-impl-/ by
  apply Nat.exists_eq_succ_of_ne_zero
  obtain ⟨_, hn⟩ := Filter.Eventually.exists h
  exact Nat.ne_of_gt ((start_range _).1.trans (steps.mp hn).1)

namespace Metadata

variable [Ladder]

theorem token {c : ℋ Calc} (hc : Ev (c ∈ calcs)) {a : ℋ Addr} (ha : Ev (a ∈ c.tokens)) :
    Token.Valid (c.token a) ∧ Installed (c.token a).layout := /-impl-/
  ⟨token_valid c a, Installed.item (supplies_installed hc) ha⟩

theorem cable {k : ℋ Cable} (hk : Ev (k ∈ cables)) : Relay.Good k.line := /-impl-/
  cable_good k hk

/-- Static hypotheses for the beat analysis at computing nodes of this hardware. -/
theorem beat {c : ℋ Calc} (hc : Ev (c ∈ calcs)) {k : ℋ Addr} (hk : Ev (k ∈ c.shape.keys))
    {sig : Option (Fin 3)} (hs : Ev (c.sig k = sig)) {b : Bool} (hb : Ev (c.screen = b)) :
    Beat.Good (c.beat k) sig b := /-impl-/
  { onBoard := calc_gate hc
    key := hk
    link := by
      change Ev (c.shape.out k ∈ c.gate.links)
      evt [hk]
      rw [links]
      exact c.shape.out_mem hk
    shift := Ev.all rfl
    center := (tx_good c).2
    gain := by
      evt [hc, hk, hb]
      rw [← hb]
      exact (row_bid hc hk).gain
    flat h := mismatch_flat k (hb.mono fun e => e.trans h)
    screened h :=
      ⟨(gate_valid c hc).screenOK, 0, 0, Scale.Bd.zero, mismatch_pulse hk (hb.mono fun e => e.trans h)⟩
    token i hi := by
      have ha : Ev ((c.beat k).leaf i ∈ c.tokens) := by
        evt [hk, hs]
        exact (Calc.token_leaf hk (hs.symm ▸ hi)).1
      exact ⟨(token hc ha).1, (token hc ha).2, ha.mono Calc.token_out⟩ }

-- begin internal

/-- Restrict along any stream. Positive indices use the corresponding
`Calc.one`; index zero is special in the detector head. -/
private lemma path {s : ℋ Stream} (hs : Ev (s ∈ streams))
    {lo hi} (hl : Ev (s.start ≤ lo)) (hu : hi ≤ last) :
    Reset.PathGood s.reset lo hi := by
  have range {n} (h : lo ≤ n ∧ n < hi) : Ev (n ∈ s.steps) :=
    hl.mono fun l => steps.mpr ⟨l.trans h.1, h.2.trans_le hu⟩
  constructor
  · intro n h
    obtain ⟨n, rfl⟩ := pred_step (range h)
    exact beat (k := []) ((hs.and (range h)).mono (mem_one ..).mpr)
      (Ev.all single_key) (Ev.all rfl) (Ev.all rfl)
  · intro n h
    obtain ⟨n, rfl⟩ := pred_step (range h)
    exact Ev.all ⟨Calc.one_input s (n+1), rfl⟩
  · intro n h
    obtain ⟨n, rfl⟩ := pred_step (range h)
    exact turn_det s (n+1)

-- end internal

/-- The reset on any installed stream. -/
theorem reset {s : ℋ Stream} (hs : Ev (s ∈ streams)) : Reset.Good s.reset := /-impl-/
  path hs (Ev.all s.start_le) le_rfl

-- begin internal

private lemma detectors : Ep.DetectorRecords where
  valid p b :=
    let hs : Ev (Stream.head (.inr (p, b)) ∈ streams) := Ev.all (stream_head _)
    { reset := reset hs
      first := path hs (Ev.all le_rfl) (le_trans (by decide) last_ge)
      detector := beat (Ev.all (mem_detect p)) (Ev.all (Calc.detect_key p b))
        (Ev.all rfl) (Ev.all rfl)
      step := Ev.all (Calc.detect_output p b).output }
  addr _ _ := Ev.all rfl
  pole _ := ⟨_, detector_ok.1, Ev.all (fun _ => rfl)⟩

-- end internal

end Metadata

end Fifth.Bus
end

namespace Ep

/-- Both sides at any probe have heads satisfying `HeadGood`
(including reset); the detector collisions have `Soft.Good` rays. -/
theorem detectorRecords : Usually DetectorRecords := /-impl-/
  ladder.mono fun _ => Fifth.Bus.Metadata.detectors

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
