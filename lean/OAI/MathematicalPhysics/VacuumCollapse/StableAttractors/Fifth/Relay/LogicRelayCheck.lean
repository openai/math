module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Planar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Build

-- internal

/-!
# Static validity for relay lines (Logic.1)

Given any valid request (`Good`), verify the relay layout
(`LinePass`, including the compositional circuit predicate `Build`).
Main result: `Good.pass`.

* A standard collision, also used in the DAC (`generic_model`),
  with a default valid configuration (`valid_basic`).
* Single hop: local gate checks and assembly with pump banks (`GoodHop.pass`).
* Choosing the number of hops (`size_line`): even a short admissible
  delay is large enough to fit hops of delay around `2.03 b` each;
  in addition, by admissibility the price increment per hop has to be
  small. Thus we can fix the intermediates as desired, even with
  rounding to the tick grid (`Line.timing_hop`); in particular,
  the required pump prices shown there are achievable.
* Line assembly: serial composition plan and results.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open scoped Price

open Ep (K)

/-! ## The model geometry -/

-- begin internal

theorem model_dt (i : Far.RayId 3) : dt ⬝ᵥ (model.atLeg i).ray = 1 := by
  have hf : (model.atLeg i).freq = 1 := Far.Planar.freq false i
  simp [dt, dotProduct, Fin.sum_univ_succ, Label.ray, X.cons, hf]

-- end internal

public theorem generic_model : model.Generic := /-impl-/
  Far.Planar.generic false

public theorem valid_basic : Valid basic := /-impl-/
  { fixed := ⟨model, generic_model, Ev.all rfl⟩
    τ := K.const_bd _
    positive j := Ev.all (show 0 < dt ⬝ᵥ (model.atLeg j).ray by rw [model_dt]; exact one_pos)
    gap j := (K.const_mag (show dt ⬝ᵥ (model.atLeg j).ray ≠ 0 by rw [model_dt]; exact one_ne_zero)).lo
    tx := by
      refine ⟨Ev.all ?_, K.const_bd _, K.const_bd _, K.const_bd _⟩
      simp [basic, Tx.Ok, Mat.IsRot]
    center := Ev.all rfl
    amp := ⟨1, Ev.all rfl⟩ }

/-! ## Hop check -/

-- begin internal

section
variable [Epoch] [Cur] (h : Hop)

theorem Hop.no_print (a : Addr) : ¬ h.gate.Printing a := by
  simp [Gate.Printing, Gate.Prints, Hop.emits]

theorem Hop.discipline [Ladder] (he : Ends h.input h.output h.extra)
    (hd : 2.02 * Ep.b ≤ Ep.delay h.ticks ∧ Ep.delay h.ticks ≤ 2.05 * Ep.b) :
    h.gate.Discipline where
  input a ha := by
    rcases (h.mem_ins a).mp ha with rfl | ⟨i, rfl⟩
    · exact he.input
    · rw [h.consumes_leg]
      exact ⟨trivial, fun _ => rfl, by simp [pump], by simp [pump]⟩
  output _ _ := he.output
  detect := by simp [Hop.detect]
  detector_weak := by simp [Hop.detect]
  prints a i ha := False.elim (h.no_print a ⟨i, ha⟩)
  print_unique a _ ha := False.elim (h.no_print a ha)
  printer_weak a ha := False.elim (h.no_print a ha)
  pump _ _ _ _ := rfl
  row_weak _ k hk := by
    rw [h.keys, Finset.mem_singleton] at hk; subst k
    rw [h.row_eq]
    exact ⟨(0 : Fin 3), he.weak⟩
  delay _ _ := ⟨le_trans (by price only) hd.1, hd.2⟩
  price k hk a _ _ := by
    rw [h.keys, Finset.mem_singleton] at hk; subst k
    have hg := h.gainExp
    simp only [Gate.gainExp, Hop.shift, Hop.sends] at hg ⊢
    price only [hg, he.extra]

theorem pump_slots : FreshWires h.region ({h.pump false} + {h.pump true}) := by
  simpa only [← Logic.sum_singletons, Fintype.sum_bool, add_comm] using
    FreshWires.mapped (r := h.region) Finset.univ h.pump (fun _ _ => ⟨rfl, rfl⟩)

end

section
variable [Epoch] [Ladder] (h : ℋ Hop)

theorem bankValid (hh : GoodHop h) (i : Bool) :
    Master.Valid (h.pump i) (h.cfg.target i) where
  zone := Ev.all rfl
  cut := Ev.all rfl
  lower := hh.price.mono fun p => p.1
  upper := by
    evt [hh.price] with hp
    exact le_trans hp.2 (by price only)
  rapid := by
    cases i
    · obtain ⟨z, hz⟩ := hh.cfg.amp
      exact Logic.gaussian_rapid _ z (by evt [hz]; simp [Config.target, hz])
    · exact Logic.gaussian_rapid _ 1 (Ev.all (by simp [Config.target]))

theorem gateValid (hh : GoodHop h) :
    GateValid h.gate ∧
      Ev (∀ z, h.gate.mismatch [] z = Real.pi * Ep.K.val ^ Ep.χ * (h.cfg.τ ⬝ᵥ z)^2) := by
  obtain ⟨P, hP, he⟩ := hh.cfg.fixed
  let c : Config := { basic with P }
  have hc : Far.Clear K shape.recipe shape.ins shape.outs c.label :=
    (Far.StarGate.singleton hP (Ev.all ⟨[], rfl, c.collision⟩)).1
  obtain ⟨hg, hm⟩ := Logic.fixed_star shape c.label (fun _ => h.cfg.phase) h.cfg.tx h.gate
    (by
      evt [he]
      have he' : h.cfg.label = c.label := by
        funext a
        rw [Config.label, Config.label, he]
      rw [← he']
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩) hc hh.cfg.tx
    (fun _ _ => Logic.screen_bd hh.cfg.τ .zero) (hh.ends.mono fun e => e.zone)
    (Ev.all h.no_print)
    (by evt [hh.ends, hh.delay] with he hd; exact h.discipline he hd)
  refine ⟨hg, ?_⟩
  evt [hm]
  intro z
  rw [hm [] (Finset.mem_singleton_self _), Config.phase, Quad4.screen_eval]
  simp

end

-- end internal

/-- Relay as a component: single gate stocked with its drives. -/
public theorem GoodHop.pass [Epoch] [Ladder] {h : ℋ Hop} (hh : GoodHop h) : HopPass h := /-impl-/ by
  have hv := bankValid h hh
  obtain ⟨hg, hm⟩ := gateValid h hh
  have hb (i : Bool) : Build .bank (h.bankRegion i) 0 {h.pump i} Master.depth (h.bank i) :=
    Master.build _ _ _ (hv i)
  refine ⟨hh, ?_, hg, hv, hm, ?_⟩
  · have hh₁ : Build h.output.zone (h.region.child true)
        ({h.pump false} + {h.pump true} + ({h.input} : Multiset Socket)) {h.output} 1 {h.gate} :=
      (Build.singleton hg (Ev.all (Zone.Sub.refl _)) (Ev.all (Addr.self_mem_tree _))).ports_congr
        (Ev.all (by intro; rw [h.take, add_comm])) (Ev.all h.give)
    have hh₀ := Build.pair (r := h.region.child false) (hb false) (hb true)
    apply (Build.seq_all (hh₀.scope_mono (Ev.all trivial)) hh₁
      (Ev.all (by intro; unfold Master.depth; price only)) (Ev.all (pump_slots h))).ports_congr
    · exact Ev.all (by intro; rw [zero_add, zero_add])
    · exact Ev.all rfl
  · evt [(hb false).scope, (hb true).scope] with h₀ h₁
    intro g hg hz
    have hg' : ¬ g.zone.Sub .bank := by
      revert hz
      cases g.zone <;> simp [Zone.Sub]
    rw [Hop.layout, Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton] at hg
    rcases hg with (h | h) | h
    · exact False.elim (hg' (h₀ _ h))
    · exact False.elim (hg' (h₁ _ h))
    · exact h

/-! ## Timing -/

-- begin internal

section
variable [Epoch]

theorem rounds_bound [Ladder] [Cur] (ticks : ℤ)
    (h : Ep.delay ticks ≤ Epoch.big 17000000 ^ 4 * Ep.s) :
    rounds ticks ≤ maxCount := by
  unfold rounds
  rw [Nat.ceil_le, div_le_iff₀ (by price only)]
  price

omit [Epoch] in
theorem size_line (B e p : ℝ) (hb : 0 < B)
    (he : 500 * (B + |p|) ≤ e) :
    let n := ⌈e / (2.03 * B)⌉₊
    3 ≤ n ∧ e / n ∈ Set.Icc (2.021 * B) (2.03 * B) ∧ |p / n| ≤ 0.01 * B := by
  intro n
  have lo : e / (2.03 * B) ≤ n := Nat.le_ceil _
  have hi : (n : ℝ) < e / (2.03 * B) + 1 := Nat.ceil_lt_add_one (by price)
  have hp : 0 < 2.03 * B := by price only [hb]
  rw [div_le_iff₀ hp] at lo
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at hi
  have hn : 0 < (n : ℝ) := by price only [hb, he, lo]
  rw [Set.mem_Icc, le_div_iff₀ hn, div_le_iff₀ hn, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  price only [hb, he, lo, hi]

theorem tiny [Ladder] : Ev (Ep.delay.quantum ≤ 0.001 * Ep.b) :=
  Ep.delay.cv.ev (ge_mem_nhds (by price))

namespace Line
variable [Cur] (L : Line)

theorem price_station_eq (hc : 0 < L.count) (n : ℕ) :
    (L.station n).price = L.priceAt n := by
  unfold station
  split
  · subst n; simp [priceAt]
  split
  · subst n
    have h : 0 < (L.count : ℝ) := Nat.cast_pos.mpr hc
    rw [priceAt, mul_div_cancel_right₀ _ h.ne']
    abel
  rfl

theorem price_mem (hc : 0 < L.count) (n : ℕ) (hn : n ≤ L.count) :
    (L.station n).price ∈ Set.uIcc L.input.price L.output.price := by
  rw [L.price_station_eq hc, priceAt, Set.mem_uIcc]
  price only [hc, hn]

theorem price_diff (hc : 0 < L.count) (n : ℕ) :
    (L.station n).price - (L.station (n+1)).price =
    (L.input.price - L.output.price) / L.count := by
  simp only [L.price_station_eq hc, priceAt, Nat.cast_add, Nat.cast_one]
  ring

variable [Ladder]

omit [Cur] in
theorem floor (z : Zone) : Ep.b ≤ z.floor := by
  unfold Zone.floor
  split <;> price only

theorem emits (hc : 0 < L.count) (he : Ends L.input L.output L.extra)
    {n : ℕ} (hn : 0 < n) (hle : n ≤ L.count) :
    (L.station n).Emit L.output.zone := by
  rcases lt_or_eq_of_le hle with h | rfl
  · have hr := Set.uIcc_subset_Icc
      (show L.input.price ∈ Set.Icc _ _ from ⟨he.input.floor he.weak, he.upper⟩)
      ⟨he.output.floor he.out_weak, he.output.upper⟩ (L.price_mem hc n hle)
    have w : (L.station n).strong = false := by
      rw [station, ite_eq_right hn.ne', ite_eq_right h.ne]
    exact ⟨L.station_zone hn, by simp [L.station_ne_cut hn h], by simp [w],
      le_trans (floor _) hr.1, hr.2, fun _ => hr.1⟩
  · rw [L.station_last hc]; exact he.output

theorem hop_ends (hc : 0 < L.count) (he : Ends L.input L.output L.extra)
    (n : ℕ) (hn : n < L.count) :
    Ends (L.hop n).input (L.hop n).output (L.hop n).extra := by
  have hi : (L.station n).Accept L.output.zone ∧ (L.station n).strong = false ∧
      (L.station n).price ≤ Ep.s ^ 2 := by
    rcases n with _ | n
    · exact ⟨he.input, he.weak, he.upper⟩
    have hs := L.emits hc he (Nat.succ_pos n) hn.le
    refine ⟨⟨?_, fun h => (he.zone h).elim, fun _ => hs.zone, hs.floor⟩, ?_, hs.upper⟩
    · rw [hs.zone]
      cases L.output.zone <;> simp [Zone.To]
    · exact Bool.eq_false_iff.mpr fun h => he.zone (hs.strong h)
  have ho : (L.hop n).output.Emit _ := L.emits hc he (Nat.succ_pos n) hn
  refine ⟨?_, hi.2.1, hi.2.2, ?_, ?_, ?_⟩
  · rw [ho.zone]; exact hi.1
  · rw [ho.zone]; exact he.zone
  · rw [ho.zone]; exact ho
  · change |if n + 1 = L.count then L.extra else 0| ≤ _
    split
    · exact he.extra
    · price only

theorem timing_hop (ht : L.Timing) (he : Ends L.input L.output L.extra)
    (hq : Ep.delay.quantum ≤ 0.001 * Ep.b)
    (n : ℕ) (hn : n < L.count) :
    Ends (L.hop n).input (L.hop n).output (L.hop n).extra ∧
    (2.02 * Ep.b ≤ Ep.delay (L.hop n).ticks ∧ Ep.delay (L.hop n).ticks ≤ 2.05 * Ep.b) ∧
    Ep.b + 1 ≤ (L.hop n).price ∧ (L.hop n).price ≤ 2 * Ep.b := by
  have hb : 0 < Ep.b := by price only
  obtain ⟨_, hd, hp⟩ := size_line _ _ _ hb ht.lower
  change _ / (L.count : ℝ) ∈ _ at hd
  have hd' : Ep.delay (L.hop n).ticks ∈ Set.Icc (2.02 * Ep.b) (2.04 * Ep.b) := by
    rw [Ep.delay.eq_mul] at hd ⊢
    dsimp [hop, elapsed]
    price only [hd, Ep.delay.pos, hq]
  have hc := lt_of_le_of_lt (Nat.zero_le _) hn
  have h' := L.hop_ends hc he n hn
  change |_ / (L.count : ℝ)| ≤ _ at hp
  rw [← L.price_diff hc n] at hp
  change |(L.hop n).input.price - (L.hop n).output.price| ≤ _ at hp
  refine ⟨h', ?_⟩
  rw [Hop.price]
  price only [hd', hp, h'.extra]

end Line

variable [Ladder]

theorem Good.hop {L : ℋ Line} (h : Good L) (n : ℋ ℕ) (hn : Ev (n < L.count)) :
    GoodHop (L.hop n) := by
  have ht := (h.timing.and (h.ends.and (tiny.and hn))).mono fun ⟨ht, he, hq, hn⟩ =>
    L.timing_hop ht he hq n hn
  rw [Ev.and_iff, Ev.and_iff] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2, h.cfg n hn⟩

/-! ## Line assembly -/

namespace Line
variable [Cur] (L : Line)

def internalSockets : Multiset Socket :=
  ∑ i ∈ Finset.Ico 1 L.count, ({L.station i} : Multiset Socket)

omit [Ladder] in
theorem internal_ok : FreshWires L.region L.internalSockets := by
  rw [internalSockets, Logic.sum_singletons]
  refine FreshWires.mapped _ _ fun i hi => ?_
  obtain ⟨hp, hlt⟩ := Finset.mem_Ico.mp hi
  rw [station, ite_eq_right (Nat.ne_of_gt hp), ite_eq_right hlt.ne]
  exact ⟨rfl, rfl⟩

theorem plan (hc : 0 < L.count) (hd : L.count ≤ maxCount) :
    JoinPlan L.region {L.input} {L.output} depth
      (Finset.range L.count) (fun i => {L.station i}) (fun i => {L.station (i+1)})
      (fun _ => Master.depth + 1) L.internalSockets
      (fun i => i * (Master.depth + 1)) := by
  constructor
  · rw [Finset.sum_range_eq_add_Ico _ hc, add_comm, station_zero, internalSockets]
  · rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => ({L.station i} : Multiset Socket)),
      Finset.sum_Ico_succ_top hc, L.station_last hc, internalSockets]
  · exact L.internal_ok.1
  · exact fun s hs => (L.internal_ok.2 s hs).1
  · intro i hi
    rw [← Nat.succ_mul]
    refine (Nat.mul_le_mul_right _ (le_trans (Finset.mem_range.mp hi) hd)).trans ?_
    unfold Master.depth
    price only
  · intro i hi s hs
    rw [Multiset.mem_singleton] at hs; subst s
    cases i with
    | zero => exact .inl (Multiset.mem_singleton.mpr rfl)
    | succ i =>
      refine .inr (.inr ⟨i, Finset.mem_range.mpr
        (Nat.lt_of_succ_lt (Finset.mem_range.mp hi)), ?_,
        le_of_eq (Nat.succ_mul ..).symm, Multiset.mem_singleton.mpr rfl⟩)
      rw [Nat.succ_mul]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

end Line

end

-- end internal

/-! ## Line check results -/

/-- Even before configuring the line, timing alone bounds the count. -/
public theorem Line.count_bounds [Epoch] [Ladder] [Cur] (L : Line) (ht : L.Timing) :
    3 ≤ L.count ∧ L.count ≤ maxCount := /-impl-/
  ⟨(size_line _ _ _ (by price) ht.lower).1, rounds_bound _ ht.upper⟩

/-- Static check for a line: Logic.1 timing and price changes,
and assembly into a circuit component. -/
public theorem Good.pass [Epoch] [Ladder] {L : ℋ Line} (h : Good L) : LinePass L := /-impl-/ by
  have bounds := h.timing.mono (Line.count_bounds _)
  have hh (i : ℋ ℕ) (hi : Ev (i < L.count)) : HopPass (L.hop i) :=
    (h.hop i hi).pass
  have hc : Ev (0 < L.count) :=
    bounds.mono fun b => lt_of_lt_of_le (by decide) b.1
  refine ⟨h, ?_, bounds, hh, ?_, ?_⟩
  · refine Build.fold_plain (block := fun i => (L.hop i).layout)
      (fun i => {L.station i}) (fun i => {L.station (i+1)})
      (fun _ => Master.depth + 1) L.internalSockets (fun i => i * (Master.depth + 1))
      (ids := Finset.range L.count) ?_ ?_ ?_ ?_
    · simp only [Finset.card_range]
      refine Scale.Bd.mono_left (Small.const maxCount) ?_
      evt [bounds]
      simpa using bounds.2
    · intro i hi
      apply (hh i (by simpa only [Finset.mem_range] using hi)).build.scope_mono
      evt []
      change (L.station (i+1)).zone.Sub L.output.zone
      rw [L.station_zone (Nat.succ_pos _)]
      exact .refl _
    · evt [hc, bounds] with hc hb
      exact L.plan hc hb.2
    · exact Ev.all (fun s hs => (L.internal_ok.2 s hs).2)
  · have ha : Ev (∀ i < L.count, ∀ g ∈ (L.hop i).layout,
        g.zone ≠ .bank → g = (L.hop i).gate) := by
      rw [Ev.forall_iff]
      intro i
      rw [Ev.imp_iff]
      exact fun hi => (hh i hi).nonBank
    evt [ha]
    intro g hg hz
    rw [Line.layout, Multiset.mem_sum] at hg
    obtain ⟨i, hi, hg⟩ := hg
    rw [Finset.mem_range] at hi
    exact ⟨i, hi, ha i hi g hg hz⟩
  · exact hc.mono (fun hc => L.price_mem hc)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
