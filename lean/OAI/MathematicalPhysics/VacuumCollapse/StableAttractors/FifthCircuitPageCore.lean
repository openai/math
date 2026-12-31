module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRun
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceCellsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitZoom

/-!
# Step labels and basic pricing operations

Classifying edges (graph bridge to the circuit); elementary conversions
between priced and raw units (including mounts for `Beam.Run`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped EvRW Price
set_option autoImplicit false

section
namespace Ep
open Fifth

/-! ## Eventual rewrites on estimates -/

derive_ev View.Bd, View.Low, View.Band, View.Null
derive_ev Scale.Plot, View.Plot
derive_ev Scale.Pays, Scale.Vanish, Scale.Rapid, Scale.Plots
derive_ev Scale.TrPays, Scale.TrVanish, Scale.TrSimilar, Scale.TrPlots, Scale.TrReal
derive_ev Safe, Fed, FedPlots, FedEq, FedReal
derive_ev EntryPlots, EntryReal, EntrySync

namespace Zoom

/-- The LF disk regularity needed in Lipschitz estimates (`Circuit.Zoom`). -/
scoped instance [Epoch] [BeamOK] : LFReg := /-impl-/
  ⟨fun _ => BeamOK.rim.work_reg (Ev.all (by intro; constructor <;> norm_num))⟩

end Zoom

/-! ## Step labelling -/

variable [Epoch]

/-- Some cell in the step rooted at this gate. -/
structure OverGate (c : ℋ Cell) (g : ℋ Gate) : Prop where
  ok : Ev c.Ok
  gate : OnBoard g
  vertex : Ev (c.vertex = .gate g.addr)

/-- Some cell in this printing step. -/
structure OverPrint (c : ℋ Cell) (k : Bool) : Prop where
  ok : Ev c.Ok
  vertex : Ev (c.vertex = .print k)

variable {c : ℋ Cell} {g : ℋ Gate} {k : Bool}

omit [Epoch] in
theorem socket_strength_cases (s : ℋ Socket) :
    Ev (s.strong = true) ∨ Ev (s.strong = false) := by
  apply Ev.or_iff.mp
  evt []
  cases s.strong <;> simp

namespace OverGate
variable (h : OverGate c g)
include h

theorem root_eq : Ev (c.root = .gate g c.ep) := by
  evt [h.vertex] with e
  exact Cell.ext e rfl rfl

theorem shift (n : ℋ ℤ) : OverGate (c.shift n) g := ⟨h.ok, h.gate, h.vertex⟩

variable [Designed]

theorem zone : Ev (c.zone = g.zone) := by
  evt [cellNet, h.root_eq, h.gate] with net e hg
  change c.root.zone = _
  rw [e, Cell.zone_gate hg]

theorem inputs : Ev (c.root.inputs = g.ins) := by
  evt [cellNet, h.root_eq, h.gate] with net e hg
  rw [e, Cell.inputs_gate hg]

theorem strong : Ev (∀ i, c.strong i = (g.consumes i).strong) := by
  evt [h.vertex, h.gate.get] with e hg
  intro i
  simp only [Cell.strong, e, hg]

theorem strong_keep {i : ℋ Addr} (hi : Ev ((g.consumes i).strong = true)) (u : ℋ Feed) :
    Ev (c.pumps u i = u i) := by
  evt [h.strong, hi] with e t
  exact ite_eq_left ((e i).trans t)

theorem weak_zero {i : ℋ Addr} (hi : Ev ((g.consumes i).strong = false)) (u : ℋ Feed) :
    Ev (c.pumps u i = 0) := by
  evt [h.strong, hi] with e t
  exact ite_eq_right (Bool.eq_false_iff.mp ((e i).trans t))

theorem bank_pumps (hz : Ev (g.zone = .bank)) {u : ℋ Feed} :
    FedEq c.root.inputs u (c.pumps u) := by
  evrw [h.inputs]
  intro i hi
  apply Scale.TrSimilar.symm
  apply Scale.TrSimilar.of_eq
  apply h.strong_keep
  evt [h.gate.discipline, hi, hz] with d hi hz
  exact (d.input i hi).bank hz

theorem root : OverGate c.root g := by
  refine ⟨?_, h.gate, h.vertex⟩
  evt [cellNet, h.ok] with net hc
  exact hc.root

end OverGate

namespace OverPrint
variable (h : OverPrint c k)
include h

theorem root_eq : Ev (c.root = .print k c.ep) := by
  evt [h.vertex] with e
  exact Cell.ext e rfl rfl

theorem zone : Ev (c.zone = .send k) := by
  evt [h.root_eq] with e
  change c.root.zone = _
  rw [e]; rfl

theorem shift (n : ℋ ℤ) : OverPrint (c.shift n) k := ⟨h.ok, h.vertex⟩

theorem strong : Ev (∀ i, c.strong i = false) := by
  evt [h.vertex] with e
  intro i
  simp only [Cell.strong, e]

end OverPrint

theorem over_cases [Designed] (hc : Ev c.Ok) :
    (∃ g, OverGate c g) ∨ ∃ k, OverPrint c k := by
  have e : Ev ((∃ g ∈ layout, c.vertex = .gate g.addr) ∨
      c.vertex = .print false ∨ c.vertex = .print true) := by
    evt [cellNet, hc]
    have hv := hc.vertex
    generalize c.toPiece.vertex = v at hv
    match v with
    | .gate a =>
      obtain ⟨hg, ha⟩ := Layout.get_spec hv
      exact .inl ⟨_, hg, congrArg _ ha.symm⟩
    | .print false => exact .inr (.inl rfl)
    | .print true => exact .inr (.inr rfl)
  rw [Ev.or_iff, Ev.exists_iff, Ev.or_iff] at e
  rcases e with ⟨g, e⟩ | e | e
  · obtain ⟨hg, hv⟩ := Ev.and_iff.mp e
    exact .inl ⟨_, hc, hg, hv⟩
  · exact .inr ⟨_, hc, e⟩
  · exact .inr ⟨_, hc, e⟩

theorem over_gate (hg : OnBoard g) (n : ℋ ℤ) :
    OverGate (.gate g n) g :=
  ⟨hg.mono (fun hg => Cell.gate_ok hg _), hg, Ev.all rfl⟩

theorem over_flight [Designed] (hg : OnBoard g) {i : ℋ Addr} (hi : Ev (i ∈ g.outs)) (n : ℋ ℤ) :
    OverGate (.flight (g.port i) n) g := by
  refine ⟨?_, hg, Ev.all rfl⟩
  evt [cellNet, hg, hi]
  exact (Cell.edge_gate_out hg hi n).dst

theorem Cell.flight_slot {i : ℋ Addr} {ep : ℋ ℤ} : Ev (i ∈ (Cell.flight (g.port i) ep).slots) :=
  Ev.all (by intro; rw [Cell.slots_flight]; exact Finset.mem_singleton_self i)

theorem Cell.flight_input_eq {i j : ℋ Addr} {ep : ℋ ℤ}
    (hj : Ev (j ∈ (Cell.flight (g.port i) ep).inputs)) : Ev (j = i) := by
  evt [hj]; rw [Cell.inputs_flight] at hj; exact Finset.mem_singleton.mp hj

theorem OverPrint.duration [BeamOK] (h : OverPrint c k) : Cell.duration c = 0 := by
  apply Cell.duration_short h.ok
  evt [h.vertex] with hv
  rintro ⟨p, he, _⟩
  rw [he] at hv
  cases hv

theorem OverGate.flight [BeamOK] (h : OverGate c g) (hd : Cell.duration c ≠ 0) :
    ∃ i : ℋ Addr, Ev (i ∈ g.links) ∧ Ev (c = .flight (g.port i) c.ep) := by
  have hl : Ev (board.Long c.toPiece) :=
    of_not_not fun hn => hd (Cell.duration_short h.ok (Ev.not_iff.mpr hn))
  have e : Ev (∃ i ∈ g.links, c = .flight (g.port i) c.ep) := by
    evt [hl, h.vertex, h.gate, design_ok.wired] with hl hv hg w
    obtain ⟨p, he, hw⟩ := hl
    rw [he] at hv
    have ep : g.port p.label = p := Port.ext (Vertex.gate.inj hv.symm) rfl
    refine ⟨p.label, (w.wire hg).mp (by rwa [ep]), ?_⟩
    rw [ep]
    exact Cell.ext (congrArg _ he) (congrArg _ he) rfl
  obtain ⟨i, e⟩ := Ev.exists_iff.mp e
  exact ⟨_, Ev.and_iff.mp e⟩

/-! ## Crossing from a gate to another interaction -/

theorem edge_link [Designed] {i j : ℋ Addr} {g' : ℋ Gate}
    (hg : OnBoard g) (hi : Ev (i ∈ g.links))
    (hg' : OnBoard g') (hj : Ev (j ∈ g'.ins))
    (e : Ev (g.sends i = g'.consumes j)) (n : ℋ ℤ) :
    Ev ((Cell.flight (g.port i) n).Edge i (Cell.gate g' (n + g.shift i)) j) := by
  evt [cellNet, hg, hi, hg', hj, e]
  have w := CellNet.wired
  have hw : board.IsWire (g.port i) := (w.wire hg).mpr hi
  have h : board.dst (g.port i) = g'.port j :=
    (w.dst hg hi).trans ((congrArg _ e).trans (w.target_consumes hg' hj))
  have edge := Cell.edge_flight hw.out hw.arrival n
  change Cell.Edge _ _ _ (board.slot (board.dst (g.port i)).birth (g.port i)) at edge
  have sh : board.shift (g.port i) = g.shift i := w.shift hg
  rw [hw.slot_dst CellNet.noloop, h, sh] at edge
  exact edge

/-- `g` prints via this pair of slots. -/
structure Printer (k : Bool) (j : ℋ Addr) (g : ℋ Gate) (i : ℋ Addr) : Prop where
  gate : OnBoard g
  prints : Ev (g.Prints i k)
  input : Ev (j ∈ (Cell.print k 0).inputs)
  port : Ev ((Cell.print k 0).port j = g.port i)

theorem OverPrint.printer [Designed] (h : OverPrint c k)
    {j : ℋ Addr} (hj : Ev (j ∈ c.root.inputs)) :
    ∃ g i, Printer k j g i := by
  have hi : Ev (j ∈ (Cell.print k 0).inputs) := by
    evt [h.root_eq, hj] with e hj
    rw [e] at hj; exact hj
  let p : ℋ Port := (Cell.print k 0).port j
  have hp : Ev (board.Prints p k) := by
    evt [cellNet, hi]
    exact Board.at_print.mp ((Cell.print_ok k 0).has hi).vertex
  have hg : Ev (p.gate ∈ board.gates) := hp.mono fun h => h.1.1
  have e : Ev ((layout.get p.gate).port p.label = p) := hg.mono fun h => Layout.port_get h
  have hm := get_onBoard hg
  refine ⟨_, p.label, hm, ?_, hi, e.mono fun e => e.symm⟩
  evt [hm, design_ok.wired, hp, e] with hm w hp e
  exact (w.prints hm).mp (by rw [e]; exact hp)

namespace Printer
variable {i j : ℋ Addr} (h : Printer k j g i)
include h

theorem output : Ev (i ∈ g.outs) := h.prints.mono fun h => h.1

theorem shift : Ev (g.shift i = 0) := by
  evt [h.prints] with hp
  rw [Gate.shift, hp.2]

variable [Designed]

theorem edge (n : ℋ ℤ) :
    Ev ((Cell.flight (g.port i) n).Edge i (.print k n) j) := by
  evt [cellNet, h.gate, h.prints, h.port, h.input] with net hg hp e hj
  have hb : board.Prints (g.port i) k := (CellNet.wired.prints hg).mpr hp
  have s : board.slot (.print k) (g.port i) = j := by
    rw [← e]; exact (Cell.print_ok k 0).slot hj
  have r := Cell.edge_flight hb.1 (Board.arrival_print.mpr hb.2) n
  rw [Board.shift_of_print hb.2, add_zero, s] at r
  exact r

theorem zone : Ev (g.zone = .send k) := by
  evt [h.gate.discipline, h.prints] with d p
  exact d.prints _ _ p

theorem floor : Ev (∀ b ∈ g.ins, (Zone.send k).floor ≤ (g.consumes b).price) := by
  evt [h.gate.discipline, h.prints, h.zone] with d p hz
  intro b hb
  rw [← hz]
  exact (d.input _ hb).floor (d.printer_weak _ ⟨_, p⟩ _ hb)

end Printer

theorem Cell.edge_root [Designed] (hc : Ev c.Ok) (hl : Ev (c.leg ≠ none))
    {i : ℋ Addr} (hi : Ev (i ∈ c.inputs)) : Ev (c.root.Edge i c i) := by
  evt [cellNet, hc, hi, hl]
  have b := hc.backward hi
  cases h : c.leg with
  | none => exact (hl h).elim
  | some => simpa only [Cell.prev, Cell.prevSlot, h] using b

/-- Edge check by cases. Classify by destination; use uniqueness
of incoming edge to a given cell at a given slot. -/
theorem edge_cases [Designed]
    (P : (ℋ Cell) → (ℋ Addr) → (ℋ Cell) → (ℋ Addr) → Prop)
    (congr : ∀ {c c' d d' : ℋ Cell} {i i' j j' : ℋ Addr}, P c i d j →
      Ev (c = c') → Ev (i = i') → Ev (d = d') → Ev (j = j') → P c' i' d' j')
    (leg : ∀ {d : ℋ Cell} {j : ℋ Addr}, Ev d.Ok → Ev (d.leg ≠ none) →
      Ev (j ∈ d.inputs) → P d.root j d j)
    (link : ∀ {i j : ℋ Addr} {g g' : ℋ Gate},
      OnBoard g → Ev (i ∈ g.links) → OnBoard g' → Ev (j ∈ g'.ins) →
      Ev (g.sends i = g'.consumes j) → ∀ n : ℋ ℤ,
      P (.flight (g.port i) n) i (.gate g' (n + g.shift i)) j)
    (prints : ∀ {k : Bool} {i j : ℋ Addr} {g : ℋ Gate},
      Printer k j g i → ∀ n : ℋ ℤ, P (.flight (g.port i) n) i (.print k n) j)
    {d : ℋ Cell} {i j : ℋ Addr} (he : Ev (c.Edge i d j)) : P c i d j := by
  have hd : Ev d.Ok := he.mono fun e => e.dst
  have hj : Ev (j ∈ d.inputs) := he.mono fun e => e.input
  have use_edge {b d' : ℋ Cell} {a : ℋ Addr} (p : P b a d' j) (h : Ev (b.Edge a d' j))
      (e : Ev (d' = d)) : P c i d j := by
    refine congr p ?_ ?_ e (Ev.all rfl)
    · evt [he, h, e]
      rw [← he.prev, ← h.prev, e]
    · evt [he, h, e]
      rw [← he.prevSlot, ← h.prevSlot, e]
  rcases (em (Ev (d.leg = none))).symm with hl | hl
  · have hl' := Ev.not_iff.mpr hl
    exact use_edge (leg hd hl' hj) (Cell.edge_root hd hl' hj) (Ev.all rfl)
  have dr := hl.mono Cell.root_eq
  have jr : Ev (j ∈ d.root.inputs) := by evt [dr, hj]; rwa [dr]
  rcases over_cases hd with ⟨g', h⟩ | ⟨k, h⟩
  · evrw [h.inputs] at jr
    obtain ⟨hg, hi, eq⟩ := (h.gate.consumes jr).send
    refine use_edge (link hg hi h.gate jr eq
      (d.ep - (layout.send (g'.consumes j)).1.shift (layout.send (g'.consumes j)).2))
      (edge_link hg hi h.gate jr eq _) ?_
    simp only [sub_add_cancel]
    evt [dr, h.root_eq] with dr e
    exact e.symm.trans dr
  · obtain ⟨g, i, p⟩ := h.printer jr
    refine use_edge (prints p d.ep) (p.edge _) ?_
    evt [dr, h.root_eq] with dr e
    exact e.symm.trans dr

end Ep
end

/-! ## Elementary pricing -/

section
namespace Fifth
open Ep
derive_ev TraceOK, TapeOK
derive_ev Scale.TPays, Scale.TPlots, Scale.TSimilar, RefTime.TSync

theorem circuit_rate {p : ℝ} {r : ℋ ℝ} (h : Ev (r ≤ p)) : K.Bd p (K.val ^ r) := by
  intro b hb
  evt [h]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (h.trans hb.le)

section
variable {V : Type*} [MulAction ℝ V] [Cur]

theorem Socket.core_raw_priced (s : Socket) (v : V) : s.raw (s.priced v) = v :=
  circuit_cancel ..

theorem Socket.core_priced_raw (s : Socket) (v : V) : s.priced (s.raw v) = v :=
  circuit_cancel' ..

end

variable [Epoch]

namespace Live
variable [Designed] {s : ℋ Socket} (h : Live s)
include h

theorem core_raw : K.Bd (-Ep.b) (K.val ^ (-s.price)) :=
  circuit_rate (h.emit.mono fun h => neg_le_neg h.lower)

theorem core_priced : K.Bd (Ep.s ^ 2) (K.val ^ s.price) :=
  circuit_rate (h.emit.mono fun h => h.upper)

variable {v w : ℋ HTrace}

theorem core_sim_raw (e : K.TrSimilar v w) : K.TrSimilar (s.raw v) (s.raw w) :=
  e.smul h.core_raw.modt

theorem core_sim_priced (e : K.TrSimilar v w) : K.TrSimilar (s.priced v) (s.priced w) :=
  e.smul h.core_priced.modt

theorem core_real_raw (e : K.TrReal v) : K.TrReal (s.raw v) :=
  e.smul h.core_raw.modt

theorem core_bridge :
    K.TrSimilar (s.raw v) w ↔ K.TrSimilar v (s.priced w) := by
  constructor
  · intro e
    simpa only [Socket.core_priced_raw] using h.core_sim_priced e
  · intro e
    simpa only [Socket.core_raw_priced] using h.core_sim_raw e

end Live

namespace OnBoard
variable [Designed] {g : ℋ Gate} (hg : OnBoard g)
include hg

theorem core_sim {u v : ℋ Feed} (h : FedEq g.ins u v) :
    FedEq g.ins (g.unprice u) (g.unprice v) :=
  fun _ hi => (hg.consumes hi).core_sim_raw (h _ hi)

theorem core_real {u : ℋ Feed} (h : FedReal g.ins u) : FedReal g.ins (g.unprice u) :=
  fun _ hi => (hg.consumes hi).core_real_raw (h _ hi)

theorem core_plots {m : PlotKind} {u : ℋ (ℝ → Feed)} (h : FedPlots g.ins m u) :
    FedPlots g.ins m (fun t => g.unprice (u t)) :=
  fun _ hi => (h _ hi).smul (.const_bd (hg.consumes hi).core_raw)

end OnBoard

theorem core_cap [Ladder] : WorkCap 0.051 := ⟨by price, le_rfl⟩

namespace StepData
variable {x p : ℝ} {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed}
  (d : StepData x p g f u)
include d

theorem core_mono {x' p' : ℝ} (h : x ≤ x') (k : p' ≤ p)
    (hx : x' ≤ 0.051) (hp : -stepBudget ≤ p') :
    StepData x' p' g f u :=
  ⟨d.gate, hx, hp, View.Band.mono d.lf le_rfl h le_rfl,
   fun hi => (d.input hi).mono (by gcongr) k⟩

theorem core_top : StepData 0.051 p g f u := d.core_mono d.cap le_rfl le_rfl d.size

theorem core_base : StepData x (-stepBudget) g f u :=
  d.core_mono le_rfl d.size d.cap le_rfl

theorem core_lf (hx : WorkCap x) : BeamLF x f :=
  ⟨hx, View.Band.mono d.lf le_rfl le_rfl (by price)⟩

theorem core_raw_cost {i : ℋ Addr} (hi : Ev (i ∈ g.ins)) {q : ℝ}
    (hq : Ev (q ≤ (g.consumes i).price)) :
    Safe (x - Ep.a) (p + q) (g.unprice u i) :=
  ((d.input hi).smul (circuit_rate (hq.mono fun h => neg_le_neg h))).mono le_rfl (by price)

variable [BeamOK] {c : ℋ Cell}

theorem core_fed (h : OverGate c g) {q : ℝ}
    (hq : Ev (∀ i ∈ g.ins, q ≤ (g.consumes i).price)) :
    Fed c.root.inputs x (p + q) (g.unprice u) := by
  evrw [h.inputs]
  intro i hi
  exact d.core_raw_cost hi (by evt [hi, hq]; exact hq _ hi)

theorem core_fed_base (h : OverGate c g) :
    Fed c.root.inputs x (Ep.b - stepBudget) (g.unprice u) := by
  evrw [h.inputs]
  intro i hi
  exact ((d.core_base.input hi).smul (d.gate.consumes hi).core_raw).mono le_rfl (by price)

theorem core_mounted (h : OverGate c g) (hx : WorkCap x) :
    Cell.Mounted c x f (g.unprice u) :=
  letI : Ladder := inferInstance
  ⟨h.ok, d.core_lf hx, CellOps.fed_mono (d.core_fed_base h) (by price)⟩

end StepData

theorem Exec.core_data [Designed] [Ladder] {x : ℝ} {r : ℋ Run} {g : ℋ Gate}
    (e : Exec x r) (hg : OnBoard g) (j : ℋ ℤ) :
    StepData x (-runBudget) g r.lf (r.input g j) :=
  ⟨hg, e.cap.2, by price only, e.good, fun hi => (e.take (hg.consumes hi) j).safe⟩

end Fifth
end

namespace CircuitArithmetic

/-- `price only`, bringing Ladder into immediate scope. -/
scoped macro "shop" : tactic =>
  `(tactic| (have : Ladder := inferInstance; price only))
scoped macro "shop" " [" hs:term,* "]" : tactic =>
  `(tactic| (have : Ladder := inferInstance; price only [$hs,*]))

end CircuitArithmetic

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
