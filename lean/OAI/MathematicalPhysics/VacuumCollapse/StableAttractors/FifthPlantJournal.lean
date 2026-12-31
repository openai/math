module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPaste
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantSupplyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFiring
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# The plant journal and disk

We now use the abstract circuit pricing results, in the context
of an execution. `journal` includes **all** cells, even the final
printing steps that were implicit in the execution semantics.

* Disk & cost (`Rich`), residual bound at zone floor minus stepLoss;
  plots of the journal given plots in the execution.
* Trace consistency across the graph. A `Logged` solution (including
  comparison matching on sender seams). If cuts also matched, actual
  traces match across *all* edges.
* Locality: respecting full LF agreement (shifted, possibly past-limited)
  with all sockets synchronized; for the comparison part, only
  require strong-view LF and strong inputs synchronized.

Then assemble the **Plant** at external prices. Starting with any
certified oscillator program:

* `Powered`, convenient standing hypotheses.
* Socket classification: all open sockets are oscillator or the
  external cuts.
* `PlantOps.supply`: the plant SupplyKit including plots and
  Lipschitz prices. Lipschitz by plotting on magnified disks, so
  no additional loss over rough prices.
* `PlantOps.sync_reply`: locality given bus-view LF agreement;
  `sync_full` and `sync_strong` for all and comparison fields.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped EvRW Price
set_option autoImplicit false

open scoped CircuitArithmetic

section
namespace Ep.PlantOps

open ER

/-- For passing between envelope entries and real fields in the law. -/
@[expose] def reCL : Ten ℂ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

@[expose] def cxCL : Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

end Ep.PlantOps
end

section
namespace Fifth.Run
open Ep
variable [Epoch]

/-- Raw traces prescribed for the root interaction. -/
@[expose]
def loading [Cur] (r : Run) (c : Cell) : Feed := r.cutData c.vertex c.ep

/-- Comparison input to this cell. -/
@[expose]
def reference [Cur] (r : Run) (c : Cell) : Feed := c.useCmp r.lf (r.loading c)

variable {c : ℋ Cell} {g : ℋ Gate} {k : Bool}

theorem loading_gate [Designed] (r : ℋ Run) (h : OverGate c g) :
    Ev (r.loading c = g.unprice (r.input g c.ep)) := by
  evt [h.vertex, h.gate.get] with e hv
  rw [loading, e, cutData, hv]
  rfl

theorem feeds_print [Designed] (r : ℋ Run) (h : OverPrint c k)
    {i j : ℋ Addr} (p : Printer k j g i) :
    Ev ((Cell.flight (g.port i) c.ep).give (r.journal (Cell.flight (g.port i) c.ep) .act) i
      = r.loading c j) := by
  have hf := over_flight p.gate p.output c.ep
  evt [h.vertex, p.port, p.gate.get, loading_gate r hf] with e ep hg ef
  symm
  let l := Cell.flight (g.port i) c.ep
  change r.cutData c.vertex c.ep j = l.give (l.run r.lf (r.loading l) _) i
  rw [e, cutData, printInput, ef]
  have ej : (Cell.print k c.ep).port j = _ := ep
  rw [ej]
  have ek : layout.get (g.port i).gate = g := hg
  rw [ek]
  rfl

end Fifth.Run
end

section
namespace Fifth
open Ep
variable [Epoch] {x : ℝ} {r : ℋ Run} {c : ℋ Cell} {g : ℋ Gate} {k : Bool} {i j : ℋ Addr}

/-! ## The journal disk -/

namespace Exec
variable (e : Exec x r)
include e

theorem beamLF : BeamLF x r.lf :=
  ⟨e.cap, View.Band.mono e.good le_rfl le_rfl (by price)⟩

variable [BeamOK]

private theorem rich_gate [PriceCells] (h : OverGate c g) :
    Cell.Rich c x (b - stepLoss) r.lf (r.loading c) := by
  have d := e.core_data h.gate c.ep
  have rule := PriceCells.cell h.gate h.ok h.vertex
  evrw [Run.loading_gate r h]
  exact ⟨d.core_mounted h e.cap, by shop, rule.useAct d e.cap, rule.useCmp d e.cap⟩

omit e in
private theorem floor_high (k : Bool) : b ≤ (Zone.send k).floor := by
  cases k <;> rw [Zone.floor] <;> shop

/-- Fields at a print vertex or exit. Even the gates supplying
these inputs have only high-price inputs. -/
private theorem rich_print (h : OverPrint c k) :
    Cell.Rich c x ((Zone.send k).floor - stepLoss) r.lf (r.loading c) := by
  refine Cell.rich_short h.ok e.beamLF h.duration (by shop [floor_high k]) ?_
  intro j hj
  obtain ⟨g, i, p⟩ := h.printer hj
  let d : ℋ Cell := Cell.flight (g.port i) c.ep
  have edge := p.edge c.ep
  have hd : OverGate d g := over_flight p.gate p.output _
  have hs : Cell.duration d = 0 := Cell.duration_zero (edge.mono fun e => e.epoch)
  have hr : Cell.Rich d x ((Zone.send k).floor - stepLoss + 10) r.lf (r.loading d) := by
    refine Cell.rich_short hd.ok e.beamLF hs (by shop [floor_high k]) ?_
    evrw [Run.loading_gate r hd]
    exact CellOps.fed_mono ((e.core_data p.gate _).core_fed hd p.floor) (by shop)
  have out := hr.output i (edge.mono fun h => h.slot)
  have give := out.congr (Run.feeds_print r h p)
  exact give.mono le_rfl (by shop)

variable [PriceCells]

theorem rich (hc : Ev c.Ok) :
    Cell.Rich c x (b - stepLoss) r.lf (r.loading c) := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · exact e.rich_gate h
  · exact (e.rich_print h).mono (by shop [floor_high k]) (by shop)

theorem running (hc : Ev c.Ok) : Cell.Running c x r.lf (r.loading c) :=
  (e.rich hc).running

theorem computed (hc : Ev c.Ok) :
    Cell.Computed c x r.lf (r.journal c) :=
  let h := e.running hc
  ⟨_, _, h.act, h.cmp, Ev.all rfl⟩

theorem journal_bounds (hc : Ev c.Ok) :
    Cell.PageBounds c x (b - stepLoss) (r.journal c) :=
  (e.rich hc).solution.bounds

/-- Power floor (or arbitrary price in bank) on low-only tags. -/
theorem journal_band {p : ℝ} (hc : Ev c.Ok)
    (hp : Ev (p ≤ c.zone.floor) ∨ Ev (c.zone = .bank))
    (tag : FieldTag) (ht : tag.lowOnly) :
    (Cell.view c).Band 0 x (stepLoss-p) (r.journal c tag).low := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · evrw [h.zone] at hp
    change (Cell.view c).Band _ _ _ (c.run _ (r.loading c) tag).low
    evrw [Run.loading_gate r h]
    exact (PriceCells.cell h.gate hc h.vertex).band (e.core_data h.gate _) e.cap
      (hp.elim (fun l => PriceCells.floor h.gate l) (fun z => PriceCells.bank h.gate z)) ht
  · evrw [h.zone] at hp
    have l := Ev.const_iff.mp (hp.resolve_right (by rw [Ev.const_iff]; simp))
    have low := ((e.rich_print h).solution.bounds.at_field tag).low
    exact (low.restrict (Cell.view_sub_sq _)).mono le_rfl le_rfl (by shop [l, floor_high k])

theorem residue_band {p : ℝ} (hc : Ev c.Ok)
    (hp : Ev (p ≤ c.zone.floor) ∨ Ev (c.zone = .bank)) :
    (Cell.view c).Band 0 x (stepLoss-p) (r.residue c) :=
  (e.journal_band hc hp .rem trivial).map PlantOps.reCL

/-! ## Reality and plots -/

omit [PriceCells] in
private theorem loading_real_gate (h : OverGate c g) :
    FedReal c.root.inputs (r.loading c) := by
  evrw [h.inputs, Run.loading_gate r h]
  exact h.gate.core_real fun _ hi => (e.take (h.gate.consumes hi) _).real

theorem loading_real (hc : Ev c.Ok) : FedReal c.root.inputs (r.loading c) := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · exact e.loading_real_gate h
  intro j hj
  obtain ⟨g, i, p⟩ := h.printer hj
  have f := over_flight p.gate p.output c.ep
  have z := (e.running f.ok).output_real (e.loading_real_gate f)
    i ((p.edge c.ep).mono fun h => h.slot)
  exact z.congr (Run.feeds_print r h p)

theorem journal_real (hc : Ev c.Ok) (tag : FieldTag) :
    EntryReal (Cell.view c) (r.journal c tag) :=
  (e.running hc).real (e.loading_real hc) tag

theorem reference_real (hc : Ev c.Ok) : FedReal c.inputs (r.reference c) :=
  ((e.running hc).use_real (e.loading_real hc)).2

end Exec

variable [BeamOK] [PriceCells]

namespace RunPlots
variable {m : PlotKind} {r : ℋ (ℝ → Run)} (hp : RunPlots m r)
include hp

omit [PriceCells] in
private theorem loading_gate (h : OverGate c g) :
    FedPlots c.root.inputs m (fun t => (r t).loading c) := by
  have u : FedPlots g.ins m (fun t => (r t).input g c.ep) :=
    fun _ hi => hp.take (h.gate.consumes hi) _
  evrw [h.inputs]
  intro i hi
  exact (h.gate.core_plots u i hi).congr fun t _ =>
    (Run.loading_gate (r t) h).mono fun e => congrFun e.symm _

variable (e : ∀ t : ℋ ℝ, K.PlotDom m t → Exec x (r t))
include e

theorem loading_cell (hc : Ev c.Ok) :
    FedPlots c.root.inputs m (fun t => (r t).loading c) := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · exact hp.loading_gate h
  intro j hj
  obtain ⟨g, i, p⟩ := h.printer hj
  have f := over_flight p.gate p.output c.ep
  have z := Cell.out_plots f.ok (fun t ht => (e t ht).running f.ok) hp.lf (hp.loading_gate f)
    i ((p.edge c.ep).mono fun h => h.slot)
  exact z.congr fun _ _ => Run.feeds_print _ h p

theorem journal_cell (hc : Ev c.Ok) (tag : FieldTag) :
    EntryPlots (Cell.view c) m (fun t => (r t).journal c tag) :=
  Cell.run_plots hc (fun t ht => (e t ht).running hc) hp.lf (hp.loading_cell e hc) tag

theorem reference_cell (hc : Ev c.Ok) :
    FedPlots c.inputs m (fun t => (r t).reference c) :=
  (Cell.use_plots hc (fun t ht => ((e t ht).running hc).toMounted) hp.lf (hp.loading_cell e hc)).2

theorem residue_cell (hc : Ev c.Ok) :
    (Cell.view c).Plot m (fun t => (r t).residue c) :=
  fun y hy => (hp.journal_cell e hc .rem _ (Cell.view_carrier c).low_mem y hy).map PlantOps.reCL

end RunPlots

namespace Exec
variable (e : Exec x r)
include e

/-! ## Traces -/

/-- At an interaction, take = raw input. -/
theorem journal_intro (hc : Ev c.Ok) (hr : Ev (c.leg = none)) :
    FedEq c.inputs (c.take (r.journal c .act)) (r.loading c) := by
  have h : Ev (c.useAct r.lf (r.loading c) = r.loading c) := hr.mono fun h => ite_eq_left h
  evrw [← h]
  exact (e.running hc).solution.act.start

theorem journal_intro_cmp (hc : Ev c.Ok) (hr : Ev (c.leg = none)) :
    FedEq c.inputs (c.take (r.journal c .cmp)) (c.pumps (r.loading c)) := by
  have h : Ev (c.useCmp r.lf (r.loading c) = c.pumps (r.loading c)) := hr.mono fun h => ite_eq_left h
  evrw [← h]
  exact (e.running hc).solution.cmp.start

/-- Inner leg seam. -/
theorem journal_leg (hc : Ev c.Ok) (hl : Ev (c.leg ≠ none)) :
    FedEq c.inputs (c.root.give (r.journal c.root .act)) (c.take (r.journal c .act)) ∧
    FedEq c.inputs (c.root.give (r.journal c.root .cmp)) (c.take (r.journal c .cmp)) := by
  have s := (e.running hc).solution
  have ha : Ev (c.useAct r.lf (r.loading c) = c.root.give (r.journal c.root .act)) :=
    hl.mono fun h => ite_eq_right h
  have hb : Ev (c.useCmp r.lf (r.loading c) = c.root.give (r.journal c.root .cmp)) :=
    hl.mono fun h => ite_eq_right h
  evrw [← ha, ← hb]
  exact ⟨CellOps.fed_symm s.act.start, CellOps.fed_symm s.cmp.start⟩

/-- At a socket's consumer, actual take agrees with the taken tape (converted to raw). -/
theorem journal_socket_take (hg : OnBoard g) (hi : Ev (i ∈ g.ins)) (n : ℋ ℤ) :
    K.TrSimilar ((Cell.gate g n).take (r.journal (Cell.gate g n) .act) i)
      ((g.consumes i).raw (r.take (g.consumes i) n)) := by
  have h := over_gate hg n
  have t := e.journal_intro h.ok (Ev.all rfl)
  have ix : Ev (i ∈ (Cell.gate g n).root.inputs) := by evrw [h.inputs]; exact hi
  evrw [Run.loading_gate r h] at t
  exact t i ix

omit [PriceCells] in
/-- After a leg to a socket, actual give agrees with sending tape (raw), even at cuts. -/
theorem journal_socket_give (hg : OnBoard g) (hi : Ev (i ∈ g.links)) (n : ℋ ℤ) :
    K.TrSimilar ((Cell.flight (g.port i) n).give (r.journal (Cell.flight (g.port i) n) .act) i)
      ((g.sends i).raw (r.give (g.sends i) (n + g.shift i))) := by
  have h := over_flight hg (hi.mono fun hi => (Gate.mem_links.mp hi).1) n
  let c : ℋ Cell := Cell.flight (g.port i) n
  apply Scale.TrSimilar.symm
  apply (hg.sends hi).core_bridge.mpr
  change K.TrSimilar _ ((g.sends i).priced (c.out r.lf (r.loading c) i))
  evrw [Run.loading_gate r h]
  exact e.eqn hg n hi

theorem journal_print (p : Printer k j g i) (n : ℋ ℤ) :
    K.TrSimilar ((Cell.flight (g.port i) n).give (r.journal (Cell.flight (g.port i) n) .act) i)
      ((Cell.print k n).take (r.journal (Cell.print k n) .act) j) := by
  have h : OverPrint (.print k n) k := ⟨Ev.all trivial, Ev.all rfl⟩
  have t := e.journal_intro h.ok (Ev.all rfl) j p.input
  exact (Scale.TrSimilar.of_eq (Run.feeds_print r h p)).trans t.symm

private theorem matches_on (P : Zone → Prop)
    (join : ∀ s : ℋ Socket, Live s → Ev (P s.zone) → K.TSimilar (r.take s) (r.give s))
    (c d : ℋ Cell) (i j : ℋ Addr) (he : Ev (c.Edge i d j)) :
    Ev (P c.zone) → K.TrSimilar (c.give (r.journal c .act) i) (d.take (r.journal d .act) j) := by
  refine edge_cases (fun c i d j => Ev (P c.zone) →
    K.TrSimilar (c.give (r.journal c .act) i) (d.take (r.journal d .act) j)) ?_ ?_ ?_ ?_ he
  · intro _ _ _ _ _ _ _ _ h ec ei ed ej
    evrw [← ec, ← ei, ← ed, ← ej]
    exact h
  · intro d j hd hl hj _
    exact (e.journal_leg hd hl).1 j hj
  · intro i j g g' hg hi hg' hj eq n hp
    apply (e.journal_socket_give hg hi n).trans
    refine Scale.TrSimilar.trans ?_ (e.journal_socket_take hg' hj _).symm
    evrw [← eq]
    have f := over_flight hg (hi.mono fun hi => (Gate.mem_links.mp hi).1) n
    evrw [f.zone] at hp
    have hz : Ev (P (g.sends i).zone) := by
      evt [hg.discipline, hi, hp] with d hi hp
      rwa [(d.output i hi).zone]
    have live := hg.sends hi
    exact live.core_sim_raw (join _ live hz _).symm
  · intro _ _ _ _ p n _
    exact e.journal_print p n

theorem journal_matches (join : ∀ s : ℋ Socket, Live s → K.TSimilar (r.take s) (r.give s)) :
    Matches (fun c => r.journal c .act) :=
  fun _ _ _ _ he => e.matches_on (fun _ => True) (fun s h _ => join s h) _ _ _ _ he (Ev.all trivial)

private theorem journal_send : MatchesSend (fun c => r.journal c .act) := by
  intro c d i j he
  apply e.matches_on (fun z => ∃ k, z = .send k) _ _ _ _ _ he
  intro s live hz
  apply e.join live
  evt [hz, live.emit] with hz h
  obtain ⟨k, hz⟩ := hz
  rintro (cut | ⟨hb, _⟩)
  · have v := h.cut cut
    rw [hz] at v
    rcases v with (h | h) | h <;> cases h
  · rw [hz] at hb; cases hb

/-- Comparison leg channel vanishes for a non-bank emitted port. -/
theorem cmp_new_null (hg : OnBoard g) (hi : Ev (i ∈ g.outs)) (hz : Ev (g.zone ≠ .bank))
    (n : ℋ ℤ) :
    FedEq (Cell.flight (g.port i) n).inputs (r.reference (Cell.flight (g.port i) n)) 0 := by
  have h := over_flight hg hi n
  intro j hj
  evrw [Cell.flight_input_eq hj]
  have hb := PriceCells.cmp_null (e.core_data hg n) hz n hi
  unfold Run.reference
  evrw [Run.loading_gate r h]
  simpa only [Scale.TrSimilar, Pi.zero_apply, sub_zero] using! hb

theorem cmp_journal_null (hc : Ev c.Ok) (hu : FedEq c.inputs (r.reference c) 0) :
    (Cell.view c).EnvNull carrier (r.journal c .cmp) := by
  change (Cell.view c).EnvNull _ (c.run _ _ .cmp)
  simp only [Cell.run_cmp]
  exact Cell.raw_null_of_feed hc e.beamLF (e.running hc).cmp hu

private theorem weak_take (hc : Ev c.Ok) (hl : Ev (c.leg = none)) (hi : Ev (i ∈ c.inputs))
    (hw : Ev (c.strong i = false)) :
    K.TrSimilar (c.take (r.journal c .cmp) i) 0 := by
  apply (e.journal_intro_cmp hc hl i hi).trans
  apply Scale.TrSimilar.of_eq
  evt [hw]
  simp only [Cell.pumps, hw, Bool.false_eq_true, ↓reduceIte]

private theorem weak_join {d : ℋ Cell} {n : ℋ ℤ}
    (he : Ev ((Cell.flight (g.port i) n).Edge i d j))
    (hg : OnBoard g) (hi : Ev (i ∈ g.outs)) (hz : Ev (g.zone ≠ .bank))
    (hl : Ev (d.leg = none)) (hw : Ev (d.strong j = false)) :
    K.TrSimilar
      ((Cell.flight (g.port i) n).give (r.journal (Cell.flight (g.port i) n) .cmp) i)
      (d.take (r.journal d .cmp) j) := by
  have hc := (over_flight hg hi n).ok
  have g0 := Cell.give_zero hc (e.cmp_journal_null hc (e.cmp_new_null hg hi hz n))
  exact (g0 i (he.mono fun e => e.slot)).trans
    (e.weak_take (he.mono fun e => e.dst) hl (he.mono fun e => e.input) hw).symm

private theorem comparison_send : MatchesSend (fun c => r.journal c .cmp) := by
  intro c d i j he
  refine edge_cases (fun c i d j => Ev (∃ k, c.zone = .send k) →
    K.TrSimilar (c.give (r.journal c .cmp) i) (d.take (r.journal d .cmp) j)) ?_ ?_ ?_ ?_ he
  · intro _ _ _ _ _ _ _ _ h ec ei ed ej
    evrw [← ec, ← ei, ← ed, ← ej]
    exact h
  · intro d j hd hl hj _
    exact (e.journal_leg hd hl).2 j hj
  · intro i j g g' hg hi hg' hj eq n hp
    have ho := hi.mono fun hi => (Gate.mem_links.mp hi).1
    have hz : Ev (g.zone ≠ .bank) := by
      evt [hp, (over_flight hg ho n).zone] with hp e
      obtain ⟨k, hk⟩ := hp
      rw [← e, hk]; simp
    refine e.weak_join (edge_link hg hi hg' hj eq n) hg ho hz (Ev.all rfl) ?_
    evt [(over_gate hg' (n + g.shift i)).strong, eq, hg.discipline, hi, hz] with s eq d hi hz
    rw [s j, ← eq]
    exact Bool.eq_false_iff.mpr (hz ∘ (d.output i hi).strong)
  · intro _ _ _ _ p n _
    refine e.weak_join (p.edge n) p.gate p.output ?_ (Ev.all rfl) (Ev.all rfl)
    evt [p.zone] with hz
    rw [hz]; simp

theorem logged : Logged x r.lf r.journal :=
  ⟨e.beamLF, fun _ => e.computed, e.journal_send, e.comparison_send⟩

end Exec
end Fifth
end

section
namespace Ep.RefTime.Agrees

variable [Epoch] [BeamOK] {F : Type} [NormedAddCommGroup F] {τ : RefTime}
  {f f' : ℋ (X 4 → F)}

private theorem lf_of_root {v : ℋ Vertex} {n : ℋ ℤ} {x : ℋ (X 4)}
    (h : (rootView v n).has x) : lfView.has x :=
  let ⟨_, _, hv⟩ := h
  (Cell.view_sub _ _ hv).1

theorem equip_root (hf : τ.Agrees lfView f f') {v : ℋ Vertex} {n : ℋ ℤ} :
    τ.Agrees (rootView v n) f f' :=
  hf.mono fun _ => lf_of_root

theorem equip_views (hf : τ.Agrees lfView f f') {P : Fifth.Gate → Prop} :
    τ.Agrees (gateViews P) f f' :=
  hf.mono fun _ h => let ⟨_, _, _, _, hx⟩ := h; lf_of_root hx

end Ep.RefTime.Agrees
end

section
namespace Fifth.Exec
open Ep

variable [Epoch] [BeamOK] [PriceCells]
  {x : ℝ} {r r' : ℋ Run} {c : ℋ Cell} {g : ℋ Gate} {τ : RefTime}
  (e : Exec x r) (e' : Exec x r')

/-! ## Locality -/

section
variable (hf : τ.Agrees lfView r.lf r'.lf)
    (ht : ∀ s : ℋ Socket, Live s → τ.TSync (r.take s) (r'.take s))
include ht

omit [PriceCells] in
private theorem loading_sync_gate (h : OverGate c g) (hp : τ.has (mark c.ep)) :
    FedEq c.root.inputs (r.loading c) (r'.loading (c.shift τ.epochs)) := by
  evrw [h.inputs, Run.loading_gate r h, Run.loading_gate r' (h.shift τ.epochs)]
  exact h.gate.core_sim fun _ hi => ht _ (h.gate.consumes hi) _ hp

include e e' hf

theorem loading_sync (hc : Ev c.Ok) (hp : τ.has (mark c.ep)) :
    FedEq c.root.inputs (r.loading c) (r'.loading (c.shift τ.epochs)) := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · exact loading_sync_gate ht h hp
  intro j hj
  obtain ⟨g, i, p⟩ := h.printer hj
  let d : ℋ Cell := Cell.flight (g.port i) c.ep
  have edge := p.edge c.ep
  have hd : OverGate d g := over_flight p.gate p.output _
  have ep : Ev (d.outEp = c.ep) := edge.mono fun e => e.epoch
  have past : τ.has (mark d.outEp) := by evrw [ep]; exact hp
  have z := (e.running hd.ok).output_eq hf.equip_root (loading_sync_gate ht hd)
    (e'.running (hd.shift τ.epochs).ok) past i (edge.mono fun e => e.slot)
  exact z.congr (Run.feeds_print r h p) (Run.feeds_print r' (h.shift τ.epochs) p)

theorem journal_sync (hc : Ev c.Ok) (tag : FieldTag) :
    EntrySync (Cell.view c) τ (r.journal c tag) (r'.journal (c.shift τ.epochs) tag) :=
  (e.running hc).sync hf.equip_root (e.loading_sync e' hf ht hc) (e'.running hc) tag

end

omit [PriceCells] in
theorem pumped_case (hc : Ev c.Ok) :
    (∃ g, OverGate c g ∧ Ev g.Pumped) ∨ Ev (∀ i ∈ c.root.inputs, c.strong i = false) := by
  rcases over_cases hc with ⟨g, h⟩ | ⟨k, h⟩
  · by_cases p : Ev g.Pumped
    · exact .inl ⟨_, h, p⟩
    right
    evt [Ev.not_iff.mpr p, h.inputs, h.strong] with hp hi hs
    rw [hi]
    intro i hi
    rw [hs i]
    exact Bool.eq_false_iff.mpr fun a => hp (.inr ⟨_, hi, a⟩)
  · exact .inr (h.strong.mono fun h i _ => h i)

include e

theorem reference_null (hc : Ev c.Ok)
    (w : Ev (∀ i ∈ c.root.inputs, c.strong i = false)) :
    FedEq c.inputs (r.reference c) 0 := by
  apply (e.running hc).use_cmp_null
  intro i hi
  apply Scale.TrSimilar.of_eq
  evt [w, hi]
  simp only [Cell.pumps, w i hi, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]

private theorem comparison_negl (hc : Ev c.Ok)
    (w : Ev (∀ i ∈ c.root.inputs, c.strong i = false))
    {q : ℋ Far.Charge} (hq : Ev (q ∈ carrier.charges))
    {y : ℋ (X 4)} (hy : (Cell.view c).has y) :
    K.Negl (r.journal c .cmp q y) :=
  fun b => (View.bd_bare (d := Cell.view c)).mp
    ((e.cmp_journal_null hc (e.reference_null hc w) q hq).bd b) y hy

include e'

theorem journal_cmp_sync (hc : Ev c.Ok) (hf : τ.Agrees strongView r.lf r'.lf)
    (ht : ∀ s : ℋ Socket, Live s → Ev (s.strong = true) → τ.TSync (r.take s) (r'.take s)) :
    EntrySync (Cell.view c) τ (r.journal c .cmp) (r'.journal (c.shift τ.epochs) .cmp) := by
  rcases pumped_case hc with ⟨g, h, p⟩ | w
  · refine (e.running hc).cmp_sync (e'.running hc) (hf.mono ?_) ?_
    · rintro y ⟨d, hd, hy⟩
      evrw [h.vertex] at hd
      exact ⟨g, h.gate, p, c.ep, d, hd, hy⟩
    intro hp
    change FedEq _ (c.pumps (r.loading c)) (c.pumps (r'.loading (c.shift τ.epochs)))
    evrw [Run.loading_gate r h, Run.loading_gate r' (h.shift τ.epochs), h.inputs]
    intro i hi
    rcases socket_strength_cases (g.consumes i) with s | w
    · have live := h.gate.consumes hi
      evrw [h.strong_keep s (g.unprice (r.input g c.ep)),
        h.strong_keep s (g.unprice (r'.input g (c.shift τ.epochs).ep))]
      exact live.core_sim_raw (ht _ live s _ hp)
    · exact (Scale.TrSimilar.of_eq (h.weak_zero w _)).trans
        (Scale.TrSimilar.of_eq (h.weak_zero w _)).symm
  · intro q hq y hy _
    exact (e.comparison_negl hc w hq hy).sub
      (e'.comparison_negl (c := c.shift τ.epochs) hc w hq ((Cell.view_shift τ.epochs).mpr hy))

end Fifth.Exec
end

/-! ## Open sockets -/

section
namespace Ep
open Fifth

variable [Epoch]

/-- Standing assumptions for operating the plant. -/
class Powered : Prop extends BeamOK, Assembled, PriceCells, Firing

namespace PlantOps

theorem jack_zone (i : Bus.Out) : (jack i).zone = .bus := by cases i <;> rfl

theorem jack_injective : Function.Injective jack := by
  rintro (i | i) (j | j) h
  · rw [memSock_injective h]
  · exact (memSock_ne_driveSock _ _ h).elim
  · exact (memSock_ne_driveSock _ _ h.symm).elim
  · rw [driveSock_injective h]

theorem cuts_jack [Cur] (W : Witness) (f : LF) (d : Cuts)
    (i : Bus.Out) (hi : used i) :
    plantCuts W f d (jack i) = K.val ^ (-derating) • d i := by
  have h : ∃ j, used j ∧ jack i = jack j := ⟨_, hi, rfl⟩
  rw [plantCuts, dite_eq_left h, ← jack_injective h.choose_spec.2]

variable {s : ℋ Socket}

theorem cuts_plug {z : Zone} (hz : z.Supply) (hs : CutOf z layout s) :
    Ev (∀ W f d, plantCuts W f d s = W f s) := by
  evt [hs]
  intro W f d
  rw [plantCuts, dite_eq_right]
  rintro ⟨i, _, e⟩
  rw [← hs.2.2, e, jack_zone] at hz
  rcases hz with a | a <;> cases a

variable [Powered]

theorem open_jack {i : ℋ Bus.Out} (hi : Ev (used i)) : OpenSocket (jack i) := by
  have h : Ev (jack i ∈ layout.gives ∧ (jack i).Open) := by
    evt [partition, hi] with p hi
    generalize i = o at *
    cases o with
    | inl j => exact ⟨p.mem j, .inl rfl⟩
    | inr j =>
      obtain ⟨a, b⟩ := p.drive_iff.mp (driveList_mem hi)
      exact ⟨a, .inr b⟩
  exact Ev.and_iff.mp h

theorem open_cases (ho : OpenSocket s) :
    CutOf .bank layout s ∨ CutOf .dac layout s ∨
    ∃ i : ℋ Bus.Out, Ev (used i) ∧ Ev (s = jack i) := by
  have h : Ev (s.Osc ∨ ∃ i, used i ∧ s = jack i) := by
    evt [partition, ho.1, ho.2] with p live open_
    rcases open_ with cut | drive
    · rcases p.cut live cut with h | h
      · exact .inl h
      · obtain ⟨i, e⟩ := mem_memList.mp h
        exact .inr ⟨.inl i, trivial, e.symm⟩
    · obtain ⟨i, hi, e⟩ := mem_driveList.mp (p.drive_iff.mpr ⟨live, drive⟩)
      exact .inr ⟨.inr i, hi, e.symm⟩
  rw [Ev.or_iff, Ev.exists_iff] at h
  rcases h with osc | ⟨i, h⟩
  · obtain ⟨cut, hz⟩ := Ev.and_iff.mp osc
    rcases Ev.or_iff.mp hz with hb | hd
    · exact .inl (Ev.and ho.1 (Ev.and cut hb))
    · exact .inr (.inl (Ev.and ho.1 (Ev.and cut hd)))
  · exact .inr (.inr ⟨i, Ev.and_iff.mp h⟩)

/-- External jack, actual take as prescribed (scaled). -/
theorem take_jack {i : ℋ Bus.Out} (hi : Ev (used i)) :
    Ev (∀ W f d, (plantRun W f d).take (jack i) = K.val ^ (-derating) • d i) := by
  evt [hi, (open_jack hi).2] with hi ho
  intro W f d
  rw [plantRun, take_fire _ _ _ ho, cuts_jack _ _ _ _ hi]

omit [Powered] in
theorem take_plug {z : Zone} (hz : z.Supply) (hs : CutOf z layout s) :
    Ev (∀ W f d, (plantRun W f d).take s = W f s) := by
  evt [(hs.openSocket .all).2, cuts_plug hz hs] with ho e
  intro W f d
  rw [plantRun, take_fire _ _ _ ho, e]

end PlantOps

/-! ## Operating on the disk -/

open PlantOps
variable [Powered] {x : ℝ} {W : ℋ Witness}

namespace PlantOK
variable {f : ℋ LF} {d : ℋ Cuts}
  (h : PlantOK x W f d)
include h

theorem disk_top : PlantOK 0.051 W f d :=
  ⟨h.cert, core_cap, View.Band.mono h.lf le_rfl h.cap.2 le_rfl,
   fun i => (h.cuts i).mono h.cap.2 le_rfl⟩

theorem disk_dac : Zone.dac.Good f := h.disk_top.lf

theorem disk_bank : Zone.bank.Good f := h.disk_dac.bank

theorem disk_input : InputOK x f (plantCuts W f d) := by
  refine ⟨h.cap, View.Band.mono h.lf le_rfl le_rfl (by shop), ?_⟩
  intro s ho
  rcases open_cases ho with cut | cut | ⟨i, hi, e⟩
  · have good : LFGood x 1.005 f := View.Band.mono h.lf le_rfl le_rfl (by shop)
    have hx : FineCap x := ⟨le_trans (by shop) h.cap.1, h.cap.2⟩
    refine ((h.cert.bank.ok hx good s cut).mono le_rfl (by shop)).congr ?_
    exact (cuts_plug (.inl rfl) cut).mono fun e => (e _ _ _).symm
  · refine ((h.cert.dac.ok h.cap h.lf s cut).mono le_rfl (by shop)).congr ?_
    exact (cuts_plug (.inr rfl) cut).mono fun e => (e _ _ _).symm
  · evrw [e]
    refine (((h.cuts i).smul (K.pow_mag (-derating)).1).mono le_rfl ?_).congr ?_
    · shop
    · evt [hi]
      exact (cuts_jack W f d i hi).symm

theorem disk_exec : Exec x (plantRun W f d) :=
  Firing.exec h.disk_input

theorem disk_supply : HasSupply layout W (plantRun W f d) :=
  ⟨⟨h.disk_top.disk_exec, h.disk_dac,
     fun _ _ cut => .of_eq ((take_plug (.inl rfl) cut).mono fun e => e _ _ _)⟩,
    fun _ cut => .of_eq ((take_plug (.inr rfl) cut).mono fun e => e _ _ _)⟩

theorem disk_join {s : ℋ Socket} (hs : Live s) (hne : Ev (¬∃ i, used i ∧ s = jack i)) :
    K.TSimilar ((plantRun W f d).take s) ((plantRun W f d).give s) := by
  by_cases ho : Ev s.Open
  · rcases open_cases ⟨hs, ho⟩ with c | c | ⟨i, hi, e⟩
    · exact h.cert.bank.closes h.disk_supply.bank _ c
    · exact h.cert.dac.closes h.disk_supply _ c
    · exact ((Ev.not_iff.mp hne)
        (Ev.of_ex ⟨i, hi.and e⟩)).elim
  · exact h.disk_exec.join hs (Ev.not_iff.mpr ho)

theorem disk_reply : Cuts.OK x (-derating-runBudget) (plantRun W f d).reply := by
  intro i
  by_cases hi : Ev (used i)
  · have g := h.disk_exec.give (open_jack hi).1
    refine ((g.smul (K.pow_mag derating).1).mono le_rfl (by shop)).congr ?_
    evt [hi]
    exact (ite_eq_left hi).symm
  · refine TapeOK.zero.congr ?_
    evt [Ev.not_iff.mpr hi] with hi
    exact (ite_eq_right hi).symm

theorem disk_stats : PlantStats x W f d :=
  ⟨h.disk_exec, h.disk_supply, h.disk_reply, h.disk_join,
   fun hc hp => h.disk_exec.residue_band hc (.inl hp)⟩

end PlantOK

theorem PlantOps.plots {m : PlotKind} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → Cuts)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → PlantOK x W (f t) (d t))
    (hf : lfView.Plot m f)
    (hd : ∀ o : ℋ Bus.Out, K.TPlots m (fun t => d t o)) :
    PlantPlots m (fun t => plantRun W (f t) (d t)) := by
  have cert := (h _ .one).cert
  let r : ℋ (ℝ → Run) := fun t => plantRun W (f t) (d t)
  have e : ∀ t : ℋ ℝ, K.PlotDom m t → Exec x (r t) := fun t ht => (h t ht).disk_exec
  have p : RunPlots m r := by
    refine Firing.plots e hf ?_
    intro s ho
    rcases open_cases ho with cut | cut | ⟨i, hi, eq⟩
    · exact (cert.bank.plots (fun t ht => (h t ht).disk_bank) hf _ cut).congr fun _ _ =>
        (take_plug (.inl rfl) cut).mono fun q => (q _ _ _).symm
    · exact (cert.dac.plots (fun t ht => (h t ht).disk_dac) hf _ cut).congr fun _ _ =>
        (take_plug (.inr rfl) cut).mono fun q => (q _ _ _).symm
    · evrw [eq]
      exact ((hd i).smul (.const_bd (K.pow_mag (-derating)).1)).congr fun _ _ =>
        (take_jack hi).mono fun q => (q _ _ _).symm
  refine ⟨p, ?_, fun hc => p.journal_cell e hc, fun hc => p.residue_cell e hc⟩
  intro i
  by_cases hi : Ev (used i)
  · refine ((p.give (open_jack hi).1).smul (.const_bd (K.pow_mag derating).1)).congr ?_
    intro _ _
    evt [hi]
    exact (ite_eq_left hi).symm
  · refine Scale.TPlots.zero.congr ?_
    intro _ _
    evt [Ev.not_iff.mpr hi] with hi
    exact (ite_eq_right hi).symm

namespace PlantOps
open Zoom

private theorem arc_difference {r : ℋ (ℝ → Run)}
    (e : ∀ t : ℋ ℝ, UnitArg t → Exec x (r t))
    (b : ∀ t : ℋ ℝ, UnitArg t → Cuts.OK x (-derating-runBudget) (r t).reply)
    (p : PlantPlots .arc r) (z : ℝ) :
    PlantDiff z (r (tiny z)) (r 0) := by
  constructor
  · intro s h i
    exact (difference_trace (p.take h i)
      (fun t ht => ((e t ht).take h i).safe.pays)).mono (by price)
  · intro s h i
    exact (difference_trace (p.give h i)
      (fun t ht => ((e t ht).give h i).safe.pays)).mono (by price)
  · intro i n
    exact (difference_trace (p.reply i n)
      (fun t ht => (b t ht i n).safe.pays)).mono (by price)
  · intro q c hc hq
    exact (difference_view (Cell.view c) (p.residue hc)
      (fun t ht => ((e t ht).residue_band hc (.inl hq)).bd)).mono (by price)

theorem lip {f f' : ℋ LF} {d d' : ℋ Cuts} {z : ℝ}
    (h : PlantOK x W f d) (h' : PlantOK x W f' d')
    (hf : lfView.Bd (-z-0.01*b) (f - f'))
    (hd : ∀ o : ℋ Bus.Out, K.TPays (z-derating) (d o - d' o)) :
    PlantDiff z (plantRun W f d) (plantRun W f' d') := by
  have ok : ∀ t : ℋ ℝ, UnitArg t → PlantOK x W (line z f f' t) (line z d d' t) := by
    intro t ht
    exact ⟨h.cert, h.cap, line_lf h.lf h'.lf (hf.mono (by price)) ht,
      fun o i => line_trace (h.cuts o i) (h'.cuts o i) ((hd o i).mono (by price)) ht⟩
  have p := plots (m := .arc) ok (plot_lf h.lf h'.lf z)
    (fun o i => plot_trace (h.cuts o i).safe (h'.cuts o i).safe z)
  simpa only [line_tiny, line_zero] using arc_difference
    (fun t ht => (ok t ht).disk_exec) (fun t ht => (ok t ht).disk_reply) p z

theorem supply : SupplyKit :=
  ⟨open_jack, fun W f d _ hi => (take_jack hi).mono fun e => e W f d,
   PlantOK.disk_stats, plots, lip⟩

end PlantOps

end Ep
end

/-! ## Locality on predecessor-closed zone sets -/

section
namespace Ep.PlantOps
open Fifth

/-- A set of zones closed under possible predecessors. -/
@[expose] def Initial (p : Zone → Prop) : Prop :=
  ∀ ⦃x y⦄, p y → x.To y → p x

theorem Initial.all : Initial (fun _ => True) := fun _ _ _ _ => trivial

theorem Initial.bank : Initial (· = .bank) := by
  rintro (_ | _ | _ | _) _ rfl <;> simp [Zone.To]

theorem Initial.supply : Initial Zone.Supply := by
  rintro (_ | _ | _ | _) _ (rfl | rfl) <;> simp [Zone.To, Zone.Supply]

theorem Initial.bus : Initial (fun z => z.Sub .bus) := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [Zone.To, Zone.Sub]

variable [Epoch] [Powered] {p : Zone → Prop}

/-- Propagate predicates on a zone prefix. -/
theorem propagate (init : Initial p)
    (take give : (ℋ Socket) → Prop)
    (congr : ∀ s s' : ℋ Socket, give s → Ev (s = s') → give s')
    (base : ∀ s : ℋ Socket, Ev (p s.zone) → OpenSocket s → take s)
    (step : ∀ g : ℋ Gate, Ev (p g.zone) → OnBoard g →
      (∀ i : ℋ Addr, Ev (i ∈ g.ins) → take (g.consumes i)) →
      ∀ i : ℋ Addr, Ev (i ∈ g.links) → give (g.sends i))
    (wire : ∀ s : ℋ Socket, Live s → Ev (¬s.Open) → give s → take s)
    (s : ℋ Socket) (hs : Live s) (hz : Ev (p s.zone)) : take s ∧ give s := by
  obtain ⟨t, g⟩ := Installed.all.propagate (fun s => Ev (p s.zone) → take s)
    (fun s => Ev (p s.zone) → give s) (fun s h z => base s z (Boundary.whole.mp h)) (by
      intro g hg t i hi s eq z
      have d := OnBoard.discipline hg
      have gz : Ev (p g.zone) := by
        evt [d, hi, eq, z]
        rwa [← (d.output _ hi).zone, eq]
      refine congr _ _ (step g gz hg ?_ i hi) eq
      intro j hj
      apply t j hj
      evt [d, gz, hj]
      exact init gz (d.input _ hj).allowed)
    (fun s _ h o u z => wire s h o (u z))
  exact ⟨t s hs.taken hz, g s hs hz⟩

variable {τ : RefTime}

theorem sync_on (init : Initial p) {r r' : ℋ Run}
    (e : Exec 0.051 r) (e' : Exec 0.051 r')
    (agree : ∀ g : ℋ Gate, OnBoard g → Ev (p g.zone) → SyncStep τ g r.lf r'.lf)
    (sync : ∀ s : ℋ Socket, OpenSocket s → Ev (p s.zone) → τ.TSync (r.take s) (r'.take s))
    (s : ℋ Socket) (hs : Live s) (hz : Ev (p s.zone)) :
    τ.TSync (r.take s) (r'.take s) ∧ τ.TSync (r.give s) (r'.give s) := by
  refine propagate init (fun s => τ.TSync (r.take s) (r'.take s))
    (fun s => τ.TSync (r.give s) (r'.give s)) ?_ (fun s z o => sync s o z) ?_
    (fun _ l o u => u.of_similar (e.join l o).symm (e'.join l o).symm) s hs hz
  · intro _ _ h eq
    evrw [← eq]
    exact h
  intro g z hg t i hi
  exact (agree g hg z).give_tape e e' hg t hi

omit [Epoch] [Powered] in
private theorem sub_to_holder {z z' : Zone} (hz : z'.Supply) (h : z.Sub z') : z.To z' := by
  cases z <;> rcases hz with rfl | rfl <;> simp_all [Zone.To, Zone.Sub]

variable {x y : ℝ} {W : ℋ Witness} {f f' : ℋ LF} {d d' : ℋ Cuts}
    (h : PlantOK x W f d) (h' : PlantOK y W f' d') (batch : τ.Batch)
include h h' batch

/-- Locality given LF on these step views and (if bus included)
external cuts. Apply `sync_on`: oscillator witnesses synchronize. -/
theorem local_sync (init : Initial p)
    (hf : τ.Agrees (gateViews fun g => p g.zone) f f')
    (hd : p .bus → Cuts.Sync τ d d')
    (s : ℋ Socket) (hs : Live s) (hz : Ev (p s.zone)) :
    τ.TSync ((plantRun W f d).take s) ((plantRun W f' d').take s) ∧
    τ.TSync ((plantRun W f d).give s) ((plantRun W f' d').give s) := by
  have e := h.disk_top.disk_exec
  have e' := h'.disk_top.disk_exec
  have a (g : ℋ Gate) (hg : OnBoard g) (pg : Ev (p g.zone)) :
      SyncStep τ g f f' :=
    Firing.agree hg e.good e'.good (fun n => hf.mono fun _ hx => ⟨g, hg, pg, n, hx⟩)
  have agrees (z : Zone) (hz : z.Supply) (pz : p z) : z.Agrees τ f f' :=
    fun g hg hgz => a g hg (hgz.mono fun h => init pz (sub_to_holder hz h))
  refine sync_on init e e' a ?_ s hs hz
  intro s o ps
  have of_cut (z : Zone) (hz : z.Supply) (cut : CutOf z layout s)
      (cert : PlugCert z layout W) (u : z.Good f) (u' : z.Good f') :
      τ.TSync ((plantRun W f d).take s) ((plantRun W f' d').take s) := by
    have pz : p z := Ev.const_iff.mp (by evt [cut, ps]; rwa [← cut.2.2])
    have eq := take_plug hz cut
    exact (cert.sync u u' τ (fun _ => batch) (agrees z hz pz) _ cut).congr
      (eq.mono fun e => (e _ _ _).symm)
      (eq.mono fun e => (e _ _ _).symm)
  rcases open_cases o with c | c | ⟨i, hi, eq⟩
  · exact of_cut _ (.inl rfl) c h.cert.bank h.disk_bank h'.disk_bank
  · exact of_cut _ (.inr rfl) c h.cert.dac h.disk_dac h'.disk_dac
  · have pb : p .bus := Ev.const_iff.mp (by
      evt [eq, ps]
      rwa [eq, jack_zone] at ps)
    evrw [eq]
    have eq := take_jack hi
    suffices sy : τ.TSync (K.val ^ (-derating) • d i) (K.val ^ (-derating) • d' i) from
      sy.congr (eq.mono fun e => (e _ _ _).symm) (eq.mono fun e => (e _ _ _).symm)
    intro n hp
    simp only [Pi.smul_apply]
    exact (hd pb i n hp).smul (K.pow_mag (-derating)).1.modt

theorem sync_reply (hf : τ.Agrees busView f f') (hd : Cuts.Sync τ d d') :
    Cuts.Sync τ (plantRun W f d).reply (plantRun W f' d').reply := by
  intro i n hp
  by_cases hi : Ev (used i)
  · have z : Ev ((jack i).zone.Sub .bus) := by evt []; rw [jack_zone]; rfl
    have g := (local_sync h h' batch .bus hf (fun _ => hd) _ (open_jack hi).1 z).2 n hp
    refine (g.smul (K.pow_mag derating).1.modt).congr ?_ ?_ <;>
      (evt [hi]; rw [Run.reply, ite_eq_left hi, Pi.smul_apply])
  · apply Scale.TrSimilar.of_eq
    evt [Ev.not_iff.mpr hi] with hi
    simp only [Run.reply, ite_eq_right hi, Pi.zero_apply]

theorem sync_full (hf : τ.Agrees lfView f f') (hd : Cuts.Sync τ d d')
    {c : ℋ Cell} (hc : Ev c.Ok) (tag : FieldTag) :
    EntrySync (Cell.view c) τ ((plantRun W f d).journal c tag)
      ((plantRun W f' d').journal (c.shift τ.epochs) tag) :=
  h.disk_top.disk_exec.journal_sync h'.disk_top.disk_exec hf
    (fun s hs => (local_sync h h' batch .all hf.equip_views (fun _ => hd) s hs (Ev.all trivial)).1)
    hc tag

theorem sync_strong (hf : τ.Agrees strongView f f')
    {c : ℋ Cell} (hc : Ev c.Ok) :
    EntrySync (Cell.view c) τ ((plantRun W f d).journal c .cmp)
      ((plantRun W f' d').journal (c.shift τ.epochs) .cmp) := by
  apply h.disk_top.disk_exec.journal_cmp_sync h'.disk_top.disk_exec hc hf
  intro s hs st
  have z := (hs.emit.and st).mono fun h => h.1.strong h.2
  have ha : τ.Agrees (gateViews fun g => g.zone = .bank) f f' := by
    apply hf.mono
    rintro y ⟨g, hg, hz, n, hy⟩
    exact ⟨g, hg, hz.mono fun z => .inl z, n, hy⟩
  exact (local_sync h h' batch .bank ha (fun e => by cases e) s hs z).1

end Ep.PlantOps
end

namespace Ep
open scoped Tactic.Generic

theorem powered : Usually Powered := by
  generic e =>
    exact { (demand% beamOK), (demand% assembled), (demand% Fifth.priceCells),
      (demand% Fifth.firing) with }

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
