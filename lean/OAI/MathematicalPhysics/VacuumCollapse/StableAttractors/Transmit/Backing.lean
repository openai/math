module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Program
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Backing the planner

The theorem `txBase` connects the station and board constructions
to the planner and its backdrop assumptions (`TxBase`). In particular
we record regular convergence to a vacuum model, and good geometry
of active gate pairs in both the optics and the district used for
wire layout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic

open Ep Filter Topology
open scoped Cache SpaceMemo

namespace Setup

variable [Epoch]

open Cyl in
theorem vacuum [cfg.Ready] [StationBounds] (h : flatStation.Good)
    (r : flatStation.Roomy design) (τ : ℝ) {x : X 4} (hx : x ∈ district.region) :
    ric (physical flatI τ) x = 0 := by
  have tube_mem {y} (hy : y ∈ district.region) : y ∈ tube 1 :=
    ((r.wide.region y (subset_closure hy)).1.trans (by norm_num)).le
  have g := h.bg.geometry.geo
  have same := CoreModel.wide_eq StationBounds.flat_good g.pos g.periodic .inner
  have he : physical flatI τ =ᶠ[𝓝 x]
      Real.exp (2*τ) • phys ell flatStation.G .inner := by
    filter_upwards [r.wide.ok.isOpen.mem_nhds hx] with y hy
    show Real.exp _ • flatI y =
      Real.exp (2*τ) • Real.exp (2*(-y 0)) • flatStation.G .inner y
    rw [smul_smul, ← Real.exp_add, ← same (tube_mem hy), ← mul_add]
    rfl
  rw [ric_congr he, ric_smul (Real.exp_ne_zero _)]
  exact h.bg.vacuum .inner (tube_mem hx) (by simp)

theorem periodic (h : district.Periodic Δ) (k : ℤ) : district.Periodic (mark k) :=
  ⟨by simpa [mark] using h.line.zsmul k, Cyl.Periodic.int_mul h.region k,
    Cyl.Periodic.int_mul h.corridor k, Cyl.Periodic.int_mul h.rulings k⟩

public theorem outlets_spec [Cur] : ∀ p, p ∈ outlets ↔ board.IsWire p := by
  classical
  refine Classical.epsilon_spec (p := fun s : Finset Port =>
    ∀ p, p ∈ s ↔ board.IsWire p) ⟨board.ports.filter board.IsWire, ?_⟩
  exact fun p => Finset.mem_filter.trans (and_iff_right_of_imp
    fun h => Board.mem_ports.mpr h.out.port)

theorem gate_event [Cur] {p : Port} (time : (seat p.gate).x 0 = gateTime) :
    (gate p).event = (seat p.gate).x := by
  change X.cons gateTime (X.tail _) = _
  rw [← time, X.cons_tail]

theorem gateReady [Cur] {p : Port} (hp : board.HasPort p)
    {C} (s : SeatSpecs C) : GateReady p := by
  let a := seat p.gate
  have time := s.time hp.gate
  have c := s.coframe hp.gate
  have l := (s.label hp).1
  refine ⟨hp, time, ⟨rfl, ?_, a.frame_time c l, a.frame_det c l, ?_⟩⟩
  · rw [gate_event time]
    exact a.nullFrame c l
  · rw [gate_event time]
    exact congrArg X.tail (a.frame_cov c l).symm

theorem access [Seated] [Backdrop] (hd : district.Ok flatI)
    {p : ℋ Port} (hp : Ev (board.Regular p)) : Access p := by
  have hg := hp.mono fun h => h.1.gate
  obtain ⟨_, _, s⟩ := Seated.specs
  have ready : Ev (GateReady p) :=
    (hp.and s).mono fun h => gateReady h.1.1 h.2
  refine ⟨ready, ?_⟩
  obtain ⟨F, hF, n, t, d, inD⟩ := Seated.frame_cv hp
  have col : Cv ((seat p.gate).frame (optic.label p) |>.tp 0) (F.tp 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) _
  have hx := Seated.center_cv hg
  have met := (Backdrop.metric.cv hx).val
  let P := X.tail ((flatI site).mv (F.tp 0))
  have cp : Cv (gate p).z.2 P := by
    refine (X.continuous_tail.continuousAt.tendsto.comp
      (Mat.smooth_mv.continuous.continuousAt.tendsto.comp (met.prodMk_nhds col))).congr' ?_
    exact ready.mono fun h => by
      show _ = (gate p).z.2
      rw [h.raw.lower, gate_event h.time]
      rfl
  let e : Endpt := ((gateTime, F, 0), X.tail site, P)
  refine ⟨e, (tendsto_const_nhds.prodMk_nhds
    (hF.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
    ((X.continuous_tail.continuousAt.tendsto.comp hx).prodMk_nhds cp), ?_⟩
  have evtEq : e.event = site := X.cons_tail _
  have onLine : e.event = district.event e.time := by
    rw [evtEq, site_eq, show e.time = design.time from gateTime_eq]
    rfl
  refine ⟨⟨rfl, ?_, t, d, ?_⟩, onLine, ?_, ?_⟩
  · rw [evtEq]; exact n
  · rw [evtEq]; rfl
  · change e.event ∈ _
    rw [onLine]
    exact hd.line _
  · change P ∈ district.corridor e.event
    rw [evtEq]
    exact inD

theorem active [Seated] [Backdrop] [Designed] (hd : district.Ok flatI)
    {p : ℋ Port} (hp : Ev (board.IsWire p)) : Active p := by
  have reg := hp.mono Board.IsWire.regular
  have reg' : Ev (board.Regular (board.dst p)) :=
    (hp.and board_wf).mono fun h => (h.1.dst h.2).regular h.2
  have tx := wire_tx p hp
  exact ⟨hp, access hd reg, access hd reg', tx.ok, tx.linear, tx.inverse, tx.offset,
    wire_delay p hp⟩

end Setup

public theorem txBase : Usually TxBase := by
  generic ep =>
    have : Seated := demand% seated
    have : Designed := demand% designed
    have : cfg.Ready := demand% ready
    have : StationBounds := demand% station_bounds
    have : Backdrop := demand% backdrop
    have h := demand% flatStation_good
    have r := demand% flatStation_roomy
    have per := demand% flatStation_period
    have hg : Ground flatI district maxSpan :=
      ⟨Backdrop.metric.limit,
        fun x => (Backdrop.metric.cv (tendsto_const_nhds (x := x))).reg,
        r.wide.ok, fun τ => Setup.vacuum h r τ, maxSpan_pos⟩
    refine ⟨hg, Backdrop.periodic, Backdrop.flat_periodic,
      Setup.periodic (per ▸ r.periodic), Backdrop.metric,
      ?_, Setup.active hg.district⟩
    apply ports_small.mono
    evt []
    exact Finset.card_le_card fun p hp =>
      Board.mem_ports.mpr ((Setup.outlets_spec p).mp hp).out.port

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
