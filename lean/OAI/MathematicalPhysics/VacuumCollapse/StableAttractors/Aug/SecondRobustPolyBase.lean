module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits

/-!
# Moderate jets at a polynomial host

Derive from low-field bounds the corresponding estimates on charts,
lab fields and effective settings, to use also in the linearization.
The epoch-wide argument needs no propagation: only the trace regularity,
global chart formula, and the fact that channel readings use at most first
derivatives, with effective data smooth as a function of spacetime.

For ordinary smooth solutions (in the Host class), we also discharge
the PolyBase hypotheses for any scale.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

open Extensions
open scoped Source.Config

open Set _root_.Filter ER
open scoped Topology Accelerate

variable {c : Source.Config} {K L : Scale} {s : Stage} {p : ℋ (Play c)}

namespace PolyBase

variable (h : PolyBase K s p)
include h

theorem evValid : Ev p.Valid :=
  h.stage.mono fun he => he.symm ▸ h.valid

theorem evSolves : Ev p.Solves :=
  h.candidate.mono fun hc => hc.solves

private theorem evCharts : Ev (p.Charts (mid c)) :=
  h.evSolves.mono fun hc => hc.charts

/-- Aligned metric estimates from the monitor. Use any larger
scale for subpower symbol estimates. -/
theorem G_sym (hL : L.Bd 0 K.val) {x : ℋ (X 4)} (hx : Ev (x ∈ s.D)) :
    L.g.Sym (watch c) p.G x 1 1 := by
  apply Gauge.Sym.of_one_cost
  · apply UCAt.of_ev
    evt [h.evSolves, h.stage, hx] with hs he hx
    rw [← he] at hx
    exact (hs.G_reg _ hx).lower (by exact_mod_cast watch_le_mid)
  intro w hw _
  apply (Scale.Bd.zero_iff.mp (h.monitor.boost hL)).mono_left
  evt [h.evSolves, h.evValid, h.stage, hx] with hs hv he hx
  rw [← he] at hx ⊢
  exact ((hs.monitor_le_iff hv (norm_nonneg _)).mp le_rfl).1 w (by exact_mod_cast hw) x hx

theorem slots_sym (hL : L.Bd 0 K.val) (t : ℋ ℝ) :
    L.g.Sym (watch c) p.slots t 1 1 := by
  apply Gauge.Sym.of_one_cost
  · exact UCAt.of_ev (h.evSolves.mono fun hs =>
      (hs.reg.slots _ trivial).lower (by exact_mod_cast watch_le_mid))
  intro w hw _
  apply (Scale.Bd.zero_iff.mp (h.monitor.boost hL)).mono_left
  evt [h.evSolves, h.evValid, h.stage] with hs hv he
  rw [← he]
  exact ((hs.monitor_le_iff hv (norm_nonneg _)).mp le_rfl).2 w (by exact_mod_cast hw) t

private theorem chart_drift (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Drift (watch c) p.phi x 1 1 ∧ L.g.Drift (watch c) p.psi x 1 1 := by
  obtain ⟨u, hu, hv⟩ := h.slots (x 0)
  exact Source.chart_drift (h.slots_sym hL _).fst.fst
    (Cv.safe hu.fst_nhds.fst_nhds (Source.Pose.isOpen_valid.mem_nhds hv))

theorem phi_drift (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Drift (watch c) p.phi x 1 1 :=
  (h.chart_drift hL x).1

theorem psi_drift (hL : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Drift (watch c) p.psi x 1 1 :=
  (h.chart_drift hL x).2

theorem psi_in {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain)) : Ev (p.psi x ∈ s.D) := by
  evt [h.evCharts, h.stage, hx] with hc he hx
  rw [← he]
  exact hc.mem_domain.mp hx

private theorem g_eq : Ev (∀ x, p.g x = p.G (p.psi x)) :=
  h.evCharts.mono fun hc x => congrArg p.g (hc.phi_psi x).symm

theorem g_metric {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain)) :
    ∃ g, Cv (p.g x) g ∧ Temporal (unpack g) := by
  obtain ⟨g, hg, ht⟩ := h.metric _ (h.psi_in hx)
  exact ⟨g, hg.congr_ev (h.g_eq.mono fun he => (he x).symm), ht⟩

theorem size {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain)) :
    ordinary.Dom (temporalSize (p.tensor x)) 1 := by
  obtain ⟨_, hg, ht⟩ := h.g_metric hx
  exact ((hg.post continuous_unpack.continuousAt).post ht.temporalSize_cont).dom

theorem temporal {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain)) :
    Ev (Temporal (p.tensor x)) := by
  evt [h.evSolves, hx] with hs hx
  exact hs.sol.ok.temporal _ ((Play.Charts.lab _).mpr ⟨hx, trivial⟩)

theorem g_sym (hL : L.Bd 0 K.val) {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain)) :
    L.g.Sym (watch c) p.g x 1 1 :=
  ((h.G_sym hL (h.psi_in hx)).comp (h.psi_drift hL _).fits_one).congr
    (h.g_eq.mono fun he => Eventually.of_forall he)

/-- Uniform positive delay and fixed effective panel. -/
theorem panel : ∃ d : ℝ, 0 < d ∧ Panel p.par 0 p.L d p.domain := by
  obtain ⟨d, hd, hch⟩ := h.channels
  refine ⟨d, hd, ⟨s.par, h.stage.mono fun he => congrArg Stage.par he⟩, ?_⟩
  evt [hch, h.stage, h.settings, h.evValid, h.evCharts] with hch he hs hv hc
  rw [← he] at hch
  exact hs.to_panel hv hc hd.le (Play.Buffer.inside hch hd.le)

omit h in
theorem large (c : Source.Config) [c.Ready] :
    1000 ≤ c.W ∧ 4*c.W ≤ watch c ∧ watch c ≤ mid c ∧ mid c ≤ c.r := by
  budget c []

omit h in
theorem one_le_watch (c : Source.Config) [c.Ready] : 1 ≤ (watch c : ℕ∞) := by
  budget c []

/-- Uniform symbolic estimate for effective settings data on the unit tube. -/
theorem frozen_sym [c.Ready] (hL : L.Bd 0 K.val) {x : ℋ (X 4)} (hx : Ev (x ∈ Cyl.tube 1)) :
    L.g.Sym ⊤ p.frozen.data x 1 1 := by
  obtain ⟨_, _, hp⟩ := h.panel
  refine hp.freeze (g := p.g) ?_ hx
  intro y hy
  have hy' : Ev (y ∈ p.domain) := hy.mono fun hy => hy.1
  exact ⟨(h.g_sym hL hy').lower (one_le_watch c), h.temporal hy', (h.size hy').of_ordinary⟩

end PolyBase

/-! ## Ordinary specialization -/

/-- Choose a single guard for delay and spacetime placement. -/
theorem Play.Settings.guard {p : Play c} (h : p.Settings) (hs : p.Solves) :
    ∃ d > 0, p.par.Channels ⊤ {x | Metric.closedBall x d ⊆ p.inside} d :=
  h.buffer hs.charts

private theorem echo_lim {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (hs : s.Valid) (hf : Function.Periodic f s.L) (hc : ∀ t, ContinuousAt f t)
    (t : ℋ ℝ) : ∃ u, Cv (f t) (f u) := by
  obtain ⟨m, u, hu⟩ := Cyl.slip_time_cv hs.pos t
  exact ⟨u, (hu.post (hc u)).congr_ev (Ev.all (hf.int_mul m t))⟩

/-- Compact modulo echo. -/
theorem Stage.Valid.echo_cv (hs : s.Valid) {x : ℋ (X 4)} (hx : Ev (x ∈ s.D)) :
    ∃ (m : ℋ ℤ) (y : X 4), y ∈ s.D ∧ Cv (x + m • X.cons s.L 0) y := by
  have hp : Cyl.PeriodCompact s.L s.D := ⟨hs.pos, hs.periodic_D, hs.compact_slab isCompact_Icc⟩
  obtain ⟨m, -, y, hy, hc⟩ := hp.slip_cv hx
  exact ⟨m, y, hy.1, by simp only [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero]; exact hc⟩

theorem Stage.Valid.period_cv (hs : s.Valid) {E : Type} [TopologicalSpace E] {f : X 4 → E}
    (hp : Cyl.Periodic f s.L) (hf : ∀ x ∈ s.D, ContinuousAt f x)
    {x : ℋ (X 4)} (hx : Ev (x ∈ s.D)) :
    ∃ y ∈ s.D, Cv (f x) (f y) := by
  obtain ⟨m, y, hy, hc⟩ := hs.echo_cv hx
  exact ⟨y, hy, (hc.post (hf y hy)).congr_ev (Ev.all (Function.Periodic.zsmul hp m x))⟩

/-- Constant hosts satisfy all the base requirements (no need here for the
extra linear wave estimates). -/
theorem PolyBase.of_const [c.Ready] {p : Play c} (h : p.Host) (K : Scale) :
    PolyBase K p.toStage p where
  stage := Ev.all rfl
  valid := h.stage
  settings := Ev.all h.settings
  feed := Ev.all h.feed
  candidate := Ev.all h.candidate
  rates := ⟨_, cv_const, h.feed.rates, h.feed.near⟩
  metric x hx := by
    obtain ⟨y, hy, hc⟩ := h.stage.period_cv h.solves.G_periodic
      (fun _ hy => (h.solves.G_reg _ hy).continuousAt) hx
    exact ⟨_, hc, h.solves.sol.ok.temporal _ ⟨y, ⟨hy, trivial⟩, rfl⟩⟩
  slots t := by
    obtain ⟨u, hu⟩ := echo_lim h.stage h.solves.periodic.slots
      (fun t => (h.solves.reg.slots _ trivial).continuousAt) t
    exact ⟨_, hu, h.solves.charts.pose_valid u⟩
  ray t w hw := by
    have hw' : 0 + (w.length : ℕ∞) ≤ mid c := by budget c [hw]
    refine (echo_lim (f := fun t => pds w p.g (p.ray t)) h.stage ?_ ?_ t).elim
      (fun _ hu => hu.dom)
    · intro t
      have e := h.solves.charts.ray_shift 1 t
      rw [Int.cast_one, one_mul] at e
      dsimp only
      rw [e, Function.Periodic.pds h.solves.periodic.g]
    · exact fun t => ((h.solves.reg.g (p.ray t) ⟨_, ⟨h.stage.ray t, trivial⟩, rfl⟩).pds w hw').continuousAt.comp
        (h.solves.charts.ray_reg t).continuousAt
  monitor := (K.const_bd _).modt
  inputs := by
    obtain ⟨B, r, hB, hr⟩ := h.feed.bounded c
    exact ⟨B, r, hB, (K.const_bd r).modt, Ev.all hr⟩
  channels := by
    obtain ⟨d, hd, hc⟩ := h.settings.guard h.solves
    exact ⟨d, hd, Ev.all hc⟩
  out := by
    obtain ⟨d, hd, hg⟩ := h.out
    exact ⟨d, (K.const_bd d⁻¹).modt, Ev.all ⟨hd, hg⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
