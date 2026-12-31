module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Recurrence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneAj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneFar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pace.AnalysisPaceBlend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Elastic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.AmbientBunch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationRate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.ScopedNS

/-!
# Preparing the tangent station

* The recurrence assertion: at the station itself, the two recurrent
  pole orbits give null Hamiltonian rays. An entire causal trajectory in the
  closed pre region converges to one of them.
* Preparation for the graph solver at a sufficiently long stride:
  * north-south angular model;
  * affine HJ model and bunching tests;
  * pin cap and its backward confinement;
  * setup of the actual collar gauges, the far finite-past
    estimate and the anchor placement.
  * setup of the Hamiltonian sequence, solver readiness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter World
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Recurrence -/

variable {s : Scene} {k : ℕ}

section Recurrence

open SphereField

/-- Station horizon data including the labeling at time zero. -/
def horizon (s : Scene) : Horizon where
  toRadGraph := s.Γ
  star := s.src
  flow := φ s.B
  label := SphereField.label s.B

namespace Local

variable (h : s.Local k)
include h

lemma reg2 : s.Γ.Reg 2 univ :=
  ⟨h.reg.pos, fun _ _ => h.Γ_cd.contDiffAt.of_le (by norm_cast; omega)⟩

lemma good (p : V 4) :
    ContDiffAt ℝ 1 s.g p ∧ ∀ᶠ q in 𝓝 p, Sliced (s.g q) :=
  ⟨h.g_cd.contDiffAt.of_le (by norm_cast; omega), .of_forall h.sliced⟩

variable [SpeedAPI]

lemma basic : s.horizon.Basic 2 univ := by
  have hk : (2 : ℕ∞ω) ≤ (k + 9 : ℕ) := by norm_cast; omega
  have w := h.field
  exact ⟨h.reg2, fun _ hx => (h.bounds _ hx).1, fun _ hx => (h.bounds _ hx).2,
    h.dynamics.rad_src, fun ht hx => (w.cd_φ ht hx).of_le hk,
    fun ht hx => (w.cd_label ht hx).of_le hk, w.rad_φ, w.rad_label, w.label_φ, w.φ_label,
    fun _ => φ_zero ..⟩

lemma ray : s.horizon.Null s.g univ := by
  refine ⟨h.outflow, ?_⟩
  intro t x ht hx
  let q := (t, φ s.B (t, x))
  have hq : rad q.2 = 1 := h.field.rad_φ ht hx
  have d : HasDerivAt (fun u => s.horizon.cyl (u, x))
      (fderiv ℝ s.Γ.pt q (1, s.B q)) t :=
    ((h.reg.cd_pt ht hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (h.field.hasDerivAt_φ ht hx))
  rw [d.deriv, s.B_eq hq]
  unfold b
  have hz := lift_angular hq (h.pos q hq) ((h.reg.cd ht hq).differentiableAt one_ne_zero)
    (h.sliced _) (h.null q hq)
  rw [hz]
  exact (optimal_jet hq (h.pos q hq) (h.sliced _)).causal

-- Except on the pin orbit itself, convergence to the sink also in
-- spatial position; angular closeness suffices uniformly by periodicity.

lemma approach {x : V 3} (hx : rad x = 1) (hne : x ≠ s.src) :
    Tendsto (fun t => dist (s.horizon.cyl (t, x)) (s.sinkPt t)) atTop (𝓝 0) := by
  have uc : UniformContinuousOn s.Γ.pt (Icc 0 s.P ×ˢ {y | rad y = 1}) :=
    (isCompact_Icc.prod (isCompact_rad_eq _)).uniformContinuousOn_of_continuous
      fun _ hq => (h.reg.cd_pt trivial hq.2).continuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, use⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  filter_upwards [(h.dynamics.sink_dist hx hne).eventually (gt_mem_nhds hd)] with t ht
  let y := φ s.B (t, x)
  let z := s.sinkPath t
  have hy : rad y = 1 := h.field.rad_φ trivial hx
  have hz : rad z = 1 := h.rad_sinkPath t
  have period : Function.Periodic (fun u => dist (s.Γ.pt (u, y)) (s.Γ.pt (u, z))) s.P :=
    fun u => by dsimp only; rw [h.pt_shift hy, h.pt_shift hz, dist_add_right]
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico h.P_pos t 0
  rw [zero_add] at hm
  have hm' := Ico_subset_Icc_self hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine (period.zsmul m t).symm.trans_lt (use (_, y) ⟨hm', hy⟩ (_, z) ⟨hm', hz⟩ ?_)
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hd) ht

lemma pole {x : ℝ → V 3} {χ : ℝ} (hx : ∀ t, rad (x t) = 1) (hp : Function.Periodic x s.P)
    (hd : ∀ t, HasDerivAt x (s.B (t, x t)) t)
    (ha : (∫ t in (0 : ℝ)..s.P, s.a (t, x t)) = s.P * -χ) :
    ∃ ξ, SmoothBranching.Gate.Hamilton s.P (fun p => (s.g p)⁻¹) (grad (fun p => (s.g p)⁻¹))
      (fun t => s.Γ.pt (t, x t)) ξ (-χ) := by
  refine periodic_hamilton h.reg2 (fun _ _ => h.good _) h.Γ_period h.g_period h.null hx hp ?_ ha
  intro t
  have d := hd t
  rw [s.B_eq (q := (t, x t)) (hx t)] at d
  exact d

end Local

-- Entire causal trajectory in closed pre = generator.

lemma Valid.trapped [SpeedAPI] [BarrierAPI] {inner : ℝ} (valid : s.Valid k inner)
    {p : ℝ → V 4} (causal : (Lor.ofSlice s.g).CausalOn p univ) (time : ∀ t, p t 0 = t)
    (mem : ∀ t, inner ≤ rad (sp (p t)) ∧ s.Γ.gap (p t) ≤ 0) :
    ∃ x, rad x = 1 ∧ p = fun t => s.horizon.cyl (t, x) := by
  have h := valid.toLocal
  have hb (t) : p t ∈ band inner :=
    ⟨(mem t).1, le_of_not_gt fun gt =>
      ((mem t).2.not_gt (h.basic.gap_pos_of_stop trivial gt.le))⟩
  have run {u t : ℝ} (h : u ≤ t) :=
    (causal.mono (subset_univ _)).causal h (fun v _ => hb v)
  have gap (t) : s.Γ.gap (p t) = 0 := by
    by_contra ne
    obtain ⟨T, lower⟩ := valid.finitePast _ (hb t) ((mem t).2.lt_of_ne ne)
    obtain ⟨u, hu⟩ := exists_lt (min t T)
    have l := lower _ (run (lt_min_iff.mp hu).1.le)
    exact (lt_min_iff.mp hu).2.not_ge ((time u) ▸ l)
  have mark {u t} (le : u ≤ t) :=
    h.ray.mark_eq h.basic (fun _ _ _ => h.good _) (fun _ _ => trivial) (run le) (gap u) (gap t)
  refine ⟨s.horizon.mark (p 0), h.basic.rad_mark trivial, funext fun t => ?_⟩
  have e := h.basic.cyl_mark trivial (gap t)
  rw [time, (le_total t 0).elim mark (fun le => (mark le).symm)] at e
  exact e.symm

public theorem recurrence [SpeedAPI] [BarrierAPI] : RecurrenceAPI where
  collects valid := by
    rename_i s k inner
    intro p causal time mem
    obtain ⟨x, hx, rfl⟩ := valid.trapped causal time mem
    by_cases he : x = s.src
    · subst x
      refine ⟨s.pinPt, 0, Or.inl rfl, ?_⟩
      change Tendsto (fun t => dist (s.pinPt t) (s.pinPt t)) _ _
      simp
    · exact ⟨s.sinkPt, s.χ, Or.inr rfl, valid.toLocal.approach hx he⟩
  hamilton h := by
    intro γ χ hmem
    simp only [rays, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.pole h.rad_pin h.pin_period h.hasDerivAt_pin (by rw [h.int_src, neg_zero, mul_zero])
    · exact h.pole h.rad_sinkPath h.sink_period h.hasDerivAt_sink (by rw [h.int_sink, mul_comm])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.Scene.recurrence

end Recurrence

/-! ## Preparing the affine model -/

open HJ HJ.Linear

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open SphereField (φ)

local notation "X" => ℝ × V 3
local notation "Q" => ℝ × V 3 × Fiber (V 3)

structure Scaled (s : Scene) (k : ℕ) (L D : (X) → ℝ) : Prop where
  geom : s.Local k
  gauge : Aj.Gauge (k + 5) s.P (speed s.g) s.Γ.r s.B s.a s.pin L D

def rate (s : Scene) (L : (X) → ℝ) :=
  Aj.rate s.B s.a L

/-- Adjusted stationary contact rate extended to the ambient space. -/
def coeff (s : Scene) (L : (X) → ℝ) (K : ℝ) :=
  Ambient.A K (s.rate L)

/-- The HJ solver instance for a given Hamiltonian sequence, using
our affine model as its limiting dynamics. -/
def trial (s : Scene) (k : ℕ) (T : ℝ) (L : (X) → ℝ) (K τ : ℝ) (cap : Set (V 3))
    (H : ℕ → (Q) → ℝ) : Problem (V 3) :=
  problem s.B (s.coeff L K) τ (k + 1) T cap H

/-- In the patch below the gate. The model ray's spatial direction `x`
is projected to the sphere before testing proximity to the pin. -/
def Clear (s : Scene) (gate : RadGraph) (t : ℝ) (x : V 3) : Prop :=
  x ≠ 0 ∧ gate.gap (s.Γ.pt (t, angle x)) < 0

/-- Solver tests at the limit. -/
structure Blueprint (s : Scene) (k : ℕ) (T : ℝ) (gate : RadGraph) (L : (X) → ℝ)
    (K τ : ℝ) (cap : Set (V 3)) : Prop where
  damping : 0 < K
  scale : 0 < τ
  compact : IsCompact cap
  small : ∀ x ∈ cap, ‖x‖ < 10
  src : s.src ∈ interior cap
  good : Good s.B (s.coeff L K)
  seams (H) : Seams (s.trial k T L K τ cap H)
  /-- All backward foot trajectories ending in the cap lie in
  the patch where slow smooth estimates for the actual Hamiltonian
  will be available. -/
  clear (x) (hx : x ∈ cap) : ∀ t ∈ Icc 0 T,
    s.Clear gate t (φ s.B (t, foot s.B T x))

/-- Prepared before seeing gate, cap or actual metric sequence. -/
structure Prepared (s : Scene) (k : ℕ) (n : ℕ) (r : ℝ) (L : (X) → ℝ) : Prop where
  pos : 0 < n
  model : (s.model r).Good (n * s.P)
  plan (gate : RadGraph)
    (cont : ∀ q, rad q.2 = 1 → ContinuousAt gate.r q)
    (pin : ∀ t, gate.gap (s.pinPt t) < 0) :
    ∃ K τ cap, Blueprint s k (n * s.P) gate L K τ cap

namespace Scaled

variable [SpeedAPI] {L D : (X) → ℝ} (h : s.Scaled k L D)
include h

lemma cd (q : X) (hq : rad q.2 = 1) : ContDiffAt ℝ 3 (s.rate L) q :=
  Aj.cd_rate ((h.geom.a_cd q hq).of_le (by norm_cast; omega))
    (h.geom.B_cd.contDiffAt.of_le (by norm_cast; omega))
    (h.gauge.L_cd.contDiffAt.of_le (by norm_cast; omega)) (h.gauge.pos _)

omit [SpeedAPI] in
lemma period (t x) : s.rate L (t + s.P, x) = s.rate L (t, x) := by
  have hb : Function.Periodic s.B (s.P, 0) := by
    rintro ⟨u, y⟩
    change s.B (u + s.P, y + 0) = _
    rw [add_zero, h.geom.B_period]
  simpa [rate] using Aj.period_rate h.geom.a_period hb h.gauge.L_period (t, x)

-- The coboundary has zero integral along closed orbits.

lemma integral {x : ℝ → V 3} (hx : ∀ t, rad (x t) = 1)
    (hd : ∀ t, HasDerivAt x (s.B (t, x t)) t)
    (hp : Function.Periodic x s.P) :
    ∫ t in (0 : ℝ)..s.P, s.rate L (t, x t) = ∫ t in (0 : ℝ)..s.P, s.a (t, x t) := by
  let q (t) := (t, x t)
  have qc (t) : ContinuousAt q t := continuousAt_id.prodMk (hd t).continuousAt
  have ca : Continuous fun t => s.a (q t) := continuous_iff_continuousAt.mpr
    fun t => (h.geom.a_cd _ (hx t)).continuousAt.comp (qc t)
  have cr : Continuous fun t => s.rate L (q t) := continuous_iff_continuousAt.mpr
    fun t => (h.cd _ (hx t)).continuousAt.comp (qc t)
  have d (t) : HasDerivAt (fun u => Real.log (L (q u))) (s.a (q t) - s.rate L (q t)) t := by
    rw [rate, Aj.rate, sub_sub_cancel]
    exact ((h.gauge.L_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hd t))).log (h.gauge.pos _).ne'
  apply Eq.symm
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (ca.intervalIntegrable ..) (cr.intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((ca.sub cr).intervalIntegrable ..)]
  have e : L (q s.P) = L (q 0) := by
    simpa [q, (show x s.P = x 0 by simpa using hp 0)] using h.gauge.L_period (0, x 0)
  rw [e, sub_self]

lemma rates : NS.Rates s.B s.P s.src s.sink s.χ (s.rate L) where
  period := h.period
  cd t _ hx := (h.cd _ hx).of_le (by decide)
  int_src := (h.integral h.geom.rad_pin h.geom.hasDerivAt_pin h.geom.pin_period).trans h.geom.int_src
  int_sink := (h.integral h.geom.rad_sinkPath h.geom.hasDerivAt_sink h.geom.sink_period).trans
    h.geom.int_sink

lemma tests : Ambient.SphereTests s.b (s.rate L) s.P (k + 4) where
  pos := h.geom.P_pos
  cd := h.geom.B_cd.of_le (by norm_cast; omega)
  field := h.geom.field.one
  a_cd t x := h.cd (t, x)
  nonpos t x := h.gauge.nonpos (t, x)
  bunch _ := h.geom.dynamics.bunch h.rates

end Scaled

namespace Local

variable (h : s.Local k)
include h

lemma through {gate : RadGraph} {t : ℝ} {x : V 3} (hx : rad x = 1) :
    gate.gap (s.Γ.pt (t, x)) < 0 ↔ s.Γ.r (t, x) < gate.r (t, x) := by
  rw [RadGraph.gap, h.reg.base_pt trivial hx, h.reg.rad_pt trivial hx, sub_neg]

variable [SpeedAPI]

/-- Foot values near the source stay in the patch through this stride. -/
lemma near (T : ℝ) {gate : RadGraph}
    (hc : ∀ q, rad q.2 = 1 → ContinuousAt gate.r q)
    (hp : ∀ t, gate.gap (s.pinPt t) < 0) :
    ∀ᶠ y in 𝓝 s.src, ∀ t ∈ Icc 0 T, s.Clear gate t (φ s.B (t, y)) := by
  apply isCompact_Icc.eventually_all
  intro t _
  have hx := h.rad_pin t
  have ne : s.pin t ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have ht : Tendsto (fun z => φ s.B (z.2, z.1)) (𝓝 s.src ×ˢ 𝓝 t) (𝓝 (s.pin t)) :=
    (h.field.cd_φ trivial h.dynamics.rad_src).continuousAt.tendsto.comp
      (tendsto_snd.prodMk_nhds tendsto_fst)
  have ha := (contDiffAt_angle (k := 0) ne).continuousAt.tendsto.comp ht
  rw [angle_eq hx] at ha
  have q := tendsto_snd.prodMk_nhds ha
  filter_upwards [ht.eventually_ne ne, (h.Γ_cd.continuous.tendsto _ |>.comp q).eventually_lt
    ((hc _ hx).tendsto.comp q) ((h.through hx).mp (hp t))]
  exact fun _ hne hneg => ⟨hne, (h.through (rad_angle _)).mpr hneg⟩

lemma foot_src (n : ℕ) : foot s.B (n * s.P) s.src = s.src := by
  have hf := h.field.flow_φ (mem_univ (n * s.P)) (mem_univ 0) h.dynamics.rad_src
  rw [h.dynamics.φ_src, SphereField.φ_zero] at hf
  exact hf

lemma src_lt : ‖s.src‖ < 10 :=
  (norm_le_rad _).trans_lt (by rw [h.dynamics.rad_src]; norm_num)

end Local

namespace Scaled

variable [SpeedAPI] {L D : (X) → ℝ} (h : s.Scaled k L D)
variable {n : ℕ} {K : ℝ}
variable (test : Ambient.Tests s.b (s.rate L) (n * s.P) (k + 4) K (1 / 32))

include h test

-- Strict source foot contraction: use order one of the test. At
-- the source the gain is exactly one even after gauge adjustment and
-- ambient damping.

lemma foot_small : 2 * ‖fderiv ℝ (foot s.B (n * s.P)) s.src‖ < 1 := by
  have one := test _ h.geom.src_lt.le 1 ⟨le_rfl, by omega⟩
  have ge := (h.tests.gain_eq K 0 (n * s.P) h.geom.dynamics.rad_src).trans
    (h.geom.dynamics.gain_src h.rates n)
  rw [ge, one_mul, pow_one] at one
  exact one.trans (by norm_num)

lemma plan (pos : 0 < K) {gate : RadGraph}
    (hc : ∀ q, rad q.2 = 1 → ContinuousAt gate.r q)
    (hp : ∀ t, gate.gap (s.pinPt t) < 0) :
    ∃ τ cap, Blueprint s k (n * s.P) gate L K τ cap := by
  have nh : ∀ᶠ y in 𝓝 s.src, ‖y‖ < 10 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds h.geom.src_lt)
  obtain ⟨cap, cpt, mem, sub, pin⟩ :=
    h.tests.exists_cap (h.geom.foot_src n) (h.foot_small test)
      (nh.and (h.geom.near (n * s.P) hc hp))
  have good : Good s.B (s.coeff L K) := h.tests.linear K
  have seams := good.seam (k + 1) (n * s.P) cap
    (fun x hx j hj => test x hx j ⟨hj.1, hj.2.trans (by omega)⟩) pin
  obtain ⟨τ, seam, ht⟩ := (seams.and self_mem_nhdsWithin).exists
  exact ⟨τ, cap, {
    damping := pos
    scale := ht
    compact := cpt
    small := fun _ hx => (sub hx).1
    src := mem_interior_iff_mem_nhds.mpr mem
    good := good
    seams := seam
    clear := fun x hx => (sub (interior_subset (pin x hx).1)).2 }⟩

omit test

/-- Readiness at any sufficiently large stride. No gate or actual
metric sequence is fixed yet. -/
theorem prepare : ∀ᶠ n : ℕ in atTop, ∃ r, Prepared s k n r L := by
  obtain ⟨r, hr, hd⟩ := exists_between (half_pos (dist_pos.mpr h.geom.dynamics.ne.symm))
  filter_upwards [eventually_gt_atTop 0, h.geom.dynamics.model hr ((lt_div_iff₀' zero_lt_two).mp hd),
    h.tests.eventual_tests (by norm_num : (0 : ℝ) < 1 / 32)] with n hn hm ht
  obtain ⟨K, test, pos⟩ := (ht.and (eventually_gt_atTop 0)).exists
  exact ⟨r, {
    pos := hn
    model := ⟨mul_pos (by exact_mod_cast hn) h.geom.P_pos, h.geom.field.one, hm⟩
    plan := fun _ hc hp => ⟨K, h.plan test pos hc hp⟩ }⟩

/-- Strict damping off the pin in the full ambient model. -/
theorem coeff_neg (pos : 0 < K) {t : ℝ} {x} (off : x ≠ s.pin t) :
    s.coeff L K (t, x) < 0 := by
  unfold coeff
  by_cases hx : rad x = 1
  · rw [Ambient.A_eq hx]
    exact h.gauge.neg (t, x) hx off
  have herr : 0 < Ambient.err x :=
    (Ambient.err_nonneg _).lt_of_ne (Ne.symm (mt Ambient.err_zero.mp hx))
  have ha := Ambient.A_nonpos h.tests.nonpos (K := 0) le_rfl (t, x)
  rw [Ambient.A, zero_mul, sub_zero] at ha
  exact sub_neg.mpr (ha.trans_lt (mul_pos pos herr))

end Scaled

/-- Clearance at mixed-model coordinates, as needed for checking
`Problem.Valid.gate`. -/
theorem Blueprint.clear_mixed {T : ℝ} {gate : RadGraph} {L : (X) → ℝ} {K τ : ℝ}
    {cap : Set (V 3)} (h : Blueprint s k T gate L K τ cap)
    {x} (hx : x ∈ cap) (y : Fiber (V 3)) {t} (ht : t ∈ Icc 0 T) :
    let m := field s.B (s.coeff L K) τ
    s.Clear gate t ((odeC m).flow 0 (Mixed.mixX m (T, x, y), y) t).1 := by
  dsimp only
  rw [h.good.mixX_eq h.scale.ne', h.good.flow_fst h.scale.ne']
  exact h.clear _ hx _ ht

/-! ## Elastic collar for the actual metrics

Once a family fits, we set up collar gauges varying slowly through
the deep echoes. At any fixed time these are very close to Γ and
the scale is small; this also holds on any translated block, with
quantification in the `deep` filter. The centering and scaling match
the stationary width `d L` with an inward centering shift `d² D`,
up to errors small on the `d²` scale.

We also inherit the far finite-past estimate and place the anchor
in the gauge, by taking the pace sufficiently sluggish.
-/

local notation "Met" => V 4 → Mat 4 4
local notation "Idx" => ℕ × ℤ
open scoped NNReal

sb_fix_matrix

/-- Reading the metric and gauge from a later (or earlier) phase. -/
def metricSeq (T : ℝ) (f : ℕ → Met) (i : Idx) (q : V 4) :=
  f i.1 (tx (i.2 * T) 0 + q)

def collarSeq (T : ℝ) (c : ℕ → Gauge) (i : Idx) :=
  (c i.1).shift (i.2 * T)

/-- Inputs fixed for constructing a graph solver problem. -/
structure Basis (s : Scene) (k : ℕ) (L D : (X) → ℝ)
    (o T lo : ℝ) (M : ℝ≥0) (gate roof : RadGraph) (f g : ℕ → Met) : Prop
    extends Scaled s k L D where
  stride : ∃ n : ℕ, 0 < n ∧ T = n * s.P
  fit : s.Fit k o T lo M gate roof f g

/-- Main estimates on the collar. -/
structure Collar (s : Scene) (k : ℕ) (L D : (X) → ℝ)
    (o T lo : ℝ) (M : ℝ≥0) (gate roof : RadGraph) (f g : ℕ → Met)
    (p : Pace) (c : ℕ → Gauge) : Prop
    extends Basis s k L D o T lo M gate roof f g where
  cd_c : ∀ i, ContDiff ℝ ∞ (c i).center
  cd_s : ∀ i, ContDiff ℝ ∞ (c i).scale
  pos : ∀ i q, 0 < (c i).scale q
  slow_c : ∀ i q, SlowCAt atBot (fun j : ℤ => -(j : ℝ))
    (fun j => (collarSeq T c (i, j)).center) q
  slow_s : ∀ i q, SlowCAt atBot (fun j : ℤ => -(j : ℝ))
    (fun j => (collarSeq T c (i, j)).scale) q
  center₂ : ∀ q, TendsCAt (k + 5 : ℕ) deep
    (fun i x => (p.d i ^ 2)⁻¹ * ((collarSeq T c i).center x - s.Γ.r x)) (-D) q
  scale₂ : ∀ q, TendsCAt (k + 5 : ℕ) deep
    (fun i x => (p.d i ^ 2)⁻¹ * ((collarSeq T c i).scale x - p.d i * L x)) 0 q
  metric₂ : ∀ q, TendsCAt (k + 5 : ℕ) deep
    (fun i x => (p.d i ^ 2)⁻¹ • (metricSeq T f i x - s.g x)) 0 q

/-- Anchor placed in the collar. `tracks` is convenient for taking
limits of lower-face barrier tests. -/
structure Tether (s : Scene) (T : ℝ) (f : ℕ → Met) (c : ℕ → Gauge)
    (a : ℕ → ℝ → V 3) : Prop where
  tracks (t : ℝ) :
    Tendsto (fun z => angle (a z.1.1 (z.1.2 * T + z.2))) (deep ×ˢ 𝓝 t) (𝓝 (s.pin t))
  good : ∀ᶠ i in atTop, Continuous (a i) ∧ ∀ t,
    |(c i).height (tx t (a i t))| ≤ 1 / 3 ∧
    ∃ v, HasDerivWithinAt (a i) v (Ici t) t ∧
      bil (f i (tx t (a i t))) (tx 1 v) (tx 1 v) < 0

variable {L D : (X) → ℝ} {o T lo : ℝ} {M : ℝ≥0}
variable {gate roof : RadGraph} {f g : ℕ → Met} {p : Pace} {c : ℕ → Gauge}

namespace Basis

variable (h : Basis s k L D o T lo M gate roof f g)
include h

lemma T_pos : 0 < T :=
  h.fit.times.1.trans h.fit.times.2

lemma period {u : (X) → ℝ} (hu : Function.Periodic u (s.P, 0)) :
    Function.Periodic u (T, 0) := by
  obtain ⟨n, -, rfl⟩ := h.stride
  have e : n • (s.P, (0 : V 3)) = (n * s.P, 0) := by ext <;> simp
  exact e ▸ hu.nsmul n

lemma repeats {u : (X) → ℝ} (hu : Function.Periodic u (s.P, 0))
    (j : ℤ) (t : ℝ) (x : V 3) :
    u (j * T + t, x) = u (t, x) := by
  have e : (t, x) + j • (T, 0) = (j * T + t, x) := by ext <;> simp [add_comm]
  rw [← e, (h.period hu).zsmul j (t, x)]

omit h in
lemma mul_n {n : ℕ} (hn : 0 < n) : Tendsto (fun j : ℤ => j * n) atBot atBot := by
  refine tendsto_atBot_mono' _ ?_ tendsto_id
  filter_upwards [eventually_le_atBot 0] with j hj
  simpa using mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ n by exact_mod_cast hn) hj

lemma metric (q : V 4) :
    TendsCAt (k + 5 : ℕ) deep (metricSeq T f) s.g q := by
  obtain ⟨n, hn, rfl⟩ := h.stride
  have ht := (h.fit.tends q).reindex (mul_n hn).deeper
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc] at ht
  exact ht

lemma slow : ∀ᶠ i in atTop, ∀ q, rim < rad (sp q) → gate.gap q < 0 →
    SlowCAt atBot (fun j : ℤ => -(j : ℝ)) (fun j => metricSeq T f (i, j)) q := by
  obtain ⟨n, hn, rfl⟩ := h.stride
  refine h.fit.slow.mono ?_
  intro i hi q hr hg
  have ht := (hi q hr hg).reindex (mul_n hn)
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc] at ht
  refine ht.time_le (B := 0) (show (0 : ℝ) < n by exact_mod_cast hn) (.of_forall fun j => ?_)
  simp [abs_mul, mul_comm]

lemma cdΓ : ContDiff ℝ (k + 5 : ℕ) s.Γ.r := h.geom.Γ_cd.of_le (by norm_cast; omega)
lemma cdG : ContDiff ℝ (k + 5 : ℕ) s.g := h.geom.g_cd.of_le (by norm_cast; omega)

lemma paced :
    ∀ᶠ p in Pace.sluggish, ∃ c, Collar s k L D o T lo M gate roof f g p c := by
  have dev : TendsCOn (k + 5 : ℕ) deep (fun i q => metricSeq T f i q - s.g q)
      (fun _ => 0) univ := by
    intro q _
    have := (h.metric q).sub h.cdG.contDiffAt.tendsCAt
    simpa only [sub_self] using this
  filter_upwards [Pace.accelC isOpen_univ dev 2,
    Pace.center h.T_pos h.cdΓ h.gauge.D_cd (h.period h.geom.Γ_period) (h.period h.gauge.D_period),
    Pace.scale h.T_pos h.gauge.L_cd (h.period h.gauge.L_period) h.gauge.pos]
  rintro p m ⟨C, ccd, cs, c2⟩ ⟨S, scd, ss, spos, s2⟩
  have shift (y : X) (t : ℝ) : y + (t, 0) = (t + y.1, y.2) := by ext <;> simp [add_comm]
  simp only [shift] at cs c2 ss s2
  exact ⟨fun i => ⟨C i, S i⟩,
    h, ccd, scd, spos, cs, ss, fun q => c2 q trivial, fun q => s2 q trivial, fun q => m q trivial⟩

end Basis

lemma lower {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : (Idx) → E → F} {u : E → F}
    {n : ℕ∞ω} {x} (h : TendsCAt n deep (fun i y => (p.d i ^ 2)⁻¹ • v i y) u x) :
    TendsCAt n deep (fun i y => (p.d i)⁻¹ • v i y) (fun _ => 0) x := by
  refine ((tendsCAt_const p.tendsto_d).smul h).congr
    (.of_forall fun z => ?_) (.of_forall fun _ => zero_smul ..)
  rw [smul_smul, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ (p.d_pos _).ne', one_mul]

namespace Collar

variable (h : Collar s k L D o T lo M gate roof f g p c)
include h

lemma metric₁ (q : V 4) :
    TendsCAt (k + 5 : ℕ) deep
      (fun i x => (p.d i)⁻¹ • (metricSeq T f i x - s.g x)) 0 q :=
  lower (h.metric₂ q)

lemma center₁ (q : X) :
    TendsCAt (k + 5 : ℕ) deep
      (fun i x => (p.d i)⁻¹ * ((collarSeq T c i).center x - s.Γ.r x)) 0 q :=
  lower (h.center₂ q)

lemma scale₁ (q : X) :
    TendsCAt (k + 5 : ℕ) deep
      (fun i x => (p.d i)⁻¹ * (collarSeq T c i).scale x) L q := by
  refine ((lower (h.scale₂ q)).add h.gauge.L_cd.contDiffAt.tendsCAt).congr
    (.of_forall fun z => ?_) (.of_forall fun _ => zero_add _)
  rw [smul_eq_mul, mul_sub, inv_mul_cancel_left₀ (p.d_pos _).ne', sub_add_cancel]

lemma center (q : X) :
    TendsCAt (k + 5 : ℕ) deep (fun i => (collarSeq T c i).center) s.Γ.r q := by
  refine (((tendsCAt_const p.tendsto_d).mul (h.center₁ q)).add h.toBasis.cdΓ.contDiffAt.tendsCAt).congr
    (.of_forall fun z => ?_) (.of_forall fun _ => by simp)
  rw [mul_inv_cancel_left₀ (p.d_pos _).ne', sub_add_cancel]

lemma scale (q : X) :
    TendsCAt (k + 5 : ℕ) deep (fun i => (collarSeq T c i).scale) 0 q :=
  ((tendsCAt_const p.tendsto_d).mul (h.scale₁ q)).congr
    (.of_forall fun _ => mul_inv_cancel_left₀ (p.d_pos _).ne' _) (.of_forall fun _ => zero_mul _)

lemma radius (q : ℝ × V 3 × ℝ) :
    TendsCAt (k + 5 : ℕ) deep (fun i => (collarSeq T c i).radFn)
      (fun q => s.Γ.r (q.1, q.2.1)) q := by
  have base : TendsCAt (k + 5 : ℕ) deep (fun _ z => (z.1, z.2.1)) (fun z => (z.1, z.2.1)) q :=
    tendsCAt_fst.prodMk tendsCAt_snd.fst
  have hr := (base.andThen (h.center _)).sub
    ((base.andThen (h.scale _)).mul tendsCAt_snd.snd)
  simp only [Pi.zero_apply, zero_mul, sub_zero] at hr
  exact hr

end Collar

/-- To verify a property deep locally uniformly in phase and position on
a compact set, it suffices to work on translates of a single phase interval. -/
lemma deep_on {A : Type} [TopologicalSpace A] {S : Set A} (hS : IsCompact S)
    {P : ℕ × ℝ → A → Prop} (hT : 0 < T)
    (h : ∀ q : ℝ × A, q.2 ∈ S →
      ∀ᶠ z in deep ×ˢ 𝓝 q, P (z.1.1, z.1.2 * T + z.2.1) z.2.2) :
    ∀ᶠ i in deepTime, ∀ x ∈ S, P i x := by
  have he : ∀ᶠ i in deep, ∀ q ∈ Icc 0 T ×ˢ S, P (i.1, i.2 * T + q.1) q.2 :=
    (isCompact_Icc.prod hS).eventually_all fun q hq => h q hq.2
  exact (eventually_deepTime hT).mpr (he.mono fun _ hi t ht x hx => hi (t, x) ⟨ht, hx⟩)

def Fits (lo : ℝ) (roof : RadGraph) (b : Gauge) : Prop :=
  ∀ t x z, rad x = 1 → |z| ≤ 1 →
    b.radius t x z ∈ Ioo lo stop ∧ b.radius t x z < roof.r (t, x)

namespace Collar

variable (h : Collar s k L D o T lo M gate roof f g p c)
include h

lemma fits : ∀ᶠ i in atTop, Fits lo roof (c i) := by
  have he : ∀ᶠ i in deepTime, ∀ x ∈ {x : V 3 | rad x = 1} ×ˢ Icc (-1 : ℝ) 1,
      (c i.1).radius i.2 x.1 x.2 ∈ Ioo lo stop ∧
      (c i.1).radius i.2 x.1 x.2 < roof.r (i.2, x.1) := by
    refine deep_on ?_ h.toBasis.T_pos ?_
    · exact (isCompact_rad_eq _).prod isCompact_Icc
    intro q hq
    have rad : SmoothBranching.rad q.2.1 = 1 := hq.1
    have hc := h.fit.le_cap (q.1, q.2.1) rad
    have hw := (h.radius q).tendsto
    have hb := (h.fit.cap_cont _ rad).tendsto.comp
      ((continuousAt_fst.prodMk continuousAt_snd.fst).tendsto.comp
        (tendsto_snd (f := deep) (g := 𝓝 q)))
    filter_upwards [hw.eventually (Ioo_mem_nhds hc.1 (h.geom.bounds _ rad).2),
      hw.eventually_lt hb hc.2] with z hz hz'
    exact ⟨hz, by rw [h.toBasis.repeats h.fit.cap_period]; exact hz'⟩
  exact (eventually_deeper.mp he).1.mono fun i hi t x z hx hz =>
    hi t (x, z) ⟨hx, abs_le.mp hz⟩

lemma shrinks (i) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in atBot, ∀ x, rad x = 1 → (c i).scale (t, x) ≤ ε := by
  have ha : ∀ᶠ z in deepTime, ∀ x ∈ {x | rad x = 1}, (c z.1).scale (z.2, x) ≤ ε :=
    deep_on (isCompact_rad_eq _) h.toBasis.T_pos fun q _ =>
      (h.scale q).tendsto.eventually (ge_mem_nhds he)
  exact (eventually_deeper.mp ha).2 i

lemma reserve : ∀ᶠ i in deep, ∀ t ∈ Icc 0 T, ∀ x, rad x = 1 →
    let q := (i.2 * T + t, x)
    |(c i.1).center q - s.Γ.r q| + p.d i ^ 2 ≤ (c i.1).scale q / 3 := by
  have h0 : ∀ᶠ i in deep, ∀ q ∈ Icc 0 T ×ˢ {x : V 3 | rad x = 1},
      |(p.d i)⁻¹ * ((collarSeq T c i).center q - s.Γ.r q)| + p.d i <
        ((p.d i)⁻¹ * (collarSeq T c i).scale q) / 3 := by
    apply (isCompact_Icc.prod (isCompact_rad_eq _)).eventually_all
    intro q _
    exact ((h.center₁ q).tendsto.abs.add (p.tendsto_d.comp tendsto_fst)).eventually_lt
      ((h.scale₁ q).tendsto.div_const _) (by simpa using div_pos (h.gauge.pos q) (by norm_num : (0 : ℝ) < 3))
  refine h0.mono fun i hi t ht x hx => ?_
  have hd := p.d_pos i
  have hx' := hi (t, x) ⟨ht, hx⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hd)] at hx'
  dsimp only
  rw [h.toBasis.repeats h.geom.Γ_period]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hd)
  rw [mul_add, pow_two, inv_mul_cancel_left₀ hd.ne', ← mul_div_assoc]
  exact hx'.le

end Collar

/-- Reserve allows us to apply a diagonal far-past estimate. -/
lemma Basis.paced_far [Geometry.TubeAPI] [Lor.PathTheory]
    (h : Basis s k L D o T lo M gate roof f g) {inner} (v : s.Valid k inner) :
    ∀ᶠ p in Pace.sluggish, ∀ c, Collar s k L D o T lo M gate roof f g p c →
      ∀ᶠ i in atTop, (c i).Far (g i) o := by
  obtain ⟨n, -, e⟩ := h.stride
  obtain ⟨η, tail, deadline, rule⟩ := h.fit.exists_rate v n e
  have narrow : ∀ᶠ p in Pace.sluggish, ∀ᶠ i in deep, η i ≤ p.d i ^ 2 :=
    Pace.diagonal_single (P := fun m i => η i ≤ Pace.step m ^ 2) fun _ =>
      tail.eventually (ge_mem_nhds (pow_pos (Pace.step_pos _) _))
  refine narrow.mono fun p small c collar => ?_
  filter_upwards [rule, (eventually_deeper.mp small).1, (eventually_deeper.mp collar.reserve).1]
    with i test hi margin
  intro ε he
  refine ⟨deadline (ε / 2), ?_⟩
  intro x y run high dist
  let j := cycle T (x 0)
  apply test (ε / 2) (half_pos he) j x y
    (run.mono (chamber_mono (subset_univ _)))
    (Ico_subset_Icc_self (mem_cycle h.T_pos _))
  have hw := margin (cycle T (x 0)) (phase T (x 0))
    (Ico_subset_Icc_self (phase_mem h.T_pos _)) (angle (sp x)) (rad_angle _)
  dsimp only at hw
  rw [cycle_add_phase] at hw
  let q := RadGraph.base x
  have hw' : (c i).center q - s.Γ.r q + p.d (i, j) ^ 2 ≤ (c i).scale q / 3 :=
    (add_le_add (le_abs_self _) le_rfl).trans hw
  have pos := collar.pos i q
  have gap : (c i).scale q < (c i).center q - rad (sp x) :=
    (one_lt_div pos).mp high
  change rad (sp x) - s.Γ.r q ≤ _
  rw [le_neg, max_le_iff]
  constructor
  · change ε ≤ (c i).center q - rad (sp x) at dist
    linarith only [gap, hw', sq_nonneg (p.d (i, j)), pos, dist]
  · linarith only [hi j, gap, hw', pos]

namespace Basis

variable [SpeedAPI] (h : Basis s k L D o T lo M gate roof f g)
include h

lemma pin_sp (j : ℤ) (t : ℝ) : sp (s.pinPt (j * T + t)) = sp (s.pinPt t) := by
  have hp : Function.Periodic s.pin T := by
    obtain ⟨n, -, e⟩ := h.stride
    rw [e, ← nsmul_eq_mul]
    exact h.geom.pin_period.nsmul n
  have hx : s.pin (j * T + t) = s.pin t := by
    rw [add_comm, ← zsmul_eq_mul]
    exact hp.zsmul j t
  unfold pinPt
  rw [RadGraph.sp_pt, RadGraph.sp_pt, hx, h.repeats h.geom.Γ_period]

lemma paced_tether :
    ∀ᶠ p in Pace.sluggish, ∀ c, Collar s k L D o T lo M gate roof f g p c →
      ∃ a, Tether s T f c a := by
  obtain ⟨a, close, curve⟩ := h.fit.anchored
  let path (z : (Idx) × ℝ) := a z.1.1 (z.1.2 * T + z.2)
  let gap (y : X) := rad y.2 - s.Γ.r (y.1, angle y.2)
  have follows (t) : Tendsto path (deep ×ˢ 𝓝 t) (𝓝 (sp (s.pinPt t))) := by
    have cont : ContinuousAt (fun u => sp (s.pinPt u)) t := by
      have x := (h.geom.hasDerivAt_pin t).continuousAt
      simp only [pinPt, RadGraph.sp_pt]
      exact (h.cdΓ.continuous.continuousAt.comp (continuousAt_id.prodMk x)).smul x
    refine (cont.tendsto.comp tendsto_snd).congr_dist ?_
    refine (close.comp (tendsto_deepTime_prod h.T_pos t)).congr fun z => ?_
    dsimp only [Function.comp_apply, path]
    rw [h.pin_sp, dist_comm]
  have tracks (t) : Tendsto (fun z => angle (path z)) (deep ×ˢ 𝓝 t) (𝓝 (s.pin t)) := by
    have ne := h.geom.reg.sp_ne trivial (h.geom.gap_pinPt t)
    have hx : angle (sp (s.pinPt t)) = s.pin t := h.geom.reg.angle_pt trivial (h.geom.rad_pin t)
    exact hx ▸ (contDiffAt_angle (k := 0) ne).continuousAt.tendsto.comp (follows t)
  have gap_limit (t) : Tendsto (fun z => gap (z.2, path z)) (deep ×ˢ 𝓝 t) (𝓝 0) := by
    have hr : rad (sp (s.pinPt t)) = s.Γ.r (t, s.pin t) :=
      h.geom.reg.rad_pt trivial (h.geom.rad_pin t)
    have hz := ((continuous_rad.tendsto _).comp (follows t)).sub
      ((h.cdΓ.continuous.tendsto _).comp (tendsto_snd.prodMk_nhds (tracks t)))
    rw [hr, sub_self] at hz
    exact hz
  have reserve : ∀ᶠ p in Pace.sluggish, ∀ᶠ i in deep,
      ∀ t ∈ Icc 0 T, |gap (t, path (i, t))| ≤ p.d i ^ 2 := by
    refine Pace.diagonal_single (P := fun m i =>
      ∀ t ∈ Icc 0 T, |gap (t, path (i, t))| ≤ Pace.step m ^ 2) ?_
    intro m
    refine isCompact_Icc.eventually_all fun t _ => ?_
    have hm : |(0 : ℝ)| < Pace.step m ^ 2 := by rw [abs_zero]; exact pow_pos (Pace.step_pos _) _
    exact (gap_limit t).abs.eventually (ge_mem_nhds hm)
  refine reserve.mono fun p hp c collar => ⟨a, tracks, ?_⟩
  have height : ∀ᶠ z in deepTime, |(c z.1).height (tx z.2 (a z.1 z.2))| ≤ 1 / 3 := by
    apply (eventually_deepTime h.T_pos).mpr
    filter_upwards [hp, collar.reserve] with i hi margin t ht
    let y := path (i, t)
    let q := ((i.2 : ℝ) * T + t, angle y)
    have hg : |s.Γ.r q - rad y| ≤ p.d i ^ 2 := by
      rw [abs_sub_comm, h.repeats h.geom.Γ_period]
      exact hi t ht
    have est : |(c i.1).center q - rad y| ≤ (c i.1).scale q / 3 :=
      (abs_sub_le _ (s.Γ.r q) _).trans
        ((add_le_add le_rfl hg).trans (margin t ht _ (rad_angle y)))
    have hs := collar.pos i.1 q
    simp only [Gauge.height, RadGraph.base, sp_tx, abs_div]
    change |_ - rad y| / |(c i.1).scale q| ≤ _
    rw [abs_of_pos hs, div_le_iff₀ hs]
    exact est.trans (by rw [div_mul_eq_mul_div, one_mul])
  filter_upwards [curve, (eventually_deeper.mp height).1] with i hr hs
  exact ⟨hr.1, fun t => ⟨hs t, hr.2 t⟩⟩

theorem collar [Geometry.TubeAPI] [Lor.PathTheory]
    {inner} (valid : s.Valid k inner) :
    ∃ p c, Collar s k L D o T lo M gate roof f g p c ∧
      (∀ᶠ i in atTop, (c i).Far (g i) o) ∧ ∃ a, Tether s T f c a := by
  obtain ⟨p, ⟨c, hc⟩, far, tether⟩ := (h.paced.and ((h.paced_far valid).and h.paced_tether)).exists
  exact ⟨p, c, hc, far c hc, tether c hc⟩

end Basis

/-!
# Actual Hamiltonians near the station

Closes `Scene.FitAPI`. A station with the specified recurrence,
pole rates, ribbon, and regularity gives a model and solver hypotheses
at each sufficiently long stride.

Here we install the Hamiltonian in the
centered and scaled height variables, using the extension and blow-up
formulas from `Elastic`, to obtain

* barriers on a box (using the anchor for lower trapping),
* actual convergence toward the affine model,
* regularity and slow smooth growth in the pin patch.

All this applies **provided** the actual data meet the geometric
hypotheses of `Scene.Fit`, in particular the anchor and the slow
bounds out to the gate.
-/

variable {K τ : ℝ} {cap : Set (V 3)}

/-- One actual problem. -/
def request (s : Scene) (k : ℕ) (T : ℝ) (L : (X) → ℝ) (K τ : ℝ) (cap : Set (V 3))
    (c : ℕ → Gauge) (f : ℕ → Met) :=
  s.trial k T L K τ cap (fun i => (c i).elastic (f i) K τ)

/-! ## Stability and blow-up -/

lemma few (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma small (p : Pace) : Tendsto p.d deep (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨p.tendsto_d, .of_forall p.d_pos⟩

namespace Collar

variable [SpeedAPI] (h : Collar s k L D o T lo M gate roof f g p c)
include h

/-- Transfer a comparison of sheets to a comparison of residuals, to any
accuracy for which that comparison and our metric control suffice. -/
lemma transfer {U U' : (Idx) → (X) → ℝ} (w : (Idx) → ℝ) {q} (hq : rad q.2 = 1)
    (hu : TendsCAt (k + 5 : ℕ) deep U s.Γ.r q) (hu' : TendsCAt (k + 5 : ℕ) deep U' s.Γ.r q)
    (du : TendsCAt (k + 5 : ℕ) deep (fun i x => w i * (U i x - U' i x)) 0 q)
    (dg : ∀ x, TendsCAt (k + 5 : ℕ) deep
      (fun i y => w i • (metricSeq T f i y - s.g y)) 0 x) :
    TendsCAt (k + 3 : ℕ) deep (fun i x => w i *
      (Aj.res (speed (metricSeq T f i)) (U i) x - Aj.res (speed s.g) (U' i) x)) 0 q := by
  have k₁ : ((k + 3 : ℕ) : ℕ∞ω) + 1 ≤ (k + 5 : ℕ) := by norm_cast; omega
  have k₀ := le_self_add.trans k₁
  exact res_negligible (g' := fun _ => s.g) (few _)
    (rad_pos_iff.mp (hq.symm ▸ zero_lt_one)) (rim_pos.trans (h.geom.bounds q hq).1)
    (h.geom.sliced _) (hu.of_le k₁) (hu'.of_le k₁) (du.of_le k₁)
    ((h.metric _).of_le k₀) (h.cdG.of_le k₁).contDiffAt.tendsCAt ((dg _).of_le k₀)

lemma blowup : Gauge.Blowup (k + 3 : ℕ) deep (collarSeq T c) (metricSeq T f) s.Γ s.g L p.d where
  le := few _
  width q hq := (h.geom.bounds q hq).1
  pos q _ := h.gauge.pos q
  sliced _ _ := h.geom.sliced _
  small := small p
  metric _ _ := (h.metric _).of_le (by norm_cast; omega)
  center _ _ := (h.center _).of_le (by norm_cast; omega)
  scale _ _ := (h.scale₁ _).of_le (by norm_cast; omega)
  residual q hq := by
    have hs : rad (Aj.proj q).2 = 1 := rad_angle _
    have hr := h.transfer (fun i => (p.d i)⁻¹) hs (h.center _)
      h.cdΓ.contDiffAt.tendsCAt (h.center₁ _) h.metric₁
    refine ((Aj.cd_proj hq).tendsCAt.andThen hr).congr (.of_forall fun z => ?_) .rfl
    have hv : Aj.res (speed s.g) s.Γ.r (Aj.proj z.2) = 0 :=
      h.geom.null _ (rad_angle _)
    rw [hv, sub_zero, smul_eq_mul]

lemma hamiltonian (K τ : ℝ) (q : Q) :
    TendsCAt (k + 3 : ℕ) deep
      (fun i => (collarSeq T c i).elastic (metricSeq T f i) K τ) (ham s.B (s.coeff L K) τ) q :=
  h.blowup.tends K τ q

end Collar

/-! ## Characteristics on blocks -/

def index (i j : ℕ) : Idx := (i, -(j : ℤ))

lemma seam_eq (T : ℝ) (j : ℕ) : seam T j = (-(j : ℤ) : ℤ) * T := by
  simp only [seam, Int.cast_neg, Int.cast_natCast, neg_mul]

lemma neg_tends : Tendsto (fun j : ℕ => -(j : ℤ)) atTop atBot :=
  tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

lemma row (i : ℕ) : Tendsto (index i) atTop deep :=
  (tendsto_deeper_mk i).comp neg_tends

local notation "prob" => s.request k T L K τ cap c f

lemma block_eq (i j : ℕ) :
    (prob).block i j =
      char τ ((collarSeq T c (index i j)).elastic (metricSeq T f (index i j)) K τ) := by
  change shift (seam T j) (char τ ((c i).elastic (f i) K τ)) = _
  rw [← char_shift, seam_eq, Gauge.elastic_shift]
  rfl

namespace Collar

variable (h : Collar s k L D o T lo M gate roof f g p c)
include h

lemma converges_radius {ι : Type} {l : Filter ι} (a b : ι → ℕ)
    (he : Tendsto (fun i => index (a i) (b i)) l deep) (q) :
    TendsCAt k l (fun i => shift (seam T (b i)) (c (a i)).radFn)
      (fun y => s.Γ.r (y.1, y.2.1)) q := by
  simp only [seam_eq]
  exact ((h.radius q).reindex he).of_le (by norm_cast; omega)

variable [SpeedAPI]

lemma converges {ι : Type} {l : Filter ι} (a b : ι → ℕ)
    (he : Tendsto (fun i => index (a i) (b i)) l deep) (q) :
    TendsCAt ((prob).J + 1 : ℕ) l (fun i => (prob).block (a i) (b i)) (prob).model q := by
  simp only [block_eq]
  exact char_tendsCAt τ ((h.hamiltonian K τ q).reindex he) (by
    change ((k + 1 + 1 : ℕ) : ℕ∞ω) + 1 ≤ _; norm_cast)

lemma blowup_tail (i : ℕ) :
    Gauge.Blowup (k + 3 : ℕ) atBot (fun j => collarSeq T c (i, j))
      (fun j => metricSeq T f (i, j)) s.Γ s.g L (fun j => p.d (i, j)) where
  le := h.blowup.le
  width := h.blowup.width
  pos := h.blowup.pos
  sliced := h.blowup.sliced
  small := h.blowup.small.comp (tendsto_deeper_mk i)
  metric _ hq := (h.blowup.metric _ hq).reindex (tendsto_deeper_mk i)
  center _ hq := (h.blowup.center _ hq).reindex (tendsto_deeper_mk i)
  scale _ hq := (h.blowup.scale _ hq).reindex (tendsto_deeper_mk i)
  residual _ hq := (h.blowup.residual _ hq).reindex (tendsto_deeper_mk i)

lemma tempered : ∀ᶠ i in atTop, ∀ q : Q, s.Clear gate q.1 q.2.1 →
    SlowCAt atTop (fun j : ℕ => (j : ℝ)) ((prob).block i) q := by
  filter_upwards [h.slow, h.fit.slicedN] with i hi hs q hq
  have hr : rim < rad (sp (s.Γ.pt (q.1, angle q.2.1))) := by
    rw [h.geom.reg.rad_pt trivial (rad_angle _)]
    exact (h.geom.bounds _ (rad_angle _)).1
  have hs' := (h.blowup_tail i).slow K τ (q := q) hq.1 (h.slow_c i _) (h.slow_s i _)
    (hi _ hr hq.2) (.of_forall fun _ _ => hs _) (p.slow_inv i)
  have hc := (h.hamiltonian K τ q).reindex (tendsto_deeper_mk i)
  have hv := (char_slowCAt τ hs' (hc.of_le (by norm_cast; omega))).reindex neg_tends
  simp only [Int.cast_neg, neg_neg, Int.cast_natCast] at hv
  simp_rw [funext (block_eq (s := s) i)]
  exact hv

/-! ## Barriers -/

def topSheet (b : Gauge) (x : X) := b.radius x.1 x.2 1

lemma comparison {q} (hq : rad q.2 = 1) :
    TendsCAt (k + 3 : ℕ) deep (fun i x => (p.d i ^ 2)⁻¹ *
      (Aj.res (speed (metricSeq T f i)) (topSheet (collarSeq T c i)) x -
        Aj.res (speed s.g) (Aj.sheet s.Γ.r L D (p.d i)) x)) 0 q := by
  have hd : TendsCAt (k + 5 : ℕ) deep (fun i _ => p.d i) (fun _ => 0) q :=
    tendsCAt_const p.tendsto_d
  apply h.transfer _ hq _ _ _ h.metric₂
  · exact ((h.center q).sub (h.scale q)).congr
      (.of_forall fun _ => by rw [topSheet, Gauge.radius, mul_one])
      (.of_forall fun _ => sub_zero _)
  · exact ((h.cdΓ.contDiffAt.tendsCAt.sub
        (hd.mul h.gauge.L_cd.contDiffAt.tendsCAt)).sub
        ((hd.pow 2).mul h.gauge.D_cd.contDiffAt.tendsCAt)).congr
      (.of_forall fun _ => rfl) (.of_forall fun _ => by simp)
  · refine (((h.center₂ q).sub (h.scale₂ q)).add
      h.gauge.D_cd.contDiffAt.tendsCAt).congr (.of_forall fun z => ?_)
      (.of_forall fun x => by simp)
    unfold topSheet Gauge.radius Aj.sheet
    have := (p.d_pos z.1).ne'
    field_simp
    ring

omit h [SpeedAPI] in
lemma sign {x y C d : ℝ} (hd : 0 < d) (hy : y ≤ C * d ^ 2)
    (hxy : (d ^ 2)⁻¹ * (x - y) < -C) : x < 0 := by
  have := (inv_mul_lt_iff₀ (sq_pos_of_pos hd)).mp hxy
  linarith

omit h [SpeedAPI] in
lemma diff_shift {U : (X) → ℝ} (hc : ContDiff ℝ ∞ U) (t : ℝ) (x) :
    DifferentiableAt ℝ (shift t U) x :=
  (hc.differentiable (by decide) _).comp x
    ((differentiableAt_const t |>.add differentiableAt_fst).prodMk differentiableAt_snd)

omit [SpeedAPI] in
lemma width {i} (fits : Fits lo roof (c i))
    {t x z} (hx : rad x = 1) (hz : |z| ≤ 1) :
    (c i).radius t x z ∈ Ioo rim stop := by
  have hr := (fits t x z hx hz).1
  exact ⟨h.fit.rim_lt.trans hr.1, hr.2⟩

omit h [SpeedAPI] in
lemma shift_val (T : ℝ) (i : Idx) (t x y) :
    (c i.1).elastic (f i.1) K τ (i.2 * T + t, x, y) =
      (collarSeq T c i).elastic (metricSeq T f i) K τ (t, x, y) :=
  congrFun (Gauge.elastic_shift (c i.1) (f i.1) K τ (i.2 * T)) (t, x, y)

omit [SpeedAPI] h in
lemma on_compact {S : Set (V 3)} (hs : IsCompact S) {P : ℕ → ℝ → V 3 → Prop} (ht : 0 < T)
    (h : ∀ q : X, q.2 ∈ S → ∀ᶠ z in deep ×ˢ 𝓝 q,
      z.2.2 ∈ S → P z.1.1 (z.1.2 * T + z.2.1) z.2.2) :
    ∀ᶠ i in atTop, ∀ t, ∀ x ∈ S, P i t x := by
  have r := deep_on hs (P := fun i x => x ∈ S → P i.1 i.2 x) ht h
  exact (eventually_deeper.mp r).1.mono fun i hi t x hx => hi t x hx hx

lemma upper_sphere (K τ : ℝ) : ∀ᶠ i in atTop, ∀ t, ∀ x, rad x = 1 → Fits lo roof (c i) →
    (c i).elastic (f i) K τ (t, x, 1, 0) < 0 := by
  obtain ⟨C, neg, up⟩ := h.gauge.upper
  refine on_compact (isCompact_rad_eq _) h.T_pos ?_
  intro q hq
  filter_upwards [(h.comparison hq).tendsto.eventually (gt_mem_nhds (neg_pos.mpr neg)),
    tendsto_fst.eventually ((small p).eventually up)] with z hz hu hx fits
  have hr : rim < (collarSeq T c z.1).radius z.2.1 z.2.2 1 :=
    (h.width fits hx (by rw [abs_one])).1
  rw [shift_val T z.1, Gauge.elastic_res hx hr.le
    (diff_shift (h.cd_c _) _ _) (diff_shift (h.cd_s _) _ _)]
  exact div_neg_of_neg_of_pos (sign (p.d_pos _) (hu z.2 hx) hz) (h.pos _ _)

lemma upper (hp : 0 < K) (τ : ℝ) : ∀ᶠ i in atTop, ∀ t x,
    (c i).elastic (f i) K τ (t, x, 1, 0) < 0 := by
  filter_upwards [h.upper_sphere K τ, h.fits] with i hi fits t x
  by_cases hx : rad x = 1
  · exact hi _ _ hx fits
  rw [Gauge.elastic_zero_momentum, mul_one]
  have he := (Ambient.err_nonneg x).lt_of_ne' (mt Ambient.err_zero.mp hx)
  exact sub_neg.mpr <| (mul_nonpos_of_nonneg_of_nonpos (Ambient.chi_nonneg x)
    (hi _ _ (rad_angle _) fits).le).trans_lt (mul_pos hp he)

variable {a : ℕ → ℝ → V 3}

lemma lower (hp : 0 < K) (τ R : ℝ) (tie : Tether s T f c a) :
    ∀ᶠ i in atTop, ∀ t, ∀ x ∈ Metric.closedBall (0 : V 3) 10,
      1 / 3 ≤ R * ‖x - angle (a i t)‖ → 0 < (c i).elastic (f i) K τ (t, x, -1, 0) := by
  apply on_compact (isCompact_closedBall ..) h.T_pos
  intro q _
  have ht : Tendsto (fun z => z.2.1) (deep ×ˢ 𝓝 q) (𝓝 q.1) := tendsto_snd.fst_nhds
  have hx : Tendsto (fun z => z.2.2) (deep ×ˢ 𝓝 q) (𝓝 q.2) := tendsto_snd.snd_nhds
  by_cases off : q.2 = s.pin q.1
  · have hsep : R * ‖q.2 - s.pin q.1‖ < 1 / 3 := by rw [off]; norm_num
    have hv := (tie.tracks q.1).comp (tendsto_fst.prodMk ht)
    filter_upwards [((hx.sub hv).norm.const_mul R).eventually (gt_mem_nhds hsep)] with _ ne _ ge
    exact False.elim (not_lt.mpr ge ne)
  · have ht' := (h.hamiltonian K τ (q.1, q.2, -1, 0)).tendsto.comp
      (tendsto_fst.prodMk (ht.prodMk_nhds (hx.prodMk_nhds tendsto_const_nhds)))
    have pos : 0 < ham s.B (s.coeff L K) τ (q.1, q.2, -1, 0) := by
      simpa [ham] using h.coeff_neg hp off
    filter_upwards [ht'.eventually (lt_mem_nhds pos)] with z hv _ _
    rw [shift_val T z.1]
    exact hv

omit [SpeedAPI] in
lemma cc (i) (x) : ContDiffAt ℝ 1 (c i).center x :=
  (h.cd_c i).contDiffAt.of_le (by decide)
omit [SpeedAPI] in
lemma cs (i) (x) : ContDiffAt ℝ 1 (c i).scale x :=
  (h.cd_s i).contDiffAt.of_le (by decide)

open RadGraph

lemma barriers (hp : 0 < K) (τ R : ℝ) (tie : Tether s T f c a) :
    ∀ᶠ i in atTop, ∃ b, Barriers τ ((c i).elastic (f i) K τ) (Iic T) R b := by
  filter_upwards [tie.good, h.fits, h.fit.slicedN, h.upper hp τ, h.lower hp τ R tie] with
    i ha fits hs up low
  let γ := fun t => tx t (a i t)
  have rad1 (t) : rad (base (γ t)).2 = 1 := rad_angle _
  refine ⟨fun t => ((base (γ t)).2, (c i).height (γ t)), {
    angle := fun t _ => (norm_le_rad _).trans_lt (by rw [rad1]; norm_num)
    height := fun t _ => (ha.2 t).1
    path := ?_
    upper := fun t _ x _ => up t x
    lower := fun t _ x hx he => low t x
      (by simpa [Metric.mem_closedBall] using hx.le) (by simpa [base, γ] using he)
  }⟩
  intro t _
  obtain ⟨hz, v, hv, ht⟩ := ha.2 t
  have width := h.width fits (t := (base (γ t)).1) (rad1 t) (hz.trans (by norm_num))
  have ne := (h.pos i (base (γ t))).ne'
  have alive : sp (γ t) ≠ 0 := rad_pos_iff.mp (by
    rw [← Gauge.radius_height ne]
    exact rim_pos.trans width.1)
  have bd := ((cd_base (k := 1) alive).differentiableAt one_ne_zero).hasFDerivAt.snd
  have htD := (Gauge.height_cd alive (h.cc _ _) (h.cs _ _) ne).differentiableAt one_ne_zero
  have hγ : HasDerivWithinAt γ (tx 1 v) (Ici t) t :=
    (txCLE 3).hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_id _ _).prodMk hv)
  have cγ : ContinuousAt γ t :=
    (txCLE 3).continuous.continuousAt.comp (continuousAt_id.prodMk ha.1.continuousAt)
  refine ⟨(bd.continuousAt.comp cγ).prodMk (htD.continuousAt.comp cγ), _,
    (bd.prodMk htD.hasFDerivAt).comp_hasDerivWithinAt t hγ, ?_⟩
  intro P _
  have us := (Gauge.elastic_support K τ P (rad1 t) width.1.le
    (h.cc _ _) (h.cs _ _) (h.pos _ _) (hs _)).2
  rw [Gauge.place_height ne] at us
  exact sub_lt_iff_lt_add.mp (us _ rfl ht)

/-! ## Regularity and assembly -/

lemma regular (K τ : ℝ) :
    ∀ᶠ i in atTop, ContDiff ℝ (k + 5 : ℕ) ((c i).elastic (f i) K τ) := by
  have he : ((k + 5 : ℕ) : ℕ∞ω) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using few (k + 5 + 1)
  filter_upwards [h.fit.cdN, h.fit.slicedN] with i hc hs
  exact Gauge.elastic_cd (few _) _ _ (fun _ _ => ((h.cd_c _).of_le he).contDiffAt)
    (fun _ _ => ((h.cd_s _).of_le he).contDiffAt) (fun _ _ => h.pos _ _) hc hs

lemma solved (plan : Blueprint s k T gate L K τ cap) (tie : Tether s T f c a) :
    (prob).Valid := by
  have seams : Seams (prob) := plan.seams _
  exact {
    one_le := Nat.succ_pos k
    pos := h.T_pos
    compact := plan.compact
    small := plan.small
    reg := (h.regular K τ).mono fun _ hc =>
      Gauge.elastic_reg plan.scale (hc.of_le (by norm_cast; omega))
    cd := (h.regular K τ).mono fun _ hc => char_contDiff τ hc (by
      change ((k + 1 + 1 : ℕ) : ℕ∞ω) + 1 ≤ _; norm_cast; omega)
    barriers := fun R _ => h.barriers plan.damping τ R tie
    tends := h.converges _ _ (tendsto_deeper_of_fst tendsto_fst)
    tail := .of_forall fun i => h.converges _ _ (row i)
    triangular := seams.triangular
    bunch := seams.bunch
    momentum := seams.momentum
    pin := seams.pin
    gate := h.tempered.mono fun i hi _ hx y _ _ ht => hi _ (plan.clear_mixed hx y ht)
  }

lemma clear : ∀ᶠ z in atTop ×ˢ 𝓝 (s.src, s.Γ.r (0, s.src)),
    rad z.2.1 = 1 → z.2.2 < gate.r (seam T z.1, z.2.1) := by
  rw [← pin_zero]
  have unit := h.geom.rad_pin 0
  have he := (h.geom.through unit).mp (h.fit.pin 0)
  have hc : ∀ᶠ y in 𝓝 (s.pin 0, s.Γ.r (0, s.pin 0)), y.2 < gate.r (0, y.1) :=
    continuousAt_snd.eventually_lt
      ((h.fit.gate_cont _ unit).comp (continuousAt_const.prodMk continuousAt_fst)) he
  filter_upwards [tendsto_snd.eventually hc] with z hz _
  rwa [seam_eq, ← add_zero ((-(z.1 : ℤ) : ℤ) * T), h.repeats h.fit.gate_period]

lemma valid (i : ℕ) (fits : Fits lo roof (c i)) (slice : ∀ q, Sliced (g i q))
    (far : (c i).Far (g i) o) :
    (c i).Valid (g i) o τ ((c i).elastic (g i) K τ) where
  center_cd := h.cd_c i
  scale_cd := h.cd_s i
  pos := h.pos i
  width _ := h.width fits
  shrinks := h.shrinks i
  far := far
  support t x z P _ hx hz :=
    (Gauge.elastic_support K τ P hx (h.width fits hx hz).1.le (h.cc _ _) (h.cs _ _)
      (h.pos _ _) (slice _)).1
  smooth t x z P _ hx hz hc :=
    char_contDiffAt _ (Gauge.elastic_cd_sphere le_rfl _ _ _ hx (h.width fits hx hz).1.le
      (h.cd_c i).contDiffAt (h.cd_s i).contDiffAt (h.pos _ _) hc (slice _)) (by decide)

lemma input {r} (model : (s.model r).Good T) (plan : Blueprint s k T gate L K τ cap)
    (far : ∀ᶠ i in atTop, (c i).Far (g i) o) (tie : Tether s T f c a) :
    Input k o T lo M gate roof (s.model r) g := by
  refine ⟨prob, c, {
    one_le := h.geom.k_pos
    times := h.fit.times
    rim_lt := h.fit.rim_lt
    model_good := model
    model_bound := h.fit.model_bound
    gate_clear := h.clear
    valid := h.solved plan tie
    T_eq := rfl
    budget := le_rfl
    source := plan.src
    base := plan.good.field_fst plan.scale.ne'
    eventually_at := ?_
    tends := h.converges_radius _ _ (tendsto_deeper_of_fst tendsto_comap)
  }⟩
  filter_upwards [h.fit.cd, h.fit.conformal, h.fit.slicedN, h.fits, far] with i cd conf sl fits far
  have slice (q) : Sliced (g i q) := by
    obtain ⟨_, pos, eq⟩ := conf q
    rw [eq]
    exact (sl q).smul pos
  exact {
    metric := fun _ _ => ⟨cd.contDiffAt, .of_forall slice⟩
    valid := show (c i).Valid (g i) o τ ((c i).elastic (f i) K τ) from
      Gauge.elastic_conformal conf ▸ h.valid i fits slice far
    fit := fun _ hx hz => ⟨(fits _ _ _ hx hz).1.1.le, (fits _ _ _ hx hz).2.le⟩
    tail := h.converges_radius _ _ (row i)
  }

end Collar

public theorem solver [AjAPI] [SpeedAPI] [Geometry.TubeAPI] [Lor.PathTheory] : FitAPI where
  ready {s k _} valid := by
    obtain ⟨L, D, h⟩ := AjAPI.gauge valid.toLocal
    have rate : Scaled s k L D := ⟨valid.toLocal, h⟩
    filter_upwards [rate.prepare] with n hn
    obtain ⟨r, prep⟩ := hn
    refine ⟨r, prep.model, ?_⟩
    intro o lo M gate roof f g fit
    obtain ⟨K, τ, cap, plan⟩ := prep.plan gate fit.gate_cont fit.pin
    have basis : Basis s k L D o (n * s.P) lo M gate roof f g :=
      ⟨rate, ⟨n, prep.pos, rfl⟩, fit⟩
    obtain ⟨p, c, collar, far, a, tie⟩ := basis.collar valid
    exact collar.input prep.model plan far tie

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.Scene.solver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene
