module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Smooth

-- end internal

/-!
# Ruling trajectories: geometric identities

Early realization (`Deep`) through the comoving chart implies master
realization (`Runs`), including the state identity `Deep.push`.
More precisely:
* `Deep.runs`, `Deep.push`: transfer to master.
* `Runs`: open in (time, label); null Hamilton equations, preservation of
  tautological form, physical parallel transport.
* `Same`: congruence for fields agreeing through a leg.
* `Sweep.Leg.follow`: realize a piece of the trajectory using another chart.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false
open scoped Accelerate

open Filter Topology Set Function
open Ray (Phase)

variable {L : Launch} {s r : ℝ} {w : Phase 3} {x : X 4}

/-! ## Moving through a chart

The shared calculation for transferring trajectories through
a regular chart, possibly conformal: `Sweep.path_ticks`. For the
early chart the speed will be identically one. For the general
case the integration of this speed comes at the end of the file. -/

/-- Data to switch charts: master coordinates `F` as a function
of the alternative coordinates, metric `H` and conformal factor
`exp(2b)` in alternative coordinates (`exp(2b) H` is the pullback). -/
structure Sweep where
  F : X 4 → X 4
  H : X 4 → Mat 4
  b : X 4 → ℝ

namespace Sweep
variable (S : Sweep) (L : Launch)

structure Reg (x : X 4) : Prop where
  smooth : CAt 3 S.F x
  det : (jac S.F x).det ≠ 0
  temporal : TemporalAt 2 S.H x
  scale : CAt 2 S.b x
  pull : pullMetric S.F L.G =ᶠ[𝓝 x] fun y => Real.exp (2 * S.b y) • S.H y
  metric : MetricAt 3 L.G (S.F x)
  clock : CAt 2 L.T (S.F x)
  oriented : Oriented (L.G (S.F x)) (L.T (S.F x))

/-- Reduced phase in sweep to full phase in master. -/
@[expose] def push (t : ℝ) (z : Phase 3) : Phase 4 :=
  let x := Ray.event t z
  (S.F x, (jac S.F x).inv.tp.mv (Ray.momentum S.H 0 t z))

/-- Speed of the master clock with respect to sweep time. -/
@[expose] def speed (t : ℝ) (z : Phase 3) : ℝ :=
  L.T (S.F (Ray.event t z)) ⬝ᵥ
    (fderiv ℝ S.F (Ray.event t z) (Ray.event 1 (Ray.rhs S.H 0 t z)))

end Sweep

-- begin internal

private lemma vf_eq (L : Launch) (p : Phase 4) :
    L.vf p = (L.rate p)⁻¹ • Coord.fullRhs L.G p := by
  unfold vf vel
  rw [conn_smul, Mat.tp_smul, Mat.smul_mv]
  rfl

/-- A null phase curve ticking at (possibly signed) speed `d` at a point. -/
private structure Ticks (L : Launch) (y : ℝ → Phase 4) (t d : ℝ) : Prop where
  null : (L.G (y t).1).inv.bil (y t).2 (y t).2 = 0
  nz : d ≠ 0
  pos : 0 < d ↔ L.Ready (y t)
  deriv : HasDerivAt y (d • L.vf (y t)) t

private lemma ticks {y : ℝ → Phase 4} {t a : ℝ} {v : X 4}
    (hg : MetricAt 3 L.G (y t).1) (ho : Oriented (L.G (y t).1) (L.T (y t).1))
    (hc : CAt 2 L.T (y t).1)
    (ha : 0 < a)
    (hn : Coord.NullAt L.G (fun t => (y t).1) (fun t => (y t).2) a univ t)
    (hv : HasDerivAt (fun t => (y t).1) v t) (hv0 : v ≠ 0) :
    Ticks L y t (L.T (y t).1 ⬝ᵥ v) := by
  have e := hv.unique (hasDerivWithinAt_univ.mp hn.deriv)
  have hd : L.T (y t).1 ⬝ᵥ v ≠ 0 := by
    intro hz
    have hp := ho.pos hv0 hz
    rw [e, Mat.bil_smul_left, Mat.bil_smul_right, ho.isMetric.bil_inv_mv,
      hn.null, smul_zero, smul_zero] at hp
    exact lt_irrefl _ hp
  have eq : L.T (y t).1 ⬝ᵥ v = a * L.rate (y t) := by rw [e, dotProduct_smul]; rfl
  rw [eq] at hd ⊢
  refine ⟨hn.null, hd, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left ha]
    exact ⟨fun h => ⟨hg, ho, hc, h⟩, Ready.rate⟩
  · rw [vf_eq, smul_smul, mul_inv_cancel_right₀ (right_ne_zero_of_mul hd)]
    exact hasDerivWithinAt_univ.mp (Coord.hamAt_iff.mp hn.toHamAt)

namespace Sweep

private def path (S : Sweep) (a : ℝ) (z : Phase 3) (t : ℝ) :=
  S.push t (Ray.flow S.H 0 a t z)

private lemma path_ticks {S : Sweep} {a t : ℝ} {z : Phase 3}
    (h : Ray.Flows S.H 0 a t z)
    (hr : S.Reg L (Ray.event t (Ray.flow S.H 0 a t z))) :
    Ticks L (S.path a z) t (S.speed L t (Ray.flow S.H 0 a t z)) := by
  -- Transfer the pointwise null Hamilton equations into master.
  let p := S.path a z
  let y := fun r => Ray.flow S.H 0 a r z
  let x := fun r => Ray.event r (y r)
  let q := fun r => Ray.momentum S.H 0 r (y r)
  let f := fun z => Real.exp (2 * S.b z)
  let d := Ray.tick S.H 0 t (y t)
  let σ := f (x t) * d
  have hg := h.good
  have hf : CAt 1 f (x t) :=
    (contDiffAt_const.mul (hr.scale.lower (by decide))).exp
  have hs : 0 < σ := mul_pos (Real.exp_pos _) hg.tick_pos
  have ha := h.along (I := univ)
  have h₁ : Coord.NullAt S.H x q d univ t := by
    have := ha.nullAt
    rw [one_mul] at this
    exact this
  have h₂ := (Coord.nullAt_conf (x := x)
    (hr.temporal.metricAt.lower (by decide)) hf (Real.exp_pos _).ne').mpr h₁
  have h₃ := h₂.congr_metric hr.pull.symm.self_of_nhds hr.pull.symm.fderiv_eq
  have hn : Coord.NullAt L.G (fun r => (p r).1) (fun r => (p r).2) σ univ t :=
    h₃.map (hr.smooth.lower (by decide)) hr.det (hr.metric.lower (by decide))
  -- Base velocity in master. It doesn't vanish: `u` has first entry 1.
  let u := Ray.event 1 (Ray.rhs S.H 0 t (y t))
  let v := fderiv ℝ S.F (x t) u
  have hu : HasDerivAt x u t := by
    unfold u
    rw [hg.base]
    exact hasDerivWithinAt_univ.mp h₁.deriv
  have hv : HasDerivAt (fun r => (p r).1) v t :=
    (hr.smooth.diff (by decide)).hasFDerivAt.comp_hasDerivAt t hu
  have hv0 : v ≠ 0 := by
    intro hz
    have hu0 : u = 0 := Mat.mv_injective hr.det (by rw [Mat.mv_zero, jac_mv]; exact hz)
    have h0 : u 0 = 1 := X.cons_zero ..
    rw [hu0] at h0
    exact zero_ne_one h0
  exact (ticks (L := L) (y := p) hr.metric hr.oriented hr.clock hs hn hv hv0 :)

end Sweep

-- end internal

/-! ## The early chart -/

lemma Chart.moving (h : L.Chart x) : TemporalAt 3 L.moving x := /-impl-/
  h.pullback

lemma Chart.deep (h : L.Chart (Ray.event L.lo w)) (hn : w.2 ≠ 0) : L.Deep L.lo w := /-impl-/ by
  refine ⟨(h.good hn).flows, ?_⟩
  simpa [Z] using h

namespace Deep

lemma mono (h : L.Deep s w) (hr : r ∈ uIcc L.lo s) : L.Deep r w := /-impl-/
  ⟨h.flows.mono hr, fun _ ht => h.chart _ (uIcc_subset_uIcc_left hr ht)⟩

set_option linter.unusedVariables false in -- `start` doesn't require the realization
lemma start (h : L.Deep s w) : L.Z L.lo w = w := /-impl-/ Ray.flow_self

lemma nz (h : L.Deep s w) : (L.Z s w).2 ≠ 0 := /-impl-/
  (Ray.radicand_zero_pos h.flows.good.metric.temporal).mp h.flows.good.rad

-- begin internal

private lemma of_plot {Y F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Y → Prop} {f : Y → F} {y : Y}
    (h : (∀ᶠ q : ℝ × Y in 𝓝 (0, y), P q.2) ∧ CAt 2 (fun q => f q.2) ((0 : ℝ), y)) :
    (∀ᶠ z in 𝓝 y, P z) ∧ CAt 2 f y := by
  have hi : Tendsto (fun z => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨(hi.eventually h.1 :), (h.2.right :)⟩

private lemma germ (h : L.Deep s w) :
    (∀ᶠ p in 𝓝 (s, w), L.Deep p.1 p.2) ∧ CAt 2 (uncurry L.Z) (s, w) :=
  of_plot (plot (M := fun _ => L) (p := (0 : ℝ)) h (by decide)
    (.of_forall fun _ => rfl) (fun t ht => (h.chart t ht).reg _))

-- end internal

lemma reg (h : L.Deep s w) : CAt 2 (uncurry L.Z) (s, w) := /-impl-/
  h.germ.2

lemma eventually (h : L.Deep s w) : ∀ᶠ p in 𝓝 (s, w), L.Deep p.1 p.2 := /-impl-/
  h.germ.1

end Deep

-- begin internal

private lemma realize {y : ℝ → Phase 4}
    (hc : L.Chart (Ray.event L.lo w)) (hn : w.2 ≠ 0) (hi : y L.lo = L.push L.lo w)
    (hd : ∀ r ∈ uIcc L.lo s, L.Ready (y r) ∧ HasDerivAt y (L.vf (y r)) r) :
    L.Runs s w ∧ L.state s w = y s := by
  have sol : Ode.Sol (fun _ => L.vf) y (uIcc L.lo s) :=
    fun r hr => ⟨(hd r hr).1.regular _, (hd r hr).2.hasDerivWithinAt⟩
  have he (r) (hr : r ∈ uIcc L.lo s) : L.state r w = y r := by
    rw [state, ← hi]
    exact (sol.mono (uIcc_subset_uIcc_left hr)).flow_eq
  exact ⟨⟨hc, hn, ⟨y, sol, hi⟩, fun r hr => by rw [he r hr]; exact (hd r hr).1⟩,
    he s right_mem_uIcc⟩

private def early (L : Launch) : Sweep :=
  ⟨L.C, L.moving, fun _ => 0⟩

private lemma Chart.early_reg (h : L.Chart x) : L.early.Reg L x := by
  refine ⟨h.smooth.lower (by decide), h.det,
    h.pullback.of_le (by decide), contDiffAt_const, ?_,
    h.metric.metricAt, CAt.congr contDiffAt_const h.clock, ?_⟩
  · simp only [early, mul_zero, Real.exp_zero, one_smul]
    exact EventuallyEq.rfl
  change Oriented (L.G (L.C x)) (L.T (L.C x))
  rw [h.clock.self_of_nhds]
  exact h.metric.temporal

private lemma Deep.ticks (h : L.Deep s w) :
    Ticks L (fun t => L.push t (L.Z t w)) s 1 := by
  have hc := h.chart s right_mem_uIcc
  have he : L.early.speed L s (L.Z s w) = 1 := by
    change L.T (L.C _) ⬝ᵥ fderiv ℝ L.C _ _ = 1
    rw [hc.clock.self_of_nhds, dtCov_dot, ← jac_mv, Mat.mv_apply, hc.row,
      ← dotProduct, dtCov_dot]
    exact X.cons_zero ..
  rw [← he]
  exact (Sweep.path_ticks (S := L.early) h.flows hc.early_reg :)

private lemma Deep.realized (h : L.Deep s w) :
    L.Runs s w ∧ L.state s w = L.push s (L.Z s w) := by
  apply realize (y := fun t => L.push t (L.Z t w))
  · simpa only [h.start] using h.chart L.lo left_mem_uIcc
  · simpa only [h.start] using (h.mono left_mem_uIcc).nz
  · rw [h.start]
  intro t ht
  have hv := (h.mono ht).ticks
  exact ⟨hv.pos.mp one_pos, by simpa only [one_smul] using hv.deriv⟩

private lemma state_lo : L.state L.lo w = L.push L.lo w :=
  Ode.flow_self

-- end internal

lemma Deep.runs (h : L.Deep s w) : L.Runs s w := /-impl-/
  h.realized.1

lemma Deep.push (h : L.Deep s w) : L.state s w = L.push s (L.Z s w) := /-impl-/
  h.realized.2

/-! ## Running in master -/

namespace Runs

lemma mono (h : L.Runs s w) (hr : r ∈ uIcc L.lo s) : L.Runs r w := /-impl-/
  h.restrict hr

set_option linter.unusedVariables false in -- `start` doesn't require the realization
lemma start (h : L.Runs s w) : L.state L.lo w = L.push L.lo w := /-impl-/
  state_lo

lemma endReady (h : L.Runs s w) : L.Ready (L.state s w) := /-impl-/
  h.ready s right_mem_uIcc

lemma deriv (h : L.Runs s w) :
    HasDerivAt (fun r => L.state r w) (L.vf (L.state s w)) s := /-impl-/
  h.flows.hasDerivAt

-- begin internal

private lemma germ (h : L.Runs s w) :
    (∀ᶠ p in 𝓝 (s, w), L.Runs p.1 p.2) ∧ CAt 2 (uncurry L.state) (s, w) := by
  let p : ℝ := 0
  apply Deep.of_plot
  refine plot (M := fun _ => L) (p := p) (a := L.lo) h ?_ ?_
    (fun t ht => (h.ready t ht).master p)
  · have ht : Tendsto (fun q => (L.lo, q.2)) (𝓝 (p, w)) (𝓝 (L.lo, w)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    filter_upwards [ht.eventually (h.chart.deep h.nz).eventually] with q hq
    exact hq.runs
  · have hc := ((h.chart.reg p).push h.nz).comp (p, w)
      (contDiffAt_fst.prodMk ((contDiffAt_const (c := L.lo)).prodMk contDiffAt_snd))
    exact CAt.congr hc (.of_forall fun _ => state_lo)

private lemma ham (h : L.Runs s w) :
    Coord.HamAt L.G (fun r => L.E r w) (fun r => L.N r w)
      (L.rate (L.state s w))⁻¹ univ s := by
  rw [Coord.hamAt_iff, hasDerivWithinAt_univ]
  have hd := h.deriv
  rw [vf_eq] at hd
  exact hd

private lemma deriv_E (h : L.Runs s w) :
    HasDerivAt (fun r => L.E r w) (L.vel (L.state s w)) s :=
  hasDerivWithinAt_univ.mp h.ham.deriv

private lemma constant (f : ℝ → ℝ) (hf : ∀ t ∈ uIcc r s, HasDerivAt f 0 t) : f s = f r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0)
    hf intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm

-- end internal

lemma reg (h : L.Runs s w) : CAt 2 (uncurry L.state) (s, w) := /-impl-/
  h.germ.2

lemma eventually (h : L.Runs s w) : ∀ᶠ p in 𝓝 (s, w), L.Runs p.1 p.2 := /-impl-/
  h.germ.1

lemma clock (h : L.Runs s w) : L.T (L.E s w) ⬝ᵥ L.vel (L.state s w) = 1 := /-impl-/ by
  rw [vel, dotProduct_smul, smul_eq_mul]
  exact inv_mul_cancel₀ h.endReady.rate.ne'

lemma time (h : L.Runs s w) (hT : ∀ r ∈ uIcc L.lo s, L.T (L.E r w) = dtCov) :
    L.E s w 0 = s := /-impl-/ by
  have hi : L.E L.lo w 0 = L.lo := by
    rw [E, h.start]
    exact h.chart.time.self_of_nhds.trans (X.cons_zero ..)
  have hd (r) (hr : r ∈ uIcc L.lo s) : HasDerivAt (fun t => L.E t w 0) 1 r := by
    have hc := (h.mono hr).clock
    rw [hT _ hr, dtCov_dot] at hc
    rw [← hc]
    exact hasDerivAt_pi.mp (h.mono hr).deriv_E 0
  have hc := constant (r := L.lo) (s := s) (fun t => L.E t w 0 - t) fun r hr => by
    have h0 := (hd r hr).sub (hasDerivAt_id r)
    rw [sub_self] at h0
    exact h0
  exact sub_eq_zero.mp (hc.trans (by rw [hi, sub_self]))

-- begin internal

private lemma along (h : L.Runs s w) {P : X 4 → Prop}
    (hp : ∀ t ∈ uIcc L.lo s, ∀ᶠ x in 𝓝 (L.E t w), P x) :
    ∀ᶠ q in 𝓝 (s, w), ∀ t ∈ uIcc L.lo q.1, P (L.E t q.2) := by
  apply Ray.eventually_uIcc continuousAt_const continuousAt_fst
  intro t ht
  have hm : Tendsto (fun q => (q.2, q.1.2)) (𝓝 ((s, w), t)) (𝓝 (t, w)) :=
    continuousAt_snd.prodMk_nhds continuousAt_fst.snd
  exact (hm.eventually ((h.mono ht).reg.fst.continuousAt.eventually (hp t ht)) :)

private lemma metric (h : L.Runs s w) : MetricAt 1 L.G (L.E s w) :=
  h.endReady.metric.lower (by decide)

-- end internal

lemma time_germ (h : L.Runs s w) (hT : ∀ r ∈ uIcc L.lo s,
    L.T =ᶠ[𝓝 (L.E r w)] (fun _ => dtCov)) :
    ∀ᶠ p in 𝓝 (s, w), L.E p.1 p.2 0 = p.1 := /-impl-/ by
  filter_upwards [h.eventually, h.along hT] with q hq ht
  exact hq.time ht

lemma nullAt (h : L.Runs s w) :
    Coord.NullAt L.G (fun r => L.E r w) (fun r => L.N r w)
      (L.rate (L.state s w))⁻¹ univ s := /-impl-/ by
  refine ⟨h.ham, ?_⟩
  refine (Coord.inv_bil_const (a := fun t => (L.rate (L.state t w))⁻¹)
    (fun t ht => (h.mono ht).ham.mono (subset_univ _))
    (fun t ht => (h.mono ht).metric) (ordConnected_uIcc)
    left_mem_uIcc right_mem_uIcc).trans ?_
  have hd := h.chart.deep h.nz
  rw [E, N, hd.push]
  exact hd.ticks.null

-- begin internal

private lemma orth (h : L.Runs s w) : L.N s w ⬝ᵥ L.vel (L.state s w) = 0 := by
  rw [vel, dotProduct_smul, ← Mat.bil_eq_dot]
  change _ • (L.G (L.E s w)).inv.bil (L.N s w) (L.N s w) = 0
  rw [h.nullAt.null, smul_zero]

-- end internal

lemma light (h : L.Runs s w) :
    Lightlike (L.G (L.E s w)) (L.T (L.E s w)) (L.vel (L.state s w)) := /-impl-/ by
  refine ⟨?_, by rw [h.clock]; exact one_pos⟩
  change (L.G (L.E s w)).bil (_ • (L.G (L.E s w)).inv.mv (L.N s w)) (L.vel _) = 0
  rw [Mat.bil_smul_left, h.metric.isMetric.bil_inv_mv_left, h.orth, smul_zero]

-- begin internal

private lemma taut_const (h : L.Runs s w) (v : Phase 3) :
    L.N s w ⬝ᵥ fderiv ℝ (L.E s) w v =
      L.N L.lo w ⬝ᵥ fderiv ℝ (L.E L.lo) w v := by
  have hc (t) (ht : t ∈ uIcc L.lo s) := (h.mono ht).reg.comp (w, t)
    (contDiffAt_snd.prodMk contDiffAt_fst)
  refine Coord.momentum_const (x := fun w t => L.E t w) (p := fun w t => L.N t w)
    (a := fun w t => (L.rate (L.state t w))⁻¹) ordConnected_uIcc
    (fun _ ht => (h.mono ht).metric) ?_
    (fun t ht => (hc t ht).fst)
    (fun t ht => CAt.lower (hc t ht).snd (by decide)) ?_
    left_mem_uIcc right_mem_uIcc v
  · intro t ht
    have hm : Tendsto (fun w => (t, w)) (𝓝 w) (𝓝 (t, w)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hm.eventually (h.mono ht).eventually] with z hz
    exact hz.nullAt.mono (subset_univ _)
  · intro t ht
    have hr := h.ready t ht
    have ha := ((hr.master w).rate.inv hr.rate.ne').comp (w, t)
      (contDiffAt_fst.prodMk (hc t ht))
    exact CAt.lower ha (by decide)

private lemma taut_start (hc : L.Chart (Ray.event L.lo w)) (v : Phase 3) :
    L.N L.lo w ⬝ᵥ fderiv ℝ (L.E L.lo) w v = w.2 ⬝ᵥ v.1 := by
  have he : L.E L.lo = L.C ∘ Ray.event L.lo := funext fun w => by rw [E, state_lo]; rfl
  have hd : DifferentiableAt ℝ (Ray.event L.lo) w :=
    ((Ray.event_reg L.lo w).right.diff le_top :)
  have hv : fderiv ℝ (Ray.event L.lo) w v = X.cons 0 v.1 := by
    unfold Ray.event
    rw [X.fderiv_cons (differentiableAt_const L.lo) differentiableAt_fst]
    simp [hasFDerivAt_fst.fderiv]
  rw [he, fderiv_comp w (hc.smooth.diff (by decide)) hd,
    ContinuousLinearMap.comp_apply, hv, ← jac_mv, N, state_lo]
  change ((jac L.C (Ray.event L.lo w)).inv.tp.mv (Ray.momentum _ _ _ _)) ⬝ᵥ _ = _
  rw [dotProduct_comm, Mat.dot_tp_mv, Mat.inv_mv_mv hc.det]
  rw [Ray.momentum, Ray.cov, X.dot_cons, mul_zero, zero_add]

-- end internal

/-- Pullback of the tautological form to (time, label): simply the
tautological form on reduced phase. Hence the exact normalization
against label variations. -/
lemma taut (h : L.Runs s w) (v : ℝ × Phase 3) :
    L.N s w ⬝ᵥ (fderiv ℝ (uncurry L.E) (s, w) v) = w.2 ⬝ᵥ v.2.1 := /-impl-/ by
  obtain ⟨ds, dw⟩ := v
  have hd : DifferentiableAt ℝ (uncurry L.E) (s, w) := CAt.diff h.reg.fst (by decide)
  have dt : fderiv ℝ (fun t => L.E t w) s ds = ds • L.vel (L.state s w) := by
    rw [h.deriv_E.hasFDerivAt.fderiv]
    rfl
  rw [fderiv_uncurry hd, dt, dotProduct_add, dotProduct_smul, h.orth, smul_zero,
    zero_add, h.taut_const, taut_start h.chart]

lemma nullAt_g (h : L.Runs s w) :
    Coord.NullAt L.g (fun r => L.E r w) (fun r => L.N r w)
      (Real.exp (-2 * L.E s w 0) / L.rate (L.state s w)) univ s := /-impl-/ by
  rw [div_eq_mul_inv]
  exact (Coord.nullAt_conf (x := fun r => L.E r w) h.metric scale_reg
    (Real.exp_pos _).ne').mpr h.nullAt

/-! ## Parallel transport (physical) -/

lemma B_reg (h : L.Runs s w) (hm : L.Runs L.mid w) :
    CAt 2 (uncurry L.B) (s, w) := /-impl-/ by
  let p : ℝ := 0
  have hB := plot_B (M := fun _ => L) (p := p) (s := s) (w := w)
    contDiffAt_const (fun t ht => (hm.between h ht).endReady.master p)
    (fun t ht => ((hm.between h ht).reg.comp (p, t, w) contDiffAt_snd :))
  exact (hB.right :)

-- begin internal

private lemma coeff (h : L.Runs s w) (hm : L.Runs L.mid w) :
    Ode.Coeff (fun r => L.A (L.state r w)) L.mid s := by
  intro r hr
  have ht := hm.between h hr
  have hx := ht.reg.left
  have := ht.endReady.coeff.comp r hx
  exact this.of_le bot_le

-- end internal

set_option linter.unusedVariables false in -- `B_init` doesn't require the realization
lemma B_init (hm : L.Runs L.mid w) : L.B L.mid w = 1 := /-impl-/
  Ode.prop_self

lemma B_parallel (h : L.Runs s w) (hm : L.Runs L.mid w) (v : X 4) :
    Coord.CovAt L.g (L.E s w) (L.vel (L.state s w)) (fun r => L.B r w v) 0 univ s := /-impl-/ by
  rw [Coord.CovAt, zero_sub]
  have hd := (h.coeff hm).hasDerivAt_apply v
  rw [A_eq] at hd
  exact hd.hasDerivWithinAt

-- begin internal

private lemma g_metric (h : L.Runs s w) : MetricAt 1 L.g (L.E s w) :=
  h.metric.conformal scale_reg (Real.exp_pos _).ne'

private lemma N_parallel (h : L.Runs s w) :
    Coord.CoAt L.g (L.E s w) (L.vel (L.state s w)) (fun r => L.N r w) 0 univ s := by
  rw [h.deriv_E.unique (hasDerivWithinAt_univ.mp h.nullAt_g.deriv)]
  exact h.nullAt_g.momentum

-- end internal

lemma B_N (h : L.Runs s w) (hm : L.Runs L.mid w) (v : X 4) :
    L.N s w ⬝ᵥ L.B s w v = L.N L.mid w ⬝ᵥ v := /-impl-/ by
  have hc := constant (r := L.mid) (s := s) (fun r => L.N r w ⬝ᵥ L.B r w v)
    fun r hr => by
      have ht := hm.between h hr
      have hd := ht.N_parallel.dot (ht.B_parallel hm v)
      rwa [zero_dotProduct, dotProduct_zero, add_zero, hasDerivWithinAt_univ] at hd
  rwa [hm.B_init] at hc

lemma B_bil (h : L.Runs s w) (hm : L.Runs L.mid w) (u v : X 4) :
    (L.g (L.E s w)).bil (L.B s w u) (L.B s w v) =
    (L.g (L.E L.mid w)).bil u v := /-impl-/ by
  have hc := constant (r := L.mid) (s := s)
    (fun r => (L.g (L.E r w)).bil (L.B r w u) (L.B r w v)) fun r hr => by
      have ht := hm.between h hr
      have hd := Coord.CovAt.bil (q := fun t => L.E t w)
        (ht.B_parallel hm u) (ht.B_parallel hm v)
        ht.g_metric ht.deriv_E.hasDerivWithinAt
      rwa [Mat.bil_zero_left, Mat.bil_zero_right, add_zero, hasDerivWithinAt_univ] at hd
  rwa [hm.B_init] at hc

end Runs

/-! ## Prefix agreement -/

/-- Running, plus fields of another launch identical as germs through
the relevant region. Gives identical states and, assuming also such
agreement through `mid`, identical transport. For the comoving phases
we will also assume chart agreement throughout. -/
structure Same (L M : Launch) (s : ℝ) (w : Phase 3) : Prop extends L.Runs s w where
  lo : M.lo = L.lo
  C : M.C =ᶠ[𝓝 (Ray.event L.lo w)] L.C
  G (r : ℝ) (hr : r ∈ uIcc L.lo s) : M.G =ᶠ[𝓝 (L.E r w)] L.G
  T (r : ℝ) (hr : r ∈ uIcc L.lo s) : M.T =ᶠ[𝓝 (L.E r w)] L.T

namespace Same
variable {M : Launch}

lemma eventually (h : L.Same M s w) : ∀ᶠ p in 𝓝 (s, w), L.Same M p.1 p.2 := /-impl-/ by
  have hm : Tendsto (fun q => Ray.event L.lo q.2) (𝓝 (s, w)) (𝓝 (Ray.event L.lo w)) :=
    Ray.tendsto_event tendsto_const_nhds continuousAt_snd
  have hg := h.toRuns.along (P := fun y => M.G =ᶠ[𝓝 y] L.G)
    (fun t ht => eventually_eventually_nhds.mpr (h.G t ht))
  have ht := h.toRuns.along (P := fun y => M.T =ᶠ[𝓝 y] L.T)
    (fun t ht => eventually_eventually_nhds.mpr (h.T t ht))
  filter_upwards [h.toRuns.eventually, hm.eventually (eventually_eventually_nhds.mpr h.C),
    hg, ht] with q hq hc hg' ht'
  exact ⟨hq, h.lo, hc, hg', ht'⟩

-- begin internal

private lemma chart_congr (h : L.Chart x) (hc : M.C =ᶠ[𝓝 x] L.C)
    (hg : M.G =ᶠ[𝓝 (L.C x)] L.G) (ht : M.T =ᶠ[𝓝 (L.C x)] L.T) :
    M.Chart x ∧ M.moving =ᶠ[𝓝 x] L.moving := by
  constructor
  · refine ⟨h.smooth.congr hc, ?_, ?_, ?_, ?_⟩
    · rw [jac_congr hc]
      exact h.det
    · filter_upwards [hc, h.time] with y hy hy'
      rwa [hy]
    · rw [hc.self_of_nhds]
      exact h.metric.congr hg
    · rw [hc.self_of_nhds]
      exact ht.trans h.clock
  filter_upwards [eventually_eventually_nhds.mpr hc.symm,
    h.smooth.continuousAt.eventually hg.symm] with y hc' hg'
  exact (pullMetric_congr hc' hg').symm

private lemma master_congr (h : L.Same M s w) (hr : r ∈ uIcc L.lo s) :
    M.Ready (L.state r w) ∧ M.vf (L.state r w) = L.vf (L.state r w) ∧
    M.A (L.state r w) = L.A (L.state r w) := by
  let z := L.state r w
  have hg : M.G =ᶠ[𝓝 z.1] L.G := h.G r hr
  have ht : M.T =ᶠ[𝓝 z.1] L.T := h.T r hr
  have he : Fiber.data M z = Fiber.data L z := by
    unfold Fiber.data pd
    rw [hg.self_of_nhds, ht.self_of_nhds, hg.fderiv_eq]
  have hl : L.Ready z := h.ready r hr
  have hm := hl.metric.congr hg
  change M.Ready z ∧ M.vf z = L.vf z ∧ M.A z = L.A z
  refine ⟨⟨hm, ?_, hl.clock.congr ht, ?_⟩, ?_, ?_⟩
  · rw [hg.self_of_nhds, ht.self_of_nhds]
    exact hl.oriented
  · rw [← Fiber.speed_data, he]
    exact hl.rate
  · rw [← Fiber.field_data, he, Fiber.field_data]
  · rw [← Fiber.coeff_data (hm.reg.lower (by decide)),
      ← Fiber.coeff_data (hl.metric.reg.lower (by decide)), he]

private lemma realized (h : L.Same M s w) : M.Runs s w ∧ M.state s w = L.state s w := by
  have hg := h.G L.lo left_mem_uIcc
  have ht := h.T L.lo left_mem_uIcc
  rw [E, h.toRuns.start] at hg ht
  obtain ⟨hc, he⟩ := chart_congr h.chart h.C hg ht
  apply realize (y := fun t => L.state t w) (by rwa [h.lo]) h.nz
  · rw [h.lo, h.toRuns.start]
    simp only [push, Ray.momentum, h.C.self_of_nhds, jac_congr h.C, he.self_of_nhds]
  rw [h.lo]
  intro t ht
  obtain ⟨hr, hv, _⟩ := h.master_congr ht
  rw [hv]
  exact ⟨hr, (h.toRuns.mono ht).deriv⟩

private lemma restrict (h : L.Same M s w) (hr : r ∈ uIcc L.lo s) : L.Same M r w :=
  ⟨h.toRuns.mono hr, h.lo, h.C, fun _ ht => h.G _ (uIcc_subset_uIcc_left hr ht),
    fun _ ht => h.T _ (uIcc_subset_uIcc_left hr ht)⟩

-- end internal

lemma state (h : L.Same M s w) : M.state s w = L.state s w := /-impl-/
  h.realized.2

lemma runs (h : L.Same M s w) : M.Runs s w := /-impl-/
  h.realized.1

lemma B (h : L.Same M s w) (hm : L.Same M L.mid w) (e : M.mid = L.mid) :
    M.B s w = L.B s w := /-impl-/ by
  apply ContinuousLinearMap.ext
  intro v
  have hm' := hm.runs
  rw [← e] at hm'
  have he := (h.toRuns.coeff hm.toRuns).eq_prop_apply
    (f := fun t => M.B t w v) fun t ht => by
      have hq : L.Same M t w := by
        rcases uIcc_subset_uIcc_union_uIcc (b := L.lo) ht with ht' | ht'
        · exact hm.restrict (by rwa [uIcc_comm])
        · exact h.restrict ht'
      rw [← (hq.master_congr right_mem_uIcc).2.2, ← hq.state]
      exact ((hq.runs.coeff hm').hasDerivAt_apply v).hasDerivWithinAt
  have hi : M.B L.mid w = 1 := by rw [← e, hm'.B_init]
  rw [hi] at he
  exact he

lemma Z (h : L.Same M s w) (hd : L.Deep s w)
    (hc : ∀ r ∈ uIcc L.lo s, M.C =ᶠ[𝓝 (Ray.event r (L.Z r w))] L.C) :
    M.Deep s w ∧ M.Z s w = L.Z s w := /-impl-/ by
  have hp (r) (hr : r ∈ uIcc L.lo s) :
      M.Chart (Ray.event r (L.Z r w)) ∧
      M.moving =ᶠ[𝓝 (Ray.event r (L.Z r w))] L.moving := by
    have hg := h.G r hr
    have ht := h.T r hr
    rw [E, (hd.mono hr).push] at hg ht
    exact chart_congr (hd.chart r hr) (hc r hr) hg ht
  have matchFlow (r) (hr : r ∈ uIcc L.lo s) :
      Ray.Flows M.moving 0 M.lo r w ∧ M.Z r w = L.Z r w := by
    obtain ⟨hf, he, _⟩ := ((hd.mono hr).flows.eventually_congr (μ' := 0)
      (fun u hu => ⟨(hp u (uIcc_subset_uIcc_left hr hu)).2.symm, EventuallyEq.rfl⟩)).self_of_nhds
    rw [Launch.Z, Launch.Z, h.lo]
    exact ⟨hf, he.symm⟩
  obtain ⟨hf, he⟩ := matchFlow s right_mem_uIcc
  refine ⟨⟨hf, ?_⟩, he⟩
  rw [h.lo]
  intro t ht
  rw [(matchFlow t ht).2]
  exact (hp t ht).1

end Same

/-! ## Sweeping out a leg -/

namespace Sweep
variable (S : Sweep) (L : Launch)

/-- The master timestamp: integrate `speed` along the trajectory in
sweep coordinates. -/
@[expose] def stamp (s a t : ℝ) (z : Phase 3) : ℝ :=
  s + ∫ v in a..t, S.speed L v (Ray.flow S.H 0 a v z)

/-- From master time `s`, run the matched trajectory for a while in
sweep coordinates. No further master realization assumed. -/
structure Leg (s : ℝ) (w : Phase 3) (a t : ℝ) (z : Phase 3) : Prop where
  runs : L.Runs s w
  flows : Ray.Flows S.H 0 a t z
  start : S.push a z = L.state s w
  reg : ∀ v ∈ uIcc a t, S.Reg L (Ray.event v (Ray.flow S.H 0 a v z))

variable {S L} {a t : ℝ} {z : Phase 3}

lemma Leg.mono (h : S.Leg L s w a t z) {v : ℝ} (hv : v ∈ uIcc a t) :
    S.Leg L s w a v z := /-impl-/
  ⟨h.runs, h.flows.mono hv, h.start, fun r hr => h.reg r (uIcc_subset_uIcc_left hv hr)⟩

-- begin internal

private lemma Reg.eventually (h : S.Reg L x) : ∀ᶠ y in 𝓝 x, S.Reg L y := by
  have ht := h.smooth.continuousAt
  have ho := (h.metric.reg.continuousAt.prodMk h.clock.continuousAt).eventually
    h.oriented.eventually
  filter_upwards [h.smooth.ev (by decide), ev_jac_det (h.smooth.lower (by decide)) h.det,
    h.temporal.eventually (by decide), h.scale.ev (by decide), eventually_eventually_nhds.mpr h.pull,
    ht.eventually (h.metric.ev (by decide)), ht.eventually (h.clock.ev (by decide)), ht.eventually ho]
    with y hf hd hg hb hp hm hc ho'
  exact ⟨hf, hd, hg, hb, hp, hm, hc, ho' hm.isMetric.symm⟩

-- end internal

lemma Leg.eventually (h : S.Leg L s w a t z) :
    ∀ᶠ q : (ℝ × Phase 3) × (ℝ × ℝ × Phase 3) in 𝓝 ((s, w), a, t, z),
      S.push q.2.1 q.2.2.2 = L.state q.1.1 q.1.2 →
      S.Leg L q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := /-impl-/ by
  have hu : ∀ᶠ q in 𝓝 (a, t, z), ∀ r ∈ uIcc q.1 q.2.1,
      S.Reg L (Ray.event r (Ray.flow S.H 0 q.1 r q.2.2)) := by
    apply Ray.eventually_uIcc continuousAt_fst continuousAt_snd.fst
    intro r hr
    have ht : Tendsto (fun p => (p.1.1, p.2, p.1.2.2)) (𝓝 ((a, t, z), r)) (𝓝 (a, r, z)) :=
      continuousAt_fst.fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_fst.snd.snd)
    exact ((Ray.tendsto_event continuousAt_snd
      ((h.flows.mono hr).reg.continuousAt.tendsto.comp ht)).eventually (h.reg r hr).eventually :)
  filter_upwards [continuousAt_fst.eventually h.runs.eventually,
    continuousAt_snd.eventually h.flows.eventually,
    continuousAt_snd.eventually hu] with q hr hf hu'
  exact fun he => ⟨hr, hf, he, hu'⟩

-- begin internal

private def corridor (S : Sweep) (L : Launch) (s : ℝ) (w : Phase 3) (a : ℝ) (z : Phase 3) :=
  {t | S.Leg L s w a t z}

private lemma open_corridor : IsOpen (S.corridor L s w a z) := by
  refine isOpen_iff_mem_nhds.mpr fun t (h : S.Leg L s w a t z) => ?_
  have hm : Tendsto (fun v => ((s, w), a, v, z)) (𝓝 t) (𝓝 ((s, w), a, t, z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.prodMk_nhds tendsto_const_nhds))
  filter_upwards [hm.eventually h.eventually] with v hv
  exact hv h.start

private def integrand (S : Sweep) (L : Launch) (a : ℝ) (z : Phase 3) (t : ℝ) :=
  S.speed L t (Ray.flow S.H 0 a t z)

private lemma Reg.speed (h : S.Reg L (Ray.event t z)) (hg : Ray.Good S.H 0 t z) :
    CAt 1 (uncurry (S.speed L)) (t, z) := by
  have he := (Ray.event_reg t z).lower (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hc := (h.clock.lower (by decide)).comp (t, z)
    ((h.smooth.lower (by decide)).comp (t, z) he)
  have hd := (h.smooth.fderiv_right (by norm_num)).comp (t, z) he
  have hv := ((Ray.event_reg 1 (Ray.rhs S.H 0 t z)).lower le_top).comp (t, z)
    ((contDiffAt_const (c := 1)).prodMk hg.reg_rhs)
  exact (CAt.Rules.dot hc (hd.clm_apply hv) :)

private lemma Leg.speed (h : S.Leg L s w a t z) :
    CAt 1 (fun q => S.integrand L q.1 q.2.2 q.2.1) (a, t, z) :=
  (((h.reg t right_mem_uIcc).speed h.flows.good).comp (a, t, z)
    (contDiffAt_snd.fst.prodMk h.flows.reg) :)

private lemma Leg.cont (h : S.Leg L s w a t z) : ContinuousAt (S.integrand L a z) t :=
  (h.speed.right.left.continuousAt :)

private lemma Leg.continuousOn (h : S.Leg L s w a t z) :
    ContinuousOn (S.integrand L a z) (uIcc a t) :=
  fun _ hr => (h.mono hr).cont.continuousWithinAt

private lemma Leg.strict (h : S.Leg L s w a t z) :
    HasStrictDerivAt (fun v => S.stamp L s a v z) (S.integrand L a z t) t := by
  have hd := intervalIntegral.integral_hasStrictDerivAt_right h.continuousOn.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter open_corridor
      (fun _ (h : S.Leg L s w a _ z) => h.cont) t h) h.cont
  exact hd.const_add s

-- end internal

lemma Leg.reg_stamp (h : S.Leg L s w a t z) :
    CAt 1 (fun q => S.stamp L q.1 q.2.1 q.2.2.1 q.2.2.2) (s, a, t, z) := /-impl-/ by
  have hint := contDiffAt_intervalIntegral' (k := 1) (x := (s, a, t, z))
    (c := fun q => S.integrand L q.1.2.1 q.1.2.2.2 q.2)
    contDiffAt_snd.fst contDiffAt_snd.snd.fst fun r hr =>
      ((h.mono hr).speed.comp ((s, a, t, z), r) (contDiffAt_fst.snd.fst.prodMk
        (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd.snd)) :)
  exact contDiffAt_fst.add hint

lemma Leg.deriv (h : S.Leg L s w a t z) :
    HasDerivAt (fun v => S.stamp L s a v z)
      (S.speed L t (Ray.flow S.H 0 a t z)) t := /-impl-/
  h.strict.hasDerivAt

-- begin internal

private lemma Leg.path_start (h : S.Leg L s w a t z) : S.path a z a = L.state s w := by
  rw [path, Ray.flow_self, h.start]

private lemma Leg.ticks (h : S.Leg L s w a t z) :
    Ticks L (S.path a z) t (S.integrand L a z t) :=
  path_ticks h.flows (h.reg t right_mem_uIcc)

-- end internal

/-- Positive clock speed throughout: positive at start, continuous,
and can't vanish since the master clock covector is timelike. -/
lemma Leg.pos (h : S.Leg L s w a t z) : 0 < S.speed L t (Ray.flow S.H 0 a t z) := /-impl-/ by
  change 0 < S.integrand L a z t
  have hp : 0 < S.integrand L a z a := by
    rw [(h.mono left_mem_uIcc).ticks.pos, h.path_start]
    exact h.runs.endReady
  by_contra! hn
  obtain ⟨r, hr, hz⟩ := intermediate_value_uIcc h.continuousOn (mem_uIcc_of_ge hn hp.le)
  exact (h.mono hr).ticks.nz hz

-- begin internal

private lemma stamp_mono :
    StrictMonoOn (fun v => S.stamp L s a v z) (S.corridor L s w a z) := by
  have hc : OrdConnected (S.corridor L s w a z) := by
    refine ⟨fun u hu v hv r hr => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := a) (Icc_subset_uIcc hr) with hr' | hr'
    · exact Leg.mono hu (by rwa [uIcc_comm])
    · exact Leg.mono hv hr'
  exact strictMonoOn_of_hasDerivWithinAt_pos (f' := S.integrand L a z) hc.convex
    (fun v hv => (Leg.deriv hv).continuousAt.continuousWithinAt)
    (fun v hv => (Leg.deriv (show v ∈ _ from interior_subset hv)).hasDerivWithinAt)
    (fun v hv => Leg.pos (show v ∈ _ from interior_subset hv))

private lemma stamp_start : S.stamp L s a a z = s := by simp [stamp]

-- end internal

lemma Leg.area (h : S.Leg L s w a t z) :
    StrictMonoOn (fun v => S.stamp L s a v z) (uIcc a t) ∧
    (fun v => S.stamp L s a v z) '' uIcc a t = uIcc s (S.stamp L s a t z) := /-impl-/ by
  let f (v) := S.stamp L s a v z
  have hm : StrictMonoOn f (uIcc a t) := stamp_mono.mono (fun _ hv => h.mono hv)
  have hc : ContinuousOn f (uIcc a t) :=
    fun _ hv => (h.mono hv).deriv.continuousAt.continuousWithinAt
  have he : f '' uIcc a t = uIcc (f a) (f t) :=
    Subset.antisymm hm.monotoneOn.mapsTo_uIcc.image_subset (intermediate_value_uIcc hc)
  rw [show f a = s from stamp_start] at he
  exact ⟨hm, he⟩

-- begin internal

private lemma Leg.reparam (h : S.Leg L s w a t z) {g : ℝ → ℝ}
    (hg : LeftInvOn g (fun v => S.stamp L s a v z) (S.corridor L s w a z)) :
    let p := S.path a z
    let τ := S.stamp L s a t z
    L.Ready (p (g τ)) ∧ HasDerivAt (p ∘ g) (L.vf (p (g τ))) τ := by
  intro p τ
  have hp : 0 < S.integrand L a z t := h.pos
  have ht : g τ = t := hg h
  have hd : HasDerivAt g (S.integrand L a z t)⁻¹ τ :=
    (h.strict.to_local_left_inverse hp.ne'
      (mem_of_superset (open_corridor.mem_nhds (show t ∈ S.corridor L s w a z from h))
        (fun _ hv => hg hv))).hasDerivAt
  rw [ht]
  refine ⟨h.ticks.pos.mp hp, ?_⟩
  have hv : HasDerivAt p (S.integrand L a z t • L.vf (p t)) (g τ) := by
    rw [ht]
    exact h.ticks.deriv
  have hc := hv.scomp τ hd
  rwa [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at hc

-- end internal

/-- By reparametrizing through `stamp`, realize the leg in master. -/
lemma Leg.follow (h : S.Leg L s w a t z) :
    L.Runs (S.stamp L s a t z) w ∧
    L.state (S.stamp L s a t z) w = S.push t (Ray.flow S.H 0 a t z) := /-impl-/ by
  let f (v) := S.stamp L s a v z
  let g := invFunOn f (S.corridor L s w a z)
  have hg : LeftInvOn g f (S.corridor L s w a z) :=
    stamp_mono.injOn.leftInvOn_invFunOn
  let y := S.path a z ∘ g
  have hpt (r) (hr : r ∈ uIcc s (f t)) :
      L.Ready (y r) ∧ HasDerivAt y (L.vf (y r)) r := by
    rw [show uIcc s (f t) = f '' uIcc a t from h.area.2.symm] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact (h.mono hv).reparam hg
  have sol : Ode.Sol (fun _ => L.vf) y (uIcc s (f t)) :=
    fun r hr => ⟨(hpt r hr).1.regular r, (hpt r hr).2.hasDerivWithinAt⟩
  have ha : g s = a := by
    rw [← show f a = s from stamp_start]
    exact hg (h.mono left_mem_uIcc)
  have hi : y s = L.state s w := by unfold y; rw [Function.comp_apply, ha, h.path_start]
  have he (r) (hr : r ∈ uIcc s (f t)) : Ode.flow (fun _ => L.vf) s r (L.state s w) = y r :=
    hi ▸ (sol.mono (uIcc_subset_uIcc_left hr)).flow_eq
  have hv := h.runs.extend ⟨y, sol, hi⟩ fun r hr => by rw [he r hr]; exact (hpt r hr).1
  refine ⟨hv, ?_⟩
  change L.state (f t) w = S.path a z t
  rw [← h.runs.from_eq hv, he _ right_mem_uIcc]
  exact congrArg (S.path a z) (hg h)

end Sweep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
