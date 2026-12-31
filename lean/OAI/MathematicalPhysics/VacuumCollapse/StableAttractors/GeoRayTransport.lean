module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear

-- internal

/-!
# Ray transport

`transport` is already defined globally, as the second component of an ODE flow
coupling ray to parallel transport. Here we commit to trajectories satisfying `Flows`.
Solve using the linear propagation on matrices (`Flows.transport_prop`); identify
the coupled flow, then derive regularity and geometric properties and symmetries.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-- Matrix multiplication in `Mat` form. -/
def Mat.mmCLM {d e r : ℕ} : Mat d e →L[ℝ] Mat e r →L[ℝ] Mat d r :=
  LinearMap.toContinuousBilinearMap (mulLinearMap ℝ)

namespace Ray
open scoped Est

open Function Set Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

/-- Generator of parallel transport in slice time, acting on matrices. -/
def transportOp (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) (q : ℝ × Phase n) :
    Mat (n+1) →L[ℝ] Mat (n+1) :=
  -Mat.mmCLM (conn G (event q.1 q.2) (event 1 (rhs G μ q.1 q.2)))

/-- Generator sampled along a run. -/
def transportSys (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (p : ℝ × Phase n) (u : ℝ) :=
  transportOp G μ (u, flow G μ p.1 u p.2)

-- begin internal

open Mat Coord
open scoped PathEst

-- Definitional: system defining `transport` (the `mmCLM` application is `mm`).

private def coupled (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (u : ℝ) (y : Phase n × Mat (n+1)) :=
  (rhs G μ u y.1, transportOp G μ (u, y.1) y.2)

private lemma regs {k : ℕ∞} (h : Good G μ t z)
    (hG : CAt (k+1) G (event t z)) (hm : CAt (k+1) μ (event t z)) :
    CAt k (uncurry (rhs G μ)) (t, z) ∧ CAt k (transportOp G μ) (t, z) := by
  have m : MetricAt (k+1) G (event t z) := { h.metric.metricAt with reg := hG }
  have r : CAt k (fun q => rhs G μ q.1 q.2) (t, z) :=
    rhs_reg h.metric.temporal h.rad hG hm
  have e : CAt k (fun q => (event q.1 q.2, event 1 (rhs G μ q.1 q.2))) (t, z) := by
    unfold event; est
  let L : Mat (n+1) →L[ℝ] Mat (n+1) →L[ℝ] Mat (n+1) := mmCLM
  exact ⟨r, ((e.thenPost (conn_reg m _)).thenPost L.contDiff.contDiffAt).neg⟩

private lemma coupled_reg {k : ℕ∞} (h : Good G μ t z)
    (hG : CAt (k+1) G (event t z)) (hm : CAt (k+1) μ (event t z)) (A : Mat (n+1)) :
    CAt k (uncurry (coupled G μ)) (t, z, A) := by
  obtain ⟨r, c⟩ := regs h hG hm
  have p : CAt k (fun q => (q.1, q.2.1)) (t, z, A) := by est
  have a : CAt k (fun q => q.2.2) (t, z, A) := by est
  exact (p.thenPost r).prodMk ((p.thenPost c).clm_apply a)

-- end internal

@[simp] lemma transport_self : transport G μ s s z = Mat.one _ := /-impl-/ by
  simp [transport]

namespace Flows

variable (h : Flows G μ s t z)
include h

lemma event_deriv :
    HasDerivAt (fun r => event r (flow G μ s r z)) (event 1 (rhs G μ t (flow G μ s t z))) t := /-impl-/ by
  unfold event
  exact ((Moves.id t 1).cons (Moves.of_deriv h.hasDerivAt).fst).to_deriv

lemma event_cont : ContinuousOn (fun u => event 1 (rhs G μ u (flow G μ s u z))) (uIcc s t) := /-impl-/ by
  intro u hu
  have k := (h.mono hu).good.reg_rhs.continuousAt.tendsto.comp
    (continuousAt_id.prodMk (h.mono hu).hasDerivAt.continuousAt)
  have d := tendsto_event (t := 1) tendsto_const_nhds k
  exact d.mono_left nhdsWithin_le_nhds

/-- In other words, `transportSys` is an `Ode.Coeff` on this interval. -/
lemma transportSys_reg :
    ∀ r ∈ uIcc s t, CAt 0 (transportSys G μ (s, z)) r := /-impl-/ by
  intro r hr
  have a := h.mono hr
  have g := a.good
  have c := (regs (k := 1) g g.metric.smooth g.mass).2
  have p : CAt 1 (fun u => (s, u, z)) r := by est
  have q : CAt 1 (fun u => (u, flow G μ s u z)) r :=
    contDiffAt_id.prodMk (p.thenPost a.reg)
  exact (q.thenPost c).lower (by simp)

-- begin internal

private lemma coupled_flow :
    Ode.Flows (coupled G μ) s t (z, one _) ∧
    Ode.flow (coupled G μ) s t (z, one _) =
      (flow G μ s t z, Ode.prop (transportSys G μ (s, z)) s t (one _)) := by
  let w u := flow G μ s u z
  let A u := Ode.prop (transportSys G μ (s, z)) s u (one _)
  have c : Ode.Coeff (transportSys G μ (s, z)) s t := h.transportSys_reg
  have d : Ode.Sol (coupled G μ) (fun r => (w r, A r)) (uIcc s t) := by
    intro u hu
    have g := (h.mono hu).good
    refine ⟨Ode.regular_of_contDiffAt (coupled_reg (k := 1) g g.metric.smooth g.mass (A u))
      (by simp), (h.sol.deriv u hu).prodMk ?_⟩
    exact ((c.mono left_mem_uIcc hu).hasDerivAt_apply _).hasDerivWithinAt
  have e : (w s, A s) = (z, one _) := by simp [w, A]
  exact ⟨(by simpa only [e] using d.flows), (by simpa only [e] using d.flow_eq)⟩

-- end internal

lemma transport_prop :
    transport G μ s t z = Ode.prop (transportSys G μ (s, z)) s t (Mat.one _) := /-impl-/
  congrArg Prod.snd h.coupled_flow.2

lemma transport_deriv :
    let y := flow G μ s t z
    HasDerivAt (fun u => transport G μ s u z)
      (- (conn G (event t y) (event 1 (rhs G μ t y))).mm (transport G μ s t z)) t := /-impl-/ by
  have d := h.coupled_flow.1.hasDerivAt
  rw [h.coupled_flow.2, ← h.transport_prop] at d
  exact (Moves.of_deriv d).snd.to_deriv

lemma transport_cov (v : X (n+1)) (I : Set ℝ) :
    Coord.CovAt G (event t (flow G μ s t z)) (event 1 (rhs G μ t (flow G μ s t z)))
      (fun u => (transport G μ s u z).mv v) 0 I t := /-impl-/ by
  unfold Coord.CovAt
  est [h.transport_deriv.hasDerivWithinAt (s := I)]
  simp [mm_mv]

lemma parallel (v : X (n+1)) :
    Coord.Parallel G (fun u => event u (flow G μ s u z))
      (fun u => event 1 (rhs G μ u (flow G μ s u z)))
      (fun u => (transport G μ s u z).mv v) (uIcc s t) := /-impl-/
  fun _ hu => (h.mono hu).transport_cov v _

lemma transport_mv {V : ℝ → X (n+1)}
    (hv : Coord.Parallel G (fun u => event u (flow G μ s u z))
      (fun u => event 1 (rhs G μ u (flow G μ s u z))) V (uIcc s t)) :
    (transport G μ s t z).mv (V s) = V t := /-impl-/
  (h.parallel (V s)).unique hv (fun _ hu => (h.mono hu).good.metricAt_one)
    (fun _ hu => (h.mono hu).event_deriv.continuousAt.continuousWithinAt) h.event_cont
    ordConnected_uIcc left_mem_uIcc (by simp) right_mem_uIcc

lemma transport_iso :
    (G (event t (flow G μ s t z))).pull (transport G μ s t z) = G (event s z) := /-impl-/ by
  apply ext_bil
  intro v w
  rw [pull_bil]
  simpa using (h.parallel v).bil (h.parallel w) (fun _ hu => (h.mono hu).good.metricAt_one)
    (fun _ hu => (h.mono hu).event_deriv.hasDerivWithinAt)
    ordConnected_uIcc left_mem_uIcc right_mem_uIcc

lemma transport_future (v : X (n+1)) :
    Future (G (event t (flow G μ s t z))) dtCov ((transport G μ s t z).mv v) ↔
    Future (G (event s z)) dtCov v := /-impl-/ by
  let P u := Future (G (event u (flow G μ s u z))) dtCov ((transport G μ s u z).mv v)
  have e {a b} (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) : P a → P b :=
    (h.parallel v).future (fun _ hu => (h.mono hu).good.metricAt_one)
      (fun _ hu => (h.mono hu).event_deriv.hasDerivWithinAt)
      h.event_cont continuousOn_const
      (fun _ hu => (h.mono hu).good.metric.temporal) ordConnected_uIcc ha hb
  simpa [P] using Iff.intro (e right_mem_uIcc left_mem_uIcc) (e left_mem_uIcc right_mem_uIcc)

lemma transport_det_pos : 0 < (transport G μ s t z).det := /-impl-/ by
  by_contra! hn
  have c : ContinuousOn (fun u => (transport G μ s u z).det) (uIcc s t) :=
    continuous_det.comp_continuousOn fun _ hu =>
      (h.mono hu).transport_deriv.continuousAt.continuousWithinAt
  obtain ⟨u, hu, e⟩ := intermediate_value_uIcc c (show 0 ∈ _ by
    rw [uIcc_comm]
    exact Icc_subset_uIcc ⟨hn, by simp⟩)
  apply h.start.metricAt_one.det
  dsimp only at e
  rw [← (h.mono hu).transport_iso, det_pull, e]
  simp

lemma transport_trans (g : Flows G μ t u (flow G μ s t z)) :
    (transport G μ t u (flow G μ s t z)).mm (transport G μ s t z) =
      transport G μ s u z := /-impl-/ by
  apply ext_mv
  intro v
  rw [mm_mv]
  apply g.transport_mv (V := fun u => (transport G μ s u z).mv v)
  intro r hr
  dsimp only
  rw [h.flow_trans (g.mono hr)]
  exact (h.trans (g.mono hr)).transport_cov v _

lemma transport_symm :
    transport G μ t s (flow G μ s t z) = (transport G μ s t z).inv := /-impl-/ by
  have e := congrArg (fun A => A.mm (transport G μ s t z).inv) (h.transport_trans h.symm)
  simpa [mm_assoc, mm_inv h.transport_det_pos.ne'] using e

lemma transport_change (g : Flows G μ s u z) :
    (transport G μ t u (flow G μ s t z)).mm (transport G μ s t z) =
      transport G μ s u z := /-impl-/
  h.transport_trans (h.change g)

lemma transport_reg_of {k : ℕ∞}
    (hG : ∀ u ∈ uIcc s t, CAt (k+1) G (event u (flow G μ s u z)))
    (hm : ∀ u ∈ uIcc s t, CAt (k+1) μ (event u (flow G μ s u z))) :
    CAt k (fun q => transport G μ q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/ by
  have r := h.coupled_flow.1.contDiffAt (k := k) (fun u hu => by
    rw [(h.mono hu).coupled_flow.2]
    exact coupled_reg (h.mono hu).good (hG _ hu) (hm _ hu) _)
  have d := CAt.chain (x := (s, t, z)) (f := fun q => (q.1, q.2.1, q.2.2, one _)) r (by est)
  exact d.snd

lemma transport_reg : CAt 1 (fun q => transport G μ q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.transport_reg_of (fun _ hu => (h.mono hu).good.metric.smooth)
    (fun _ hu => (h.mono hu).good.mass)

lemma transport_dil_mass {a : ℝ} (ha : 0 < a) :
    transport G (a^2 • μ) s t (dil a z) = transport G μ s t z := /-impl-/ by
  apply ext_mv
  intro v
  have e := (h.dil_mass ha).transport_mv (V := fun u => (transport G μ s u z).mv v) (by
    intro u hu
    dsimp only
    rw [(h.mono hu).flow_dil_mass ha, rhs_dil_mass G μ ha]
    exact (h.parallel v u hu))
  simpa using e

end Flows

lemma Flows.transport_dil (h : Flows G 0 s t z) {a : ℝ} (ha : 0 < a) :
    transport G 0 s t (dil a z) = transport G 0 s t z := /-impl-/ by
  simpa using h.transport_dil_mass ha

lemma Flows.transport_dir (h : Flows G 0 s t z) :
    transport G 0 s t (dir z) = transport G 0 s t z := /-impl-/
  h.transport_dil (inv_pos.mpr h.freq_start)

lemma Flows.transport_velocity {m : ℝ} (h : Flows G (fun _ => m) s t z) :
    let μ := fun _ : X (n+1) => m
    (transport G μ s t z).mv (velocity G μ s z) = velocity G μ t (flow G μ s t z) := /-impl-/ by
  intro μ
  have e := h.transport_mv (V := fun u => velocity G μ u (flow G μ s u z)) (by
    intro u hu
    dsimp only
    rw [(h.mono hu).good.base]
    have b := (h.sol.along hu).parallel
    dsimp only at b
    rw [one_mul] at b
    exact b)
  rw [flow_self] at e
  exact e

lemma Flows.transport_velocity_null (h : Flows G 0 s t z) :
    (transport G 0 s t z).mv (velocity G 0 s z) = velocity G 0 t (flow G 0 s t z) := /-impl-/
  Flows.transport_velocity (m := 0) h

end Ray

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
