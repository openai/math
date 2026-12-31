module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Front
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.FrontAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Short fronts and the limit

Convergence of front propagation; uniform non-caustic estimate
at the nominal station by compactness and periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Filter Topology

section
namespace Transmit.MetricCv
open Tune Ray

variable {g : ℋ (X 4 → Mat 4)} {s t : ℋ ℝ} {z : ℋ (Phase 3)}
  {g₀ : X 4 → Mat 4} {s₀ t₀ : ℝ} {z₀ : Phase 3}

private theorem eventCv (hs : Cv s s₀) (hz : Cv z z₀) : Cv (event s z) (event s₀ z₀) :=
  Cv.post (hs.prodMk_nhds (hz.post continuousAt_fst)) X.continuous_cons.continuousAt

variable (gcv : MetricCv g g₀) (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
include gcv hs hz hn

private theorem cov : Cv (pCov g s z) (pCov g₀ s₀ z₀) := by
  obtain ⟨_, reg⟩ := gcv.limit
  have m := (reg (event s₀ z₀)).1.eventually_temporal.self_of_nhds
  exact Cv.post ((gcv.cv (eventCv hs hz)).val.prodMk_nhds
    (cv_const.prodMk_nhds (hz.post continuousAt_snd)))
    (cov_reg m ((radicand_zero_pos m).mpr hn)).continuousAt

omit gcv hs hz hn in
private theorem coord {E : Type} [TopologicalSpace E] {n : ℕ} {a : ℋ (Fin n → E)} {b : Fin n → E}
    (h : Cv a b) (i : Fin n) : Cv (a i) (b i) :=
  h.post (continuous_apply i).continuousAt

theorem seed : Cv (frontSeed g s z) (frontSeed g₀ s₀ z₀) := by
  obtain ⟨_, reg⟩ := gcv.limit
  have m := (reg (event s₀ z₀)).1.eventually_temporal.self_of_nhds
  have jet := gcv.cv (eventCv hs hz)
  have inv := jet.val.post (Mat.continuousAt_inv m.lorentz.det)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  unfold frontSeed
  apply tendsto_finsetSum
  intro k _
  apply (coord (gcv.cov hs hz hn) k).mul
  unfold christ
  apply tendsto_finsetSum
  intro l _
  let e := fun a b c => coord (coord (jet.cv [a] (by simp)) b) c
  exact ((coord (coord inv k) l).mul (((e _ _ _).add (e _ _ _)).sub (e _ _ _))).div_const _

include ht

private theorem shot : FlowCv 1 g 0 s t z g₀ 0 s₀ t₀ z₀ := by
  obtain ⟨_, reg⟩ := gcv.limit
  refine flowCv_near (reg.flows _ _ hn) hs ht hz (fun _ _ => Eventually.of_forall fun b x h => ?_)
  exact ⟨gcv.regular.mono fun ⟨_, r⟩ => ⟨(r _).1, .const _⟩,
    (gcv.cv h).lower (by decide), CvJet.const cv_const⟩

theorem front :
    Cv (frontD g s z t (frontSeed g s z))
      (frontD g₀ s₀ z₀ t₀ (frontSeed g₀ s₀ z₀)) := by
  have jet := (gcv.shot hs ht hz hn).flow
  have slice : CvJet 1 (flow g 0 s t) z (flow g₀ 0 s₀ t₀) z₀ :=
    jet.comp (f := fun w => (s, t, w)) (f₀ := fun w => (s₀, t₀, w))
      ((CvJet.const hs).prodMk ((CvJet.const ht).prodMk (.id hz)))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have c : Continuous (fun B : Mat 3 => B.tp j) :=
    continuous_pi fun k => (continuous_apply j).comp (continuous_apply k)
  have app := (slice.fderiv_cv le_rfl).clm_apply
    ((cv_const (a := (Pi.single j 1 : X 3))).prodMk_nhds ((gcv.seed hs hz hn).post c.continuousAt))
  exact coord (app.post continuousAt_fst) i

end Transmit.MetricCv
end

section
namespace Tune
open Ray

variable {g : X 4 → Mat 4} {d : ℝ} (hg : Function.Periodic g (X.cons d 0))
  (s : ℝ) (z : Phase 3) (t : ℝ)
include hg

theorem frontSeed_periodic : frontSeed g (s+d) z = frontSeed g s z := by
  have ev : event (s+d) z = event s z + X.cons d 0 := by
    rw [event, event, ← X.cons_add, add_zero]
  unfold frontSeed pCov christ pd
  rw [ev, hg _, ← fderiv_comp_add_right, show (fun x => g (x + X.cons d 0)) = g from funext hg]

theorem frontD_periodic (B : Mat 3) : frontD g (s+d) z (t+d) B = frontD g s z t B := by
  unfold frontD; rw [flow_periodic hg]

theorem printJac_periodic (A : Mat 3 4) : printJac g (s+d) z (t+d) A = printJac g s z t A := by
  unfold printJac frontBack
  rw [rhs_periodic hg, flow_periodic hg, frontSeed_periodic hg, frontD_periodic hg]

end Tune
end

namespace Ep
open scoped Dominance
open Tune Ray Gauge

variable [Epoch]

private theorem nominal_unit [Backdrop] (hroom : flatStation.Roomy design)
    {s t : ℋ ℝ} {z : ℋ (Phase 3)}
    (hz : Ev (len z.1 ≤ 0.4 ∧ freq z = 1))
    (ht : Ev (|t-s| ≤ design.τ)) :
    ordinary.Dom (1 : ℋ ℝ) (frontD stationI s z t (frontSeed stationI s z)).det := by
  -- Roll both times by a period shift.
  obtain ⟨j, s₀, cs⟩ : ∃ (j : ℋ ℤ) (s₀ : ℝ), Cv (s + mark j) s₀ := by
    obtain ⟨i, s₀, hi⟩ := exists_cv_mod s Δ_pos
    exact ⟨-i, s₀, by simpa [mark, sub_eq_add_neg]⟩
  have times : Ev (|t + mark j - (s + mark j)| ≤ design.τ) := by simpa using ht
  have dt : ordinary.Dom (t + mark j) 1 := by dominance only [cs.dom, times]
  have dz : ordinary.Dom z 1 := by
    have b : Ev (‖z‖ ≤ 1) := by
      evt [hz]
      exact max_le ((norm_le_len _).trans (hz.1.trans (by norm_num))) ((norm_le_len _).trans hz.2.le)
    dominance only [b]
  obtain ⟨t₀, ct⟩ := dt.exists_cv
  obtain ⟨z₀, cz⟩ := dz.exists_cv
  have a : len z₀.1 ≤ 0.4 :=
    (cz.post (continuous_len.comp continuous_fst).continuousAt).mem_closed
      isClosed_Iic (hz.mono fun h => h.1)
  have b : len z₀.2 = 1 :=
    (cz.post (continuous_len.comp continuous_snd).continuousAt).mem_closed
      isClosed_singleton (hz.mono fun h => h.2)
  have c := Cv.mem_closed ((ct.sub cs).abs) isClosed_Iic times
  have ne := (hroom.wide.short.good s₀ t₀ c z₀ a b).2
  have cv := (Backdrop.metric.front cs ct cz (len_ne_zero.mp (by rw [b]; exact one_ne_zero))).post
    Mat.continuous_det.continuousAt
  have cv' : Cv (frontD stationI s z t (frontSeed stationI s z)).det
      (frontD flatI s₀ z₀ t₀ (frontSeed flatI s₀ z₀)).det := cv.congr_ev (by
    evt [Backdrop.periodic] with p
    rw [frontSeed_periodic (p j), frontD_periodic (p j)])
  exact cv'.lower_dom ne

/-- The front Jacobian stays nondegenerate for all short flights.
No normalization needed (start within radius 0.4). -/
theorem nominal_det [Backdrop] (hroom : flatStation.Roomy design)
    {s t : ℋ ℝ} {z : ℋ (Phase 3)}
    (hx : Ev (len z.1 ≤ 0.4)) (hn : Ev (z.2 ≠ 0))
    (ht : Ev (|t-s| ≤ design.τ)) :
    ordinary.Dom (1 : ℋ ℝ) (frontD stationI s z t (frontSeed stationI s z)).det := by
  have unit := nominal_unit (z := dir z) hroom (hx.and (hn.mono fun h => freq_dir h)) ht
  have he : Ev (frontD stationI s (dir z) t (frontSeed stationI s (dir z)) =
      frontD stationI s z t (frontSeed stationI s z)) := by
    evt [Backdrop.metric.regular, hn] with hf hn
    obtain ⟨_, hf⟩ := hf
    have h := inv_pos.mpr (freq_pos.mpr hn)
    rw [dir, frontSeed_dil h.le, frontD_dil (hf.flows _ _ hn) h]
  have eq := he.mono fun h => congrArg Mat.det h
  dominance! only [eq, unit]
end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
