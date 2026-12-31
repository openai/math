module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Velocity
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.InitialRegularity
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.HeatTesting

/-! # Joint continuity of the velocity at continuous initial data -/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open KernelOperators Function

variable {ν : ℝ} {a : R3 → R3} {f : Leb ⊤ R3} (hν : 0 < ν) (ae : a =ᵐ[volume] f)
include hν ae

lemma norm_velocity_sub_heat {t} (ht : t ∈ positiveTimes ν f) (x) :
    ‖velocity ν f t x - heat (ν * t) a x‖ ≤ ‖solution ν f t - free ν f t‖ := by
  obtain ⟨P, hP, eval⟩ := evaluator volume ℝ R3 x
  have pos : 0 < RCLike.re (ν * t) := mul_pos hν ht.1
  have eq := eval (contDiff_heat pos le_top ((Lp.memLp f).ae_eq ae.symm)).continuous
    (heatLp_rep ae.symm pos)
  rw [← eval (continuous_velocity ..) (velocity_ae hν ht).symm, ← eq, ← map_sub]
  exact (P.le_of_opNorm_le hP _).trans_eq (one_mul _)

theorem continuousOn_velocity (cont : Continuous a) :
    ContinuousOn (uncurry (velocity ν f)) (insert 0 (positiveTimes ν f) ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨rfl | ht, -⟩
  case inr => exact (joint hν ht x).continuousAt.continuousWithinAt
  rw [insert_eq, union_prod, continuousWithinAt_union]
  constructor
  · exact ((cont.comp continuous_snd).continuousAt.continuousWithinAt).congr
      (fun z hz => by simp [uncurry, mem_singleton_iff.mp hz.1, velocity_zero hν ae cont])
      (by simp [uncurry, velocity_zero hν ae cont])
  let l := 𝓝[positiveTimes ν f ×ˢ univ] ((0 : ℝ), x)
  have reached : ∀ᶠ z in l, z.1 ∈ positiveTimes ν f :=
    eventually_mem_nhdsWithin.mono fun _ h => h.1
  have time : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_fst, reached.mono fun _ h => h.1⟩
  have sm : Tendsto (fun z => ν * z.1) l (𝓝 0) := by
    simpa using (time.mono_right nhdsWithin_le_nhds).const_mul ν
  have pos : ∀ᶠ z in l, 0 < ν * z.1 := reached.mono fun _ h => mul_pos hν h.1
  have trace : Tendsto (fun z => heat (ν * z.1) a z.2) l (𝓝 (a x)) := by
    refine (approx (F := fun z y => a (z.2 - y)) sm (A := 1) (M := ‖solution ν f 0‖)
      (pos.mono fun _ h => ⟨h, by simp [heatSector, h.le, abs_of_pos h]⟩)
      (.of_forall fun z => ⟨by fun_prop, fun y => ?_⟩) ?_).congr' ?_
    · rw [← velocity_zero hν ae cont]
      exact norm_velocity_le ..
    · have space : Tendsto (Prod.snd : ℝ × R3 → R3) l (𝓝 x) := continuousWithinAt_snd
      apply cont.continuousAt.tendsto.comp
      simpa using (space.comp tendsto_fst).sub (tendsto_snd (g := 𝓝 (0 : R3)))
    · exact pos.mono fun _ h => (heat_eq h _ _).symm
  have small := ((tendsto_solution_sub_free hν f).comp time).norm
  rw [norm_zero] at small
  change Tendsto _ _ (𝓝 (velocity ν f 0 x))
  rw [velocity_zero hν ae cont]
  refine trace.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small)
  filter_upwards [reached] with z h
  rw [dist_comm, dist_eq_norm]
  exact norm_velocity_sub_heat hν ae h _

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
