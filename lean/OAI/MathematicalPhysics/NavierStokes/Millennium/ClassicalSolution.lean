module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.Formulation
public import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.Equation
import OAI.Analysis.VectorCalculus.Intrinsic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From the Millennium equations to classical solutions

`toSolvesClassically` turns a putative global solution of (A) into a
classical solution on positive times in the sense used by the breakdown
theorem. We reverse the order of the space and time arguments. At a
positive time, the time derivative within the closed half-line agrees
with the ordinary derivative.
-/

open Set Function MeasureTheory OAI.Analysis.VectorCalculus
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

public section

/-- A smooth, compactly supported initial datum meets all the decay
bounds. Each weighted derivative norm attains a global maximum. -/
theorem InitialVelocityCondition.of_compactSupport {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu₀ : InitialVelocityCondition u₀) (hc : HasCompactSupport u₀) :
    InitialVelocityConditionDecay u₀ := by
  refine ⟨hu₀, fun m K => ?_⟩
  let g := fun x => (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ m u₀ x‖
  have hg : Continuous g := by
    apply Continuous.mul
    · exact (continuous_const.add continuous_norm).rpow_const (by
        intro x
        left
        change 1 + ‖x‖ ≠ 0
        positivity)
    · exact (hu₀.smooth.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
  have hcg : HasCompactSupport g := (hc.iteratedFDeriv m).norm.mul_left
  obtain ⟨y, hy⟩ := hg.exists_forall_ge_of_hasCompactSupport hcg
  refine ⟨g y, fun x => (le_div_iff₀ (by positivity)).2 ?_⟩
  rw [mul_comm]
  exact hy x

namespace NavierStokesExistenceAndSmoothness

variable {ν : ℝ} {a : R3 → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothness ν a 0 v p)
include h

/-- Put time first in the smoothness hypotheses. -/
theorem timeFirst :
    ContDiffOn ℝ ∞ (uncurry (flip v)) (Ici 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (uncurry (flip p)) (Ici 0 ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ Prod.swap (Ici (0 : ℝ) ×ˢ (univ : Set R3)) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hm : MapsTo Prod.swap (Ici (0 : ℝ) ×ˢ (univ : Set R3)) (univ ×ˢ Ici 0) :=
    fun _ h => ⟨h.2, h.1⟩
  exact ⟨h.velocity_smooth.comp hs hm, h.pressure_smooth.comp hs hm⟩

theorem solenoidal {t : ℝ} (ht : 0 ≤ t) (x) : coordDivergence (flip v t) x = 0 := by
  rw [coordDivergence_eq_trace]
  exact h.div_free x t ht

/-- Recover the ordinary derivative and coordinate form of the unforced equation. -/
theorem equation {t : ℝ} (ht : 0 < t) (x) :
    HasDerivAt (v x)
      (ν • coordLaplacian (flip v t) x - advect (flip v t) (flip v t) x - grad (flip p t) x) t := by
  have ht' : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hv' := h.velocity_smooth.contDiffAt (x := (x, t))
    (prod_mem_nhds Filter.univ_mem ht')
  have hx : ContDiffAt ℝ 2 (flip v t) x :=
    (hv'.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hd : DifferentiableAt ℝ (v x) t :=
    (hv'.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have heq := h.navier_stokes x t (le_of_lt ht)
  rw [derivWithin_of_mem_nhds ht', Pi.zero_apply, Pi.zero_apply, add_zero] at heq
  apply hd.hasDerivAt.congr_deriv
  rw [coordLaplacian_eq_laplacian hx, advect_eq_fderiv, grad_eq_gradient, sub_right_comm]
  exact eq_sub_of_add_eq heq

end NavierStokesExistenceAndSmoothness

open ClassicalBreakdown

/-- A whole-space solution with zero force gives a classical solution
with the same velocity, pressure and uniform energy bound. -/
theorem NavierStokesExistenceAndSmoothnessRn.toSolvesClassically
    {ν : ℝ} {u₀ : R3 → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p) :
    ∃ E, SolvesClassically ν u₀ (Ioi 0) (flip v) (flip p) E := by
  obtain ⟨hv, hp⟩ := h.timeFirst
  obtain ⟨E, hE⟩ := h.globally_bounded_energy
  exact ⟨E,
    { init := funext h.initial_condition
      cont := hv.continuousOn.mono <|
        prod_mono_left (insert_subset (mem_Ici.mpr le_rfl) Ioi_subset_Ici_self)
      smooth := hv.mono (prod_mono_left Ioi_subset_Ici_self)
      smooth_p := hp.mono (prod_mono_left Ioi_subset_Ici_self)
      solenoidal := fun _ ht => h.solenoidal (le_of_lt ht)
      equation := fun _ ht => h.equation ht
      square_integrable := fun t ht => (h.integrable t (le_of_lt ht)).integrable_sq
      energy := fun t ht => (hE t (le_of_lt ht)).le }⟩

end

end OAI.MathematicalPhysics.NavierStokes.Millennium
