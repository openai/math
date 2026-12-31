module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodicFormulation
public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalComparison
import OAI.MathematicalPhysics.NavierStokes.Millennium.ClassicalSolution
import OAI.MathematicalPhysics.NavierStokes.Periodization.Scaling
import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData
import OAI.Analysis.VectorCalculus.Intrinsic
import OAI.Analysis.VectorCalculus.Solenoidal

/-! # Converting a large-torus blowup to the unit-periodic counterexample -/

open Set Function OAI.Analysis.VectorCalculus
open scoped ContDiff

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

open Periodization

/-- Restrict a putative global solution of (B) to one closed time interval. -/
theorem NavierStokesExistenceAndSmoothnessPeriodic.toSolvesPeriodically {ν : ℝ} {a : R3 → R3}
    {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic ν a 0 v p) (T : ℝ) :
    SolvesPeriodically (cubicLattice 1) ν T a (flip v) (flip p) where
  init := funext h.initial_condition
  cont := h.timeFirst.1.continuousOn.mono (prod_mono_left Icc_subset_Ici_self)
  smooth := h.timeFirst.1.mono (prod_mono_left (fun _ ht => ht.1.le))
  smooth_p := h.timeFirst.2.mono (prod_mono_left (fun _ ht => ht.1.le))
  periodic t ht := periodic_cubic fun i x => h.isOnePeriodic_velocity t ht.1 x i
  periodic_p t ht := periodic_cubic fun i x => h.isOnePeriodic_pressure t ht.1.le x i
  solenoidal _ ht := h.solenoidal ht.1.le
  equation _ ht := h.equation ht.1

/-- The explicit datum on the unit torus is L times the large-torus
datum evaluated at Lx. -/
theorem unit_periodic_counterexample {ν L T₀ b : ℝ} {a : R3 → R3}
    (hν : 0 < ν) (hL : 0 < L) (h : PeriodicBlowup (cubicLattice L) ν T₀ b a) :
    let u₀ := fun x => L • a (L • x)
    InitialVelocityConditionPeriodic u₀ ∧
      ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p := by
  intro u₀
  have div := (solenoidal_iff_coordDivergence (h.smooth.of_le (by simp))).mp h.solenoidal
  have c := (h.smooth.comp (contDiff_id.const_smul L)).const_smul L
  refine ⟨⟨⟨fun x => ?_, c⟩, fun x i => ?_⟩, ?_⟩
  · unfold divergence u₀
    rw [← coordDivergence_eq_trace, coordDivergence_op.const_smul, coordDivergence_op.comp_smul,
      div, Pi.zero_apply, smul_zero, smul_zero]
  · exact periodic_scale (cubicLattice_smul (mul_one L)) h.periodic L
      ⟨_, single_mem_cubicLattice i 1⟩ x
  rintro ⟨v, p, sol⟩
  have scaled := (sol.toSolvesPeriodically (L⁻¹ ^ 2 * T₀)).scale
    (cubicLattice_smul (inv_mul_cancel₀ hL.ne')) (inv_pos.mpr hL)
  have same : (fun x => L⁻¹ • u₀ (L⁻¹ • x)) = a := by ext x; simp [u₀, hL.ne']
  rw [same] at scaled
  exact h.excludes (cubicCell hL) hν le_rfl _ _ scaled

end OAI.MathematicalPhysics.NavierStokes.Millennium
