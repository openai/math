module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.PhysicalCriterion
import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Blowup
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Symmetries
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.BoundedMild

/-!
# From the physical test to finite-time blowup

Apply the test on the maximal lifespan of the periodic solution. Viscosity
scaling converts the cascade deadline of three to the deadline 3/r in
the requested units. This bound is independent of the lattice.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open _root_.MeasureTheory OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel
open OAI.Analysis.Fourier.WeightedSobolev
open StableCascade PhysicalRecovery BoundedMild
open scoped ContDiff FastLp FastSob

theorem PeriodicLaunches.transfer (hyp : PeriodicLaunches) : Transfer := by
  intro ν hν
  obtain ⟨b, hb, rate⟩ := lower_velocity hν
  refine ⟨b, hb, fun N => ?_⟩
  obtain ⟨a, ha, μ, hμ, r, hr, units, k, D, _, σ, hσ, test⟩ := hyp ν hν N
  obtain ⟨R, pos, large, off⟩ := support_radius ha.compact D
  refine ⟨a, ha, R, pos, off, 3 / r, by positivity, fun Γ sep => ?_⟩
  let u := periodize Γ (a : R3 → R3)
  have germ := periodize_germ pos off sep
  have smooth : ContDiff ℝ ∞ u := lift_smooth germ ha.smooth
  have sol : Solenoidal u :=
    (solenoidal_iff_coordDivergence (smooth.of_le (by simp))).mpr <| funext <| lift_sol germ <|
      congrFun ((solenoidal_iff_coordDivergence (ha.smooth.of_le (by simp))).mp ha.solenoidal)
  have bc (j : ℕ) : BoundedContDiff j u := by
    obtain ⟨C, h⟩ := contDiff_bc (ha.smooth.of_le (nat_le_infty j)) ha.compact
    exact ⟨C, lift_jet germ h⟩
  refine ⟨⟨smooth, sol, periodic_periodize _ _, bc, ?_⟩, hasSum_periodize pos off sep,
    fun x h => (center_germ pos off sep (x := x) (by linarith)).self_of_nhds⟩
  have mem := KernelOperators.bc_memLp (bc 0)
  let f := mem.toLp u
  have ae : u =ᵐ[volume] f := mem.coeFn_toLp.symm
  let g := r⁻¹ • f
  have rep : (r⁻¹ • u) =ᵐ[volume] g :=
    ((Lp.coeFn_smul r⁻¹ f).trans (ae.symm.const_smul _)).symm
  have sm := smooth.const_smul r⁻¹
  have endTime : lifespan μ g ≤ (3 : ℝ) := by
    refine test Γ (sep.mono (by linarith)) _ _ _
      (driftRegular hμ hσ.le rep sm ((bc k).const_smul r⁻¹) (sol.smul _)) ?_ ?_
    · rw [periodize_smul]
      exact velocity_zero hμ rep sm.continuous
    · intro t ht hl y x
      have per : Function.Periodic (r⁻¹ • u) (-(y : R3)) :=
        fun z => congrArg (r⁻¹ • ·) (periodic_periodize Γ a (-y) z)
      rw [sub_eq_add_neg]
      exact periodic_velocity hμ rep sm.continuous per ht hl _
  have deadline : lifespan ν f ≤ (3 / r : ℝ) := by
    have h := life_scale hμ hr g (3 / r)
    rw [← units, mul_div_cancel₀ _ hr.ne', show r • g = f from smul_inv_smul₀ hr.ne' _] at h
    exact le_of_not_gt fun ht => endTime.not_gt (h.mp ht)
  have hp := lifespan_pos hν f
  let T := (lifespan ν f).toReal
  have life : lifespan ν f = T :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) deadline) (ne_bot_of_gt hp)).symm
  rw [life, EReal.coe_le_coe_iff] at deadline
  refine ⟨f, ae, T, by simpa [life] using hp, deadline, life, ?_, rate f life⟩
  exact fun t ht y => periodic_velocity hν ae smooth.continuous (periodic_periodize Γ a y)
    ht.1 (by rw [life]; exact EReal.coe_lt_coe ht.2)

end OAI.MathematicalPhysics.NavierStokes.Periodization
