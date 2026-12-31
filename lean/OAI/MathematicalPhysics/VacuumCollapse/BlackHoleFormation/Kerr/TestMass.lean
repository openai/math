module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrTest

/-!
# Probe criterion by squared mass

Scalar tests of continuous functions, not necessarily smooth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory SmoothBranching.Ultra SmoothBranching.Gauge

public lemma Zone.continuousOn_loc (z : Zone) [UIdx] :
    ContinuousOn z.loc z.set :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_id.congr fun y => (z.loc_val y).symm)

namespace Test
open SmoothBranching

variable {z : Zone} (μ : Test z) {ε : Hy ℝ} {θ : Bool} {f : ∀ [UIdx], z.Loc → ℝ}

public lemma scalar_iff (f : ∀ [UIdx], z.Loc → ℝ) :
    GBound (Rel θ) (L2 μ.m) (fun x => f (z.loc x)) ε ↔
      ∀ᶠ p in μ.probes, f p.x ≲{θ} ε * p.A := by
  rw [μ.l2_iff f]
  refine eventually_congr (.of_forall fun p => ⟨Rel.pre ?_, Rel.pre ?_⟩) <;>
    exact Bound.of_at 1 (.of_forall (by simp))

public lemma mass_integrable [UIdx] {f : z.Loc → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (z.loc x) ^ 2) μ.m := by
  let : IsFiniteMeasure μ.m := μ.finite
  rw [← Measure.restrict_eq_self_of_ae_mem μ.lives]
  exact ((hf.pow 2).comp_continuousOn z.continuousOn_loc).integrableOn_compact z.compact

public lemma mass_iff (hf : ∀ [UIdx], Continuous f) :
    √(∫ x, f (z.loc x) ^ 2 ∂μ.m) ≲{θ} ε ↔
      ∀ᶠ p in μ.probes, f p.x ≲{θ} ε * p.A := by
  have hi [UIdx] : Integrable (fun x => ‖f (z.loc x)‖ ^ 2) μ.m := by
    simpa using μ.mass_integrable hf
  have hm : Ev ((L2 μ.m).mem fun x => f (z.loc x)) :=
    .of_forall ⟨_, ball.lof_integrable_sq hi⟩
  rw [← μ.scalar_iff f, EvValid.iff (.of_forall L_valid), and_iff_right hm]
  refine iff_of_eq (congrArg (fun a : Hy ℝ => a ≲{θ} ε) ?_)
  funext i
  simpa using (L_norm (p := .two) hi).symm

public lemma one_of_volume {C : ℝ} (h : Ev (μ.m.real Set.univ ≤ C)) :
    ∀ᶠ p in μ.probes, 1 ≲ p.A := by
  have hm : √(∫ _ : V 4, (1:ℝ) ^ 2 ∂μ.m) ≲{false} 1 :=
    Bound.of_at √C (h.mono fun h => by
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt h)
  simpa only [one_mul, Rel] using (μ.mass_iff (f := fun _ => 1) continuous_const).mp hm

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
