module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.ODE.Gronwall

-- internal

/-!
# Damping norm energy along a ray

To test a given drift law against a moving quadratic form, along a
curve of velocity proportional to the raised frequency. Use for the
two auxiliary blocks, projecting either norm from the pair. Common
calculation for source transport, ribbons, and action estimates.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Tensor

open Set Raw

-- begin internal

private lemma deriv_quad {S : Set ℝ} {t b : ℝ}
    {N : ℝ → Ten ℝ} {N' : Ten ℝ} {w : ℝ → X 4} {w' : X 4}
    (hN : HasDerivWithinAt N (b • N') S t) (hw : HasDerivWithinAt w (b • w') S t) :
    HasDerivWithinAt (fun r => quad (N r) (w r))
      (b * (quad N' (w t) + 2 * bil (N t) (w t) w')) S t := by
  refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivWithinAt_pi.mp hN s(i, j)).fun_mul (hasDerivWithinAt_pi.mp hw i)).fun_mul
      (hasDerivWithinAt_pi.mp hw j)).congr_deriv ?_
  ein_tensor [quad, bil]

-- end internal

variable {u : Ten ℝ} {ξ : X 4} {D : X 4 → X 4 → X 4}

theorem StrictOne.le {N : Ten ℝ} {dN : Four (Ten ℝ)}
    (h : StrictOne u N dN D) (hξ : quad u ξ = 0) (hp : 0 < mv u ξ 0) (v : X 4) :
    quad (gDrift u dN ξ) v + 2 * bil N v (D ξ v) ≤
      -200 * mv u ξ 0 * quad N v := /-impl-/ by
  by_cases hv : v = 0
  · simp [hv, quad, bil]
  · exact (h _ hξ hp v hv).le

variable {t b : ℝ} {n : X 4 → Norms} {x w : ℝ → X 4}

/-- Differentiation formula. `p` selects the norm in question. -/
theorem energy_deriv {S : Set ℝ} {v : X 4} (p : Norms →L[ℝ] Ten ℝ)
    (hx : HasDerivWithinAt x (b • mv u ξ) S t)
    (hn : DifferentiableAt ℝ n (x t))
    (hw : HasDerivWithinAt w (b • v) S t) :
    HasDerivWithinAt (fun r => quad (p (n (x r))) (w r))
      (b * (quad (gDrift u (fun i => p (grad4 n (x t) i)) ξ) (w t) +
        2 * bil (p (n (x t))) (w t) v)) S t := /-impl-/ by
  have dn := p.hasFDerivAt.comp_hasDerivWithinAt t (hn.hasFDerivAt.comp_hasDerivWithinAt t hx)
  rw [map_smul, map_smul, fderiv_eq_sum, map_sum] at dn
  simp only [map_smul] at dn
  exact deriv_quad dn hw

/-- Decay at rate 200 per unit time. -/
theorem StrictOne.decay {p : Norms →L[ℝ] Ten ℝ}
    (h : StrictOne u (p (n (x t))) (fun i => p (grad4 n (x t) i)) D)
    (hx : HasDerivAt x (b • mv u ξ) t)
    (hn : DifferentiableAt ℝ n (x t))
    (hw : HasDerivAt w (b • D ξ (w t)) t)
    (hξ : quad u ξ = 0) (hp : 0 < mv u ξ 0) (hb : 0 ≤ b) :
    let e r := quad (p (n (x r))) (w r)
    ∃ d, HasDerivAt e d t ∧ d ≤ -200 * (b * mv u ξ 0) * e t := /-impl-/ by
  refine ⟨_, hasDerivWithinAt_univ.mp (energy_deriv p hx.hasDerivWithinAt hn
    hw.hasDerivWithinAt), ?_⟩
  rw [mul_left_comm (-200 : ℝ), mul_assoc b]
  exact mul_le_mul_of_nonneg_left (h.le hξ hp _) hb

/-- Integrate the differential inequality over a closed interval. -/
theorem energy_integrate {s c : ℝ} {e : ℝ → ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∃ d, HasDerivWithinAt e d (Icc s t) r ∧ d ≤ c * e r) :
    e t ≤ Real.exp (c*(t-s)) * e s := /-impl-/ by
  rw [mul_comm, ← gronwallBound_ε0]
  apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun r => c * e r)
    (fun r hr => (h r hr).choose_spec.1.continuousWithinAt) _ le_rfl (by simp) t
    (right_mem_Icc.mpr hst)
  intro r hr _ hlt
  obtain ⟨_, hd, hb⟩ := h r (Ico_subset_Icc_self hr)
  exact (hd.mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hr)).liminf_right_slope_le (hb.trans_lt hlt)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
