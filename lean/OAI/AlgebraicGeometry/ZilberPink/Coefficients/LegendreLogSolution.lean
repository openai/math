module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreEquation
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.EulerGauge
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Logarithmic solutions of the Legendre equation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

variable {T t : ℂ → ℂ} {P : ℂ → GL Ix ℂ}

lemma Equation.log (h : Equation T P) (ht : AnalyticAt ℂ t 0) (e : T =ᶠ[high] t ∘ q) :
    ∃ (N : Sq) (C : GL Ix ℂ) (G : ℂ → Sq),
      N * N = 0 ∧ (N ≠ 0 ↔ den (t 0) = 0) ∧
      Tendsto G (𝓝 0) (𝓝 1) ∧
      ∀ᶠ z in high, (P z).val = C.val * (1 + z • N) * G (q z) := by
  have small := tendsto_q.mono_right nhdsWithin_le_nhds
  have reg : ∀ᶠ z in high, den (t (q z)) ≠ 0 := by
    filter_upwards [e,h] with z ez hz
    rw [Function.comp_apply] at ez
    exact ez ▸ hz.1
  obtain ⟨A,a,a2,nz,k⟩ := pull_euler ht (by
    intro hn
    obtain ⟨z,pos,neg⟩ := (reg.and (small.eventually hn)).exists
    exact neg pos)
  let b : ℂ := 2 * Real.pi * Complex.I
  let ℓ (z : ℂ) := b*z
  have dl z : HasDerivAt ℓ b z := by simpa using (hasDerivAt_id' z).const_mul b
  have ql z : q z = Complex.exp (ℓ z) := q_eq_exp z
  have dq z : HasDerivAt q (q z * b) z := (funext ql).symm ▸ (dl z).cexp
  obtain ⟨C,G,c,G0,g,m⟩ := exists_log_form (L := high) (P := fun z => (P z).val)
    (ℓ := ℓ) (d := fun _ => b) a (.of_nilpotent ⟨2, by rwa [sq]⟩)
    (fun s hs => by
      obtain ⟨U,l,o,ct,r⟩ := high_open (p := fun z => z ∈ s) hs
      exact ⟨U,l,o,isConnected_iff_connectedSpace.mpr inferInstance,r⟩)
    (funext ql ▸ small) (by
      filter_upwards [h,high_nhds e,reg,small.eventually (ht.eventually_analyticAt.and k)]
        with z hz ez gz kt
      refine ⟨dl _, (P z).isUnit, ?_⟩
      have dt : HasDerivAt T (b * (q z * deriv t (q z))) z := by
        rw [← mul_assoc, mul_comm b, mul_comm]
        exact (kt.1.differentiableAt.hasDerivAt.comp z (dq z)).congr_of_eventuallyEq ez
      have := hz.2 _ dt
      rw [ez.self_of_nhds, Function.comp_apply, mul_smul, kt.2 gz] at this
      rw [← ql]
      exact this)
  refine ⟨b • A 0,c.unit,G,?_,?_, G0 ▸ g.self_of_nhds.1.continuousAt.tendsto, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, a2, smul_zero, smul_zero]
  · have bn : b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    simpa [smul_eq_zero, bn] using nz
  · filter_upwards [m] with z mz
    have sq0 : (ℓ z • A 0)^2 = 0 := by rw [smul_pow, sq (A 0), a2, smul_zero]
    have exp : NormedSpace.exp (ℓ z • A 0) = 1 + z • b • A 0 := by
      rw [Grid.exp_of_pow_zero ℂ sq0, smul_smul, mul_comm z]
      simp [Finset.sum_range_succ, ℓ]
    rw [mz, ql, exp]
    rfl

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
