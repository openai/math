module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.LimitProof
public import OAI.NumberTheory.Langlands.ParamArchDefs
import OAI.ArithmeticGeometry.Langlands.ArchKernel.Circle

/-!
# Archimedean block integral

P3 §27 places:complex/digamma kernels, after positive-half angular integration.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open MeasureTheory.Langlands NumberTheory.Langlands

open TimeGroup Complex _root_.MeasureTheory ArchBlock

-- Polar coordinates on a shell
abbrev shell (x : ℝ) (u : Circle) := polar (.ofAdd x, u)

lemma weight_shell (m : ℤ) (s : ℂ) (x : ℝ) (u : Circle) :
    weightChar (m,s) (shell x u) = (u : ℂ)^m * exp (s*x) := by
  unfold weightChar shell
  rw [← polar_symm_snd, polar.symm_apply_apply, ← ofReal_ofNat,
    ← ofReal_mul, time_polar]
  rfl

variable {x : ℝ}

private lemma plus_int (hx : 0 < x) (m : ℤ) (s : ℂ) :
    Integrable (fun u => (plusDensity x u : ℂ) * weightChar (m,s) (shell x u))
      (haarProb Circle) := by
  simp_rw [weight_shell]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  have := continuous_plusDensity hx.ne'
  have h (u : Circle) : (u : ℂ) ≠ 0 := by simp
  exact (continuous_ofReal.comp this).mul
    ((continuous_subtype_val.zpow₀ m fun u => Or.inl (h u)).mul continuous_const)

private abbrev q (x : ℝ) := exp (-(x : ℂ))

private lemma denom (hx : 0 < x) :
    1 - q x ≠ 0 ∧ 1 + q x ≠ 0 := by
  have hm : 1 - Real.exp (-x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  have hp : 1 + Real.exp (-x) ≠ 0 := by positivity
  unfold q
  rw [← ofReal_neg, ← ofReal_exp]
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hp⟩

private lemma kernel_mul (hx : 0 < x) (a : ℂ) :
    exp (-a*x) = archKernel a x * ((1 - q x)*(1 + q x)) := by
  have den : 1 - exp (-2*(x : ℂ)) = (1 - q x)*(1 + q x) := by
    rw [show -2*(x : ℂ) = -x + -x by ring, exp_add]
    unfold q
    ring
  rw [archKernel, den, div_mul_cancel₀ _ (mul_ne_zero (denom hx).1 (denom hx).2)]

private lemma kernel_succ (s : ℂ) :
    archKernel (1/2 + (s+1)) x = archKernel (1/2 + s) x * q x := by
  unfold archKernel q
  rw [show -(1/2 + (s+1))*x = -(1/2+s)*x + -x by ring, exp_add]
  ring

private lemma plus_formula (hx : 0 < x) (m : ℤ) (s : ℂ) :
    (∫ u, (plusDensity x u : ℂ) * weightChar (m,-s) (shell x u)
      ∂(haarProb Circle)) =
      archKernel (1/2 + (s + m.natAbs / 2)) x * (1 + q x) := by
  simp_rw [weight_shell]
  simp_rw [← mul_assoc]
  rw [integral_mul_const, moment hx.ne', abs_of_pos hx]
  push_cast
  rw [div_mul_eq_mul_div, ← exp_nat_mul, ← exp_add, ← exp_add]
  rw [show -(x : ℂ) / 2 + m.natAbs * (-x / 2) + -s * x =
    -(1/2 + (s + m.natAbs / 2))*x by ring, kernel_mul hx]
  rw [div_eq_iff (denom hx).1]
  ring

private lemma minus_formula (hx : 0 < x) (s : ℂ) :
    (∫ u, (minusDensity x : ℂ) * weightChar (0,-s) (shell x u)
      ∂(haarProb Circle)) =
      archKernel (1/2 + s) x * (1 - q x) := by
  simp only [weight_shell, zpow_zero, one_mul, integral_const, probReal_univ,
    one_smul, minusDensity]
  push_cast
  rw [div_mul_eq_mul_div, ← exp_add,
    show -(x : ℂ) / 2 + -s * x = -(1/2 + s)*x by ring, kernel_mul hx]
  rw [div_eq_iff (denom hx).2]
  ring

/-- The plus computation is the complex formula; in the real case, a parity sign
combines it with the minus sheet, or two opposite angular weights double it. -/
theorem mix_block (hx : 0 < x) (b : ArchBlock) :
    mix b.degree x
      (fun u => b.dual.complexChar (polar (.ofAdd x,u)))
      (fun u => b.dual.jChar (polar (.ofAdd x,u))) =
      radialKernel b.shifts x := by
  change mix _ _ (fun u => b.dual.complexChar (shell x u))
    (fun u => b.dual.jChar (shell x u)) = _
  cases b with
  | real e s =>
    simp [degree, dual, mix, complexChar, jChar, weights, shifts, radialKernel]
    simp_rw [← mul_assoc]
    rw [integral_mul_const, minus_formula hx, plus_formula hx]
    fin_cases e <;> norm_num [kernel_succ] <;> ring
  | complex m s =>
    simp [degree, dual, mix, complexChar, weights, shifts, radialKernel,
      plus_formula hx, -one_div, kernel_succ, mul_add]
  | plane k s =>
    simp [degree, dual, mix, complexChar, jChar, weights, shifts, radialKernel,
      -one_div, kernel_succ, mul_add]
    rw [integral_add (plus_int hx _ _) (plus_int hx _ _), plus_formula hx, plus_formula hx]
    simp
    ring

end OAI.ArithmeticGeometry.Langlands.ArchKernel
