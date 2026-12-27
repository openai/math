module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blush

/-!
# Completed L-function
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Modular Complex
open scoped Real

variable (E : EC ℚ)

/-- Completed L-function, omitting the conductor power. -/
def xi : ℂ → ℂ := mellin (plumb E.form)

private lemma cusp_form' : IsCuspForm (CongruenceSubgroup.Gamma E.conductor) 2 E.form :=
  E.cusp_form.mono (by
    intro a ha
    rw [CongruenceSubgroup.Gamma0_mem]
    rw [CongruenceSubgroup.Gamma_mem] at ha
    exact ha.2.2.1)

local instance : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩

theorem conv_xi (s : ℂ) : MellinConvergent (plumb E.form) s :=
  E.cusp_form'.conv_plumb s

theorem differentiable_xi : Differentiable ℂ E.xi :=
  E.cusp_form'.diff_mellin_plumb

local notation "τ" => (2 * π : ℂ)

theorem L_eq_xi {s : ℂ} (hs : 3/2 < s.re) :
    E.L s = τ ^ s / Gamma s * E.xi s :=
  (E.hasSum_an hs).unique (E.qSeries_form.hasSum_plumb (by simp)
    (by linarith) (E.hasSum_an hs).summable)

theorem xi_eq_L {s : ℂ} (hs : 3/2 < s.re) :
    E.xi s = (τ ^ s)⁻¹ * Gamma s * E.L s := by
  have ht : τ ^ s ≠ 0 := by simp [cpow_eq_zero_iff,Real.pi_ne_zero]
  have hg := Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  rw [E.L_eq_xi hs]
  field_simp

open UpperHalfPlane

lemma fricke_plumb {y : ℝ} (hy : 0 < y) :
    plumb E.form (E.conductor * y)⁻¹ =
      E.rootNumber * E.conductor * (y:ℂ)^2 * plumb E.form y := by
  have hN : (0 : ℝ) < E.conductor := by exact_mod_cast E.conductor_pos
  rw [plumb,plumb,ofComplex_apply_of_im_pos (by simp; positivity),
    ofComplex_apply_of_im_pos (by simpa)]
  rw [E.fricke ⟨Complex.I*y,by simpa⟩]
  · simp only [mul_pow,I_sq]
    ring
  · simp [div_eq_mul_inv]; ring

open MeasureTheory

/-- Functional equation. -/
theorem xi_functional_equation (s : ℂ) :
    E.xi s = E.rootNumber * (E.conductor : ℂ) ^ ((1 : ℂ) - s) * E.xi (2 - s) := by
  have hN : (0 : ℝ) < E.conductor := by exact_mod_cast E.conductor_pos
  have he : mellin (fun t => plumb E.form (E.conductor * t)⁻¹) (-s) =
      mellin (fun t => (E.rootNumber * E.conductor:ℂ) •
        ((t:ℂ) ^ (2:ℂ) • plumb E.form t)) (-s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp only
    rw [E.fricke_plumb ht]
    simp [mul_assoc]
  rw [mellin_comp_mul_left (fun y => plumb E.form y⁻¹) (-s) hN,
    mellin_comp_inv,neg_neg,ofReal_natCast,mellin_const_smul,
    mellin_cpow_smul,show -s + 2 = 2 - s by ring] at he
  have hn : (E.conductor:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply mul_left_cancel₀ (show (E.conductor:ℂ)^s ≠ 0 by simp [cpow_eq_zero_iff,hn])
  rw [xi, ← smul_eq_mul, he,smul_eq_mul,←mul_assoc,mul_left_comm _ (E.rootNumber:ℂ),
    ← cpow_add _ _ hn,add_sub_cancel,cpow_one]

theorem xi_neg_nat (t : ℕ) :
    τ ^ (t+2) * E.xi (-t) =
      E.rootNumber * E.euler.L (t+1) * E.conductor ^ (t+1) * (t+1).factorial := by
  have hr : 3/2 < ((t+2:ℕ):ℂ).re := by
    simp; linarith [(show (0:ℝ) ≤ t by positivity)]
  have hg : Gamma ((t+2:ℕ):ℂ) = (t+1).factorial :=
    (Nat.cast_succ (t+1) (R := ℂ)) ▸ Gamma_nat_eq_factorial _
  rw [E.xi_functional_equation,show (1:ℂ) - -t = ((t+1:ℕ):ℂ) by push_cast;ring,
    show (2:ℂ) - -t = ((t+2:ℕ):ℂ) by push_cast;ring,
    E.xi_eq_L hr, cpow_natCast, cpow_natCast, hg, AV.L,
    show ((t+2:ℕ):ℂ) - 1 = t + 1 by push_cast;ring]
  have ht : τ ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
