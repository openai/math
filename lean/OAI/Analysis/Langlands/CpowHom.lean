module

public import OAI.Analysis.Langlands.PositiveReal
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import OAI.GroupTheory.Langlands.RealCharacter

/-! Power characters on positive reals. -/

@[expose] public section

noncomputable section
open scoped NNReal

namespace OAI.Analysis.Langlands

open Langlands GroupTheory.Langlands

/-- Complex power of a positive real. -/
def cpowHom (s : ℂ) : ℝ≥0ˣ →ₜ* ℂˣ where
  toFun x := Units.mk0 (Complex.exp (s * Real.log x)) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by
    simp [Real.log_mul x.coe_nnreal_pos.ne' y.coe_nnreal_pos.ne', mul_add, Complex.exp_add])
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((NNReal.continuous_coe.comp Units.continuous_val).log fun x ↦ x.coe_nnreal_pos.ne'))))

theorem coe_cpowHom (s : ℂ) (x : ℝ≥0ˣ) :
    (cpowHom s x : ℂ) = Complex.exp (s * Real.log x) := rfl

theorem coe_cpowHom_eq_cpow (s : ℂ) (x : ℝ≥0ˣ) :
    (cpowHom s x : ℂ) = ((x : ℝ) : ℂ) ^ s := by
  rw [coe_cpowHom, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
    x.coe_nnreal_pos.ne'), Complex.ofReal_log x.coe_nnreal_pos.le, mul_comm]

theorem norm_cpowHom (s : ℂ) (x : ℝ≥0ˣ) :
    ‖(cpowHom s x : ℂ)‖ = (x : ℝ) ^ s.re := by
  simp [coe_cpowHom, Complex.norm_exp, Real.rpow_def_of_pos x.coe_nnreal_pos, mul_comm]

@[simp] theorem cpowHom_zero : cpowHom 0 = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext (by simp [coe_cpowHom])

theorem cpowHom_add (s t : ℂ) : cpowHom (s + t) = cpowHom s * cpowHom t :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext (by simp [coe_cpowHom, add_mul, Complex.exp_add])

theorem cpowHom_neg (s : ℂ) : cpowHom (-s) = (cpowHom s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cpowHom_add, neg_add_cancel, cpowHom_zero])

open Multiplicative

theorem coe_cpowHom_exp (s : ℂ) (x : ℝ) :
    (cpowHom s (logEquiv.symm (ofAdd x)) : ℂ) = Complex.exp (s * x) := by
  rw [coe_cpowHom, coe_logEquiv_symm_apply, Real.log_exp]
  rfl

theorem cpowHom_injective : Function.Injective cpowHom :=
  fun _ _ h ↦ real_character_inj fun _ ↦ by rw [← coe_cpowHom_exp, ← coe_cpowHom_exp, h]

theorem cpowHom_surjective : Function.Surjective cpowHom := by
  intro f
  obtain ⟨s, hs⟩ := real_character (fun t ↦ f (logEquiv.symm (ofAdd t)))
    (Units.continuous_val.comp (f.continuous.comp logEquiv.symm.continuous))
    (by simp) (by intros; simp)
  refine ⟨s, ContinuousMonoidHom.ext fun x ↦ Units.ext ?_⟩
  rw [coe_cpowHom, ← hs, ← logEquiv_apply, logEquiv.symm_apply_apply]

end OAI.Analysis.Langlands
