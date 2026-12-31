module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Positive real logarithm and powers as continuous homomorphisms
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace OAI.Analysis.Langlands

open Langlands

theorem _root_.OAI.Analysis.Langlands.Units.nnreal_pos (x : ℝ≥0ˣ) : 0 < (x : ℝ≥0) := pos_iff_ne_zero.mpr x.ne_zero

theorem _root_.OAI.Analysis.Langlands.Units.coe_nnreal_pos (x : ℝ≥0ˣ) : 0 < (x : ℝ) := x.nnreal_pos

open Multiplicative

/-- Log equivalence on positive reals. -/
def logEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun x := ofAdd (Real.log x)
  invFun y := Units.mk0 ⟨Real.exp y.toAdd, (Real.exp_pos _).le⟩
    ((show (0 : ℝ≥0) < ⟨Real.exp y.toAdd, _⟩ from Real.exp_pos _).ne')
  left_inv x := Units.ext (NNReal.eq (Real.exp_log x.coe_nnreal_pos))
  right_inv y := congrArg ofAdd (Real.log_exp y.toAdd)
  map_mul' x y := congrArg ofAdd (Real.log_mul x.coe_nnreal_pos.ne' y.coe_nnreal_pos.ne')
  continuous_toFun := by
    exact (NNReal.continuous_coe.comp Units.continuous_val).log fun x => x.coe_nnreal_pos.ne'
  continuous_invFun := by
    exact Units.isEmbedding_val₀.continuous_iff.mpr
      (NNReal.isEmbedding_coe.continuous_iff.mpr Real.continuous_exp)

theorem logEquiv_apply (x : ℝ≥0ˣ) : logEquiv x = ofAdd (Real.log x) := rfl

theorem coe_logEquiv_symm_apply (y : Multiplicative ℝ) :
    (logEquiv.symm y : ℝ) = Real.exp y.toAdd := rfl

/-- Negative log equivalence on positive reals. -/
def negLogEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun x := (logEquiv x)⁻¹
  invFun y := logEquiv.symm y⁻¹
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [mul_comm]
  continuous_toFun := logEquiv.continuous.inv
  continuous_invFun := logEquiv.symm.continuous.comp continuous_inv

theorem negLogEquiv_apply (x : ℝ≥0ˣ) : negLogEquiv x = ofAdd (-Real.log x) := rfl

theorem coe_negLogEquiv_symm_apply (y : Multiplicative ℝ) :
    (negLogEquiv.symm y : ℝ) = Real.exp (-y.toAdd) := rfl

/-- Power map. -/
def rpowHom (r : ℝ) : ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  toFun x := logEquiv.symm (ofAdd ((logEquiv x).toAdd * r))
  map_one' := by simp
  map_mul' x y := by simp [add_mul]
  continuous_toFun := by
    have h : Continuous fun x => (logEquiv x).toAdd := logEquiv.continuous
    exact logEquiv.symm.continuous.comp (h.mul continuous_const)

theorem coe_rpowHom (r : ℝ) (x : ℝ≥0ˣ) : (rpowHom r x : ℝ) = (x : ℝ) ^ r :=
  (Real.rpow_def_of_pos x.coe_nnreal_pos r).symm

@[simp] theorem rpowHom_val (r : ℝ) (x : ℝ≥0ˣ) : (rpowHom r x : ℝ≥0) = (x : ℝ≥0) ^ r :=
  NNReal.eq (by rw [coe_rpowHom, NNReal.coe_rpow])

end OAI.Analysis.Langlands
