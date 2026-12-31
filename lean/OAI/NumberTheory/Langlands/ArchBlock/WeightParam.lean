module

public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.ArchBlock.ArchBlockBasic
public import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.LocalChar.ArchClass
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Parameters on the complex multiplicative group
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchBlock

open Param

variable (a b : ℤ × ℂ)

/-- Parameter on the complex multiplicative group for one weight. -/
@[no_expose] def weightParam : Param ℂˣ :=
  lineUnit (LocalChar.arch ℂ a.1 a.2)

@[simp] theorem char_weightParam (z : ℂˣ) :
    (weightParam a).char z = weightChar a z := by
  simp [weightParam, LocalChar.coe_arch, modulus_apply, weightChar, Real.log_pow]

@[simp] theorem dim_weightParam : (weightParam a).dim = 1 := dim_lineUnit _

@[simp] theorem simple_weightParam : (weightParam a).Simple :=
  simple_of_dim_one (dim_weightParam _)

@[simp] theorem weightParam_zero : weightParam 0 = 1 := by
  ext
  simp [weightChar]

theorem weightParam_add : weightParam (a + b) = weightParam a * weightParam b := by
  simp [weightParam, LocalChar.arch_add]

@[simp] theorem dual_weightParam : (weightParam a).dual = weightParam (-a) := by
  simp [weightParam, LocalChar.arch_neg]

theorem weightParam_injective : Function.Injective weightParam := by
  intro x y h
  rw [weightParam, weightParam] at h
  replace h := (LocalChar.arch_ext_iff _ _).mp (lineUnit_injective h)
  simpa [LocalChar.weight_arch, Prod.ext_iff] using h

theorem exists_weightParam {P : Param ℂˣ} (h : P.Simple) : ∃ x, weightParam x = P := by
  have hd : P.dim = 1 := FRep.Simple.dim_of_comm h
  obtain ⟨m, s, -, hms⟩ := LocalChar.exists_arch P.detUnit
  exact ⟨(m, s), by simp [weightParam, hms, ← eq_lineUnit_of_dim_eq_one hd]⟩

theorem factors_weightParam_sum (m : Multiset (ℤ × ℂ)) :
    (m.map weightParam).sum.factors = m.map weightParam := by
  apply factors_eq _ _ rfl
  intro P hp
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hp
  exact simple_weightParam _

theorem weightParam_sum_injective :
    Function.Injective (fun m : Multiset (ℤ × ℂ) => (m.map weightParam).sum) := by
  intro m n h
  have e := congrArg factors h
  change (m.map weightParam).sum.factors = (n.map weightParam).sum.factors at e
  rw [factors_weightParam_sum, factors_weightParam_sum] at e
  exact Multiset.map_injective weightParam_injective e

theorem weightChar_add (z : ℂˣ) : weightChar (a + b) z = weightChar a z * weightChar b z := by
  simp only [← char_weightParam, weightParam_add, char_mul, Pi.mul_apply]

@[simp] theorem weightChar_one : weightChar a 1 = 1 := by simp [weightChar]

theorem weightChar_star (z : ℂˣ) : weightChar a (star z) = weightChar (flipWeight a) z := by
  have e : starRingEnd ℂ z / ‖(z : ℂ)‖ = ((z : ℂ) / ‖(z : ℂ)‖)⁻¹ := by
    rw [inv_div, div_eq_div_iff (by simp) z.ne_zero, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp [sq]
  simp [weightChar, flipWeight, e, -inv_div]

end OAI.NumberTheory.Langlands.ArchBlock
