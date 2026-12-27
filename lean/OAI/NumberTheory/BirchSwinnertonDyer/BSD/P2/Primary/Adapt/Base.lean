module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrix basics for flag reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Filter Matrix Real
open scoped Classical

variable {v : AbsPlace} {I : Type} [DecidableEq I] [Fintype I]

def Whole (v : AbsPlace) (A : Matrix I I Qbar) : Prop :=
  ∀ i j, v.abs (A i j) ≤ 1

def Lower (key : I → ℕ) (A : Matrix I I Qbar) : Prop :=
  ∀ i j, key i < key j → A i j = 0

variable {A B : Matrix I I Qbar}


lemma Lower.det {key} (h : Lower key A) (hk : Function.Injective key) :
    A.det = ∏ i, A i i :=
  @_root_.Matrix.det_of_isLowerTriangular _ _ _ _ _ (LinearOrder.lift' key hk) A (fun i j ↦ h i j)

omit [DecidableEq I] in
lemma Whole.mul (h : Whole v A) (k : Whole v B) (hv : ¬v.IsArch) : Whole v (A*B) := by
  intro i j; rw [mul_apply]
  refine AbsPlace.abs_sum_le_of_not_isArch hv zero_le_one fun _ _ ↦ ?_
  rw [map_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (h ..)) (k ..)

lemma Whole.det (h : Whole v A) (hv : ¬v.IsArch) : v.abs A.det ≤ 1 := by
  rw [det_apply']
  refine AbsPlace.abs_sum_le_of_not_isArch hv zero_le_one fun _ _ ↦ ?_
  rw [map_mul]
  refine _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (AbsPlace.abs_intCast_le_one hv _)) ?_
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ v.abs.nonneg _) (fun _ _ ↦ h ..)

lemma inv_apply (A : Matrix I I Qbar) (i j) :
    A⁻¹ i j = (A.updateRow j (Pi.single i 1)).det / A.det := by
  simp [inv_def,Ring.inverse_eq_inv,adjugate_apply,div_eq_inv_mul]

lemma Whole.inv (h : Whole v A) (hv : ¬v.IsArch) (hd : v.abs A.det = 1) :
    Whole v A⁻¹ := by
  intro i j
  rw [inv_apply,map_div₀,hd,div_one]
  refine Whole.det (fun k l ↦ ?_) hv
  rw [updateRow_apply,Pi.single_apply]
  split_ifs
  · simp
  · simp
  · exact h ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
