module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Horizontal/vertical splitting at a depth

Exact sup-norm bookkeeping for the depth gauge `PressureFeedback.Geo.bar`.
Its horizontal column scale is d; its vertical column scale is
1/d². Rather than repeatedly unpack coordinates we keep the
horizontal and vertical projections (`H`, `V`) as matrices.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Analysis.AsymptoticField Set Geo
open scoped FastCol Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale]

attribute [scoped trop_rule] norm_asymptoticUnitVec norm_matMul_le norm_mulVec_le

def diag (r z : 𝓡) : AsymptoticMatrix3 := Matrix.diagonal ![r, r, z]

abbrev H := diag 1 0
abbrev V := diag 0 1

lemma diag_one : diag 1 1 = 1 := by
  rw [diag, show (![1, 1, 1] : AsymptoticVector3) =
    fun _ => 1 from funext (by intro i; fin_cases i <;> rfl)]
  exact Matrix.diagonal_one

lemma diag_add (a b s t) : diag a b + diag s t = diag (a + s) (b + t) := by
  rw [diag, diag, diag, Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma H_add_V : H + V = (1 : AsymptoticMatrix3) := by rw [diag_add, add_zero, zero_add, diag_one]

lemma diag_mul (a b s t) : diag a b * diag s t = diag (a * s) (b * t) := by
  rw [diag, diag, diag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma diag_smul (a s t : 𝓡) : a • diag s t = diag (a * s) (a * t) := by
  rw [diag, diag, ← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma diag_project (a b) : diag a b = a • H + b • V := by
  rw [diag_smul, diag_smul, diag_add]; simp

lemma diag_h (a b) {i : Fin 3} (hi : i ≠ 2) :
    diag a b *ᵥ asymptoticUnitVec i = a • asymptoticUnitVec i := by
  ext j
  rw [diag, Matrix.mulVec_diagonal]
  fin_cases i <;> fin_cases j <;> simp_all [asymptoticUnitVec]

lemma diag_v (a b) : diag a b *ᵥ asymptoticUnitVec 2 = b • asymptoticUnitVec 2 := by
  ext j
  rw [diag, Matrix.mulVec_diagonal]
  fin_cases j <;> simp [asymptoticUnitVec]

lemma diag_ver (a b) (x : AsymptoticVector3) : (diag a b *ᵥ x) 2 = b * x 2 := by
  rw [diag, Matrix.mulVec_diagonal]; rfl

@[simp]
lemma H_ver (x : AsymptoticVector3) : (H *ᵥ x) 2 = 0 := by rw [diag_ver, zero_mul]

lemma V_v (x : AsymptoticVector3) : V *ᵥ x = x 2 • asymptoticUnitVec 2 := by
  ext i
  rw [V, diag, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [asymptoticUnitVec]

lemma vec_split (x : AsymptoticVector3) : H *ᵥ x + V *ᵥ x = x := by
  rw [← Matrix.add_mulVec, H_add_V, Matrix.one_mulVec]

lemma HV_mul (A B : AsymptoticMatrix3) : A * H * B + A * V * B = A * B := by
  rw [← add_mul, ← mul_add, H_add_V, mul_one]

@[scoped trop_rule]
lemma norm_diag (a b) : ‖diag a b‖ ≤ max ‖a‖ ‖b‖ :=
    norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => by
  by_cases h : i = 2
  · rw [h, diag_v, norm_smul, norm_asymptoticUnitVec, mul_one]; exact le_max_right ..
  · rw [diag_h _ _ h, norm_smul, norm_asymptoticUnitVec, mul_one]; exact le_max_left ..

lemma norm_V : ‖V‖ ≤ 1 := by trop []

lemma norm_columns_H {A : AsymptoticMatrix3} {c : ℝ} :
    ‖A * H‖ ≤ c ↔ ∀ i, i ≠ 2 → ‖A *ᵥ asymptoticUnitVec i‖ ≤ c := by
  constructor
  · intro h i hi
    have hv : ‖(A * H) *ᵥ asymptoticUnitVec i‖ ≤ c := by trop [h]
    rwa [← Matrix.mulVec_mulVec, diag_h _ _ hi, one_smul] at hv
  · intro h
    refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    by_cases e : i = 2
    · rw [e, diag_v, zero_smul, Matrix.mulVec_zero, norm_zero]
      exact (norm_nonneg _).trans (h 0 (by decide))
    · rw [diag_h _ _ e, one_smul]
      exact h i e

lemma norm_column_V (A : AsymptoticMatrix3) : ‖A * V‖ = ‖A *ᵥ asymptoticUnitVec 2‖ := by
  apply le_antisymm
  · refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    by_cases e : i = 2
    · rw [e, diag_v, one_smul]
    · rw [diag_h _ _ e, zero_smul, Matrix.mulVec_zero, norm_zero]
      exact norm_nonneg _
  · have hv : ‖(A * V) *ᵥ asymptoticUnitVec 2‖ ≤ ‖A * V‖ := by trop []
    rwa [← Matrix.mulVec_mulVec, diag_v, one_smul] at hv

@[simp]
lemma diag_T (a b) : (diag a b)ᵀ = diag a b := by simp [diag]

lemma diag_H (a b) : diag a b * H = a • H := by
  rw [diag_mul, diag_smul]; simp

lemma diag_V (a b) : diag a b * V = b • V := by
  rw [diag_mul, diag_smul]; simp

@[simp] lemma H_sq : H * H = H := by rw [diag_H, one_smul]
@[simp] lemma V_sq : V * V = V := by rw [diag_V, one_smul]

lemma norm_mul_diag (A : AsymptoticMatrix3) (a b) :
    ‖A * diag a b‖ = max (‖a‖ * ‖A * H‖) (‖b‖ * ‖A * V‖) := by
  apply le_antisymm
  · rw [diag_project, mul_add, mul_smul_comm, mul_smul_comm]
    trop []
  · apply max_le
    · rw [← norm_smul, ← mul_smul_comm, ← diag_H a b, ← mul_assoc]
      trop []
    · rw [← norm_smul, ← mul_smul_comm, ← diag_V a b, ← mul_assoc]
      trop []

lemma norm_diag_mul (A : AsymptoticMatrix3) (a b) :
    ‖diag a b * A‖ = max (‖a‖ * ‖H * A‖) (‖b‖ * ‖V * A‖) := by
  rw [← Matrix.norm_transpose (_ * A), Matrix.transpose_mul, diag_T, norm_mul_diag]
  rw [← Matrix.norm_transpose (_ * H), ← Matrix.norm_transpose (_ * V)]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, H, V, diag_T]

lemma norm_split (A : AsymptoticMatrix3) : ‖A‖ = max ‖A * H‖ ‖A * V‖ := by
  simpa [diag_one] using norm_mul_diag A 1 1

lemma norm_mul_split (A B : AsymptoticMatrix3) :
    ‖A * B‖ ≤ max (‖A * H‖ * ‖H * B‖) (‖A * V‖ * ‖V * B‖) := by
  have e : A * B = A * H * (H * B) + A * V * (V * B) := by
    rw [← mul_assoc, mul_assoc A H H, H_sq,
      ← mul_assoc (A * V), mul_assoc A V V, V_sq, HV_mul]
  rw [e]
  trop []

attribute [scoped trop_rule] Matrix.norm_transpose norm_adjugate_le norm_det_le

/-! ### Scaling -/

variable {d e : ℝ}

lemma scale_diag (d : ℝ) : scale d = diag (rod d) ((rod d) ^ 2)⁻¹ := rfl

lemma scale_inv_diag (d : ℝ) : (scale d)⁻¹ = diag (rod d)⁻¹ ((rod d) ^ 2) :=
  scale_inverse d

lemma norm_bar (hd : 0 < d) (A : AsymptoticMatrix3) :
    ‖bar d A‖ = max (d * ‖A * H‖) ((d ^ 2)⁻¹ * ‖A * V‖) := by
  rw [bar, scale_diag, norm_mul_diag, norm_inv, norm_pow, norm_rod hd]

lemma norm_inv_bar (hd : 0 < d) (A : AsymptoticMatrix3) :
    ‖(bar d A)⁻¹‖ = max (d⁻¹ * ‖H * A⁻¹‖) (d ^ 2 * ‖V * A⁻¹‖) := by
  rw [bar, Matrix.mul_inv_rev, scale_inv_diag, norm_diag_mul, norm_inv, norm_pow,
    norm_rod hd]

lemma norm_unbar (hd : 1 ≤ d) (A : AsymptoticMatrix3) :
    ‖A‖ ≤ d ^ 2 * ‖bar d A‖ := by
  have p := zero_lt_one.trans_le hd
  rw [norm_split A, norm_bar p]
  trop [hd]

lemma norm_inverse {A : AsymptoticMatrix3} (h : ‖A.det‖ = 1) : ‖A⁻¹‖ ≤ ‖A‖ ^ 2 :=
  norm_inv_matrix_unit h.ge le_rfl

lemma norm_vec_split (F : AsymptoticMatrix3) (v : AsymptoticVector3) :
    ‖F *ᵥ v‖ ≤ max (‖F * H‖ * ‖v‖) (‖F * V‖ * ‖v 2‖) := by
  have e : F *ᵥ v = (F * H) *ᵥ v + (F * V) *ᵥ (V *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, mul_assoc, V_sq, ← Matrix.add_mulVec,
      ← mul_add, H_add_V, mul_one]
  rw [e, V_v]
  trop []

/-- Pair two frames by comparing prices in their respective gauges. -/
lemma cross_ratio (hd : 0 < d) (he : 0 < e) (A B : AsymptoticMatrix3) :
    ‖A * B⁻¹‖ ≤ ‖bar d A‖ * ‖(bar e B)⁻¹‖ * max (d⁻¹ * e) ((d⁻¹ * e) ^ 2)⁻¹ := by
  rw [norm_bar hd, norm_inv_bar he]
  trop [norm_mul_split A B⁻¹, hd, he]

/-- For the corresponding frame-cost estimates on spatial shifts. -/
lemma segment {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : X → Y} {S : Set X} (reg : RegularOn f S) (op : IsOpen S) {x v} {a : ℝ}
    (h : ∀ s : 𝓡, ‖s‖ ≤ 1 → x + s • v ∈ S ∧ ‖dirDerivWithin univ v f (x + s • v)‖ ≤ a) :
    ‖f (x + v) - f x‖ ≤ a := by
  exact reg.step op (fun s hs => (h _ (col_unit_le hs)).1)
    fun s hs => (h _ (col_unit_le hs)).2

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
