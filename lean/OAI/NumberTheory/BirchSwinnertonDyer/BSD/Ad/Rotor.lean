module
public import OAI.NumberTheory.BirchSwinnertonDyer.PadMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Matrices for the two-way rotation and shear-cost calculus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix
variable {α β γ δ : Type}

def rotPair (α : Type) [DecidableEq α] (a b : ℝ) : Matrix (α ⊕ α) (α ⊕ α) ℝ :=
  fromBlocks (a • 1) (-(b • 1)) (b • 1) (a • 1)

namespace Rotor

variable (α β) [DecidableEq α] [DecidableEq β]

lemma scalar_pair (t : ℝ) :
    blockSum (t • (1 : Matrix α α ℝ)) (t • (1 : Matrix β β ℝ)) = t • 1 := by
  ext (i|i) (j|j) <;> simp [blockSum, one_apply]

lemma rot_zero (a : ℝ) : rotPair α a 0 = blockSum (a • 1) (a • 1) := by
  simp [rotPair,blockSum]

lemma rot_minus_one : rotPair α (-1) 0 = blockSum (-1) (-1) := by
  simp [rot_zero]

lemma weave (a b : ℝ) :
    reindex (Equiv.sumSumSumComm α α β β) (Equiv.sumSumSumComm α α β β)
      (blockSum (rotPair α a b) (rotPair β a b)) = rotPair (α ⊕ β) a b := by
  simp only [rotPair, blockSum_shuffleBlocks, ← neg_blockSum, scalar_pair]

variable {α β}

lemma scalar_perm (e : α ≃ β) (t : ℝ) :
    reindex e e (t • (1 : Matrix α α ℝ)) = t • 1 := by
  ext; simp [reindex_apply,one_apply]

lemma perm (e : α ≃ β) (a b : ℝ) :
    reindex (e.sumCongr e) (e.sumCongr e) (rotPair α a b) = rotPair β a b := by
  rw [rotPair, reindex_blockSquare]
  simp only [← neg_smul, scalar_perm, rotPair]

lemma unweave (a b : ℝ) :
    reindex (Equiv.sumSumSumComm α β α β) (Equiv.sumSumSumComm α β α β)
      (rotPair (α ⊕ β) a b) = blockSum (rotPair α a b) (rotPair β a b) := by
  rw [← weave]
  exact (reindex (Equiv.sumSumSumComm α α β β)
    (Equiv.sumSumSumComm α α β β)).symm_apply_apply _

variable [Fintype α]

lemma commute (a b : ℝ) (g : Matrix α α ℝ) :
    rotPair α a b * blockSum g g = blockSum g g * rotPair α a b := by
  simp [rotPair, blockSum, fromBlocks_multiply]

lemma nonsingular (α : Type) [Fintype α] [DecidableEq α]
    {a b : ℝ} (h : a^2 + b^2 = 1) : (rotPair α a b).det ≠ 0 := by
  have : rotPair α a b * rotPair α a (-b) = 1 := by
    simp [rotPair, fromBlocks_multiply, smul_smul, mul_comm b a, ← add_smul,
      add_comm (b*b), show a*a + b*b = 1 by simpa [sq] using h]
  intro he
  simpa [he] using congrArg Matrix.det this

variable (α)

/-- Rotate two inputs when the second is dilated by c. Upper shear is
the comparator change of coordinates. -/
lemma compare (c r a b : ℝ) (h₁ : a + c*b = r) (h₂ : b = c*a) :
    upperMatrix (-1) * (blockSum 1 (c • 1) * rotPair α a (-b)) =
      fromBlocks (r • 1) 0 ((-(c*b)) • 1) ((c*a) • 1) := by
  simp [upperMatrix, blockSum, rotPair, fromBlocks_multiply, smul_smul,
    mul_comm b c, mul_comm a c, ← add_smul, h₁, ← h₂]

/-- Opposite dilations differ from a shear by two rotations
(if a²+b²=1). -/
lemma speed (c d a b : ℝ) (ha : d*b = a) (hb : c*a = b) :
    blockSum (c • 1) (d • 1) * rotPair α b a =
      rotPair α a b * shearMatrix ((d-c) • 1) := by
  simp [blockSum, rotPair, shearMatrix, fromBlocks_multiply, smul_smul,
    ← neg_smul, ← add_smul]
  rw [show a + -((d-c)*b) = b*c by linarith, show b+(d-c)*a = a*d by linarith,
    mul_comm a c, mul_comm b d, hb, ha]
  exact ⟨rfl,rfl,rfl,rfl⟩

section
open Real

/-- Dilation shift of the lower comparator output. -/
def wing (t : ℝ) := Real.log (1 + Real.exp t ^ 2) / 2

lemma wing_sq (t : ℝ) : Real.exp (wing t) ^ 2 = 1 + Real.exp t ^ 2 := by
  rw [sq, ← exp_add, wing, add_halves, exp_log (by positivity)]

lemma wing_neg (t : ℝ) : wing (-t) = wing t - t := by
  apply exp_injective
  rw [exp_sub]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, wing_sq, wing_sq, exp_neg]
  field_simp
  ring

lemma wing_mono : Monotone wing := by
  intro s t h
  unfold wing
  gcongr

lemma angle (t : ℝ) :
    Real.exp (-wing t) ^ 2 + Real.exp (t - wing t) ^ 2 = 1 := by
  rw [exp_neg, exp_sub]
  field_simp
  exact (wing_sq t).symm

lemma compare_exp (t : ℝ) :
    ∃ u : Matrix α α ℝ, ∃ a b : ℝ, a^2 + b^2 = 1 ∧
      upperMatrix (-1) * (blockSum 1 (Real.exp t • 1) * rotPair α a b) =
        fromBlocks (Real.exp (wing t) • 1) 0 u (Real.exp (t - wing t) • 1) := by
  let a := Real.exp (-wing t)
  let b := Real.exp (t - wing t)
  have h₁ : a + Real.exp t * b = Real.exp (wing t) := by
    dsimp [a,b]
    rw [exp_neg, exp_sub]
    field_simp
    exact (wing_sq t).symm
  have h₂ : b = Real.exp t * a := (exp_add t (-wing t))
  exact ⟨_, a, -b, (by rw [neg_sq]; exact angle t), by
    simpa only [← h₂] using compare α _ _ a b h₁ h₂⟩

lemma speed_exp (t : ℝ) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧
      blockSum (Real.exp t • 1) (Real.exp (-t) • 1) * rotPair α b a =
        rotPair α a b * shearMatrix ((Real.exp (-t) - Real.exp t) • 1) :=
  ⟨_, _, angle t, speed _ _ _ _ _ (by rw [← exp_add, ← add_sub_assoc, neg_add_cancel, zero_sub])
    (exp_add _ _).symm⟩

end
end Rotor

namespace Rotor
open Real

/-- Estimate profile for dilation motion. -/
def liftCost (t : ℝ) := Real.log (1 + (Real.exp (-t) - Real.exp t)^2)

lemma lift_raw (t : ℝ) :
    1 + (Real.exp (-t) - Real.exp t)^2 =
      Real.exp (t+t) + Real.exp (-(t+t)) - 1 := by
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [neg_add, exp_add, exp_add]
  linarith

lemma liftCost_linear (t : ℝ) : liftCost t ≤ 2 * |t| := by
  unfold liftCost
  rw [log_le_iff_le_exp (by positivity), lift_raw, two_mul]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    linarith [exp_le_one_iff.mpr (show -(t+t) ≤ 0 by linarith)]
  · rw [abs_of_nonpos h, ← neg_add]
    linarith [exp_le_one_iff.mpr (show t+t ≤ 0 by linarith)]

lemma liftCost_square (t : ℝ) : liftCost t ≤ (2*t)^2 := by
  unfold liftCost
  rw [log_le_iff_le_exp (by positivity), lift_raw, two_mul]
  have h : Real.cosh (t+t) ^ 2 ≤ Real.exp ((t+t)^2) := calc
    _ ≤ Real.exp ((t+t)^2 / 2) ^ 2 := by
      exact pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = _ := by rw [sq (Real.exp _), ← exp_add, add_halves]
  linarith [sq_nonneg (Real.cosh (t+t) - 1), Real.cosh_eq (t+t)]

end Rotor

namespace Rotor
variable {K : Type*} [Field K]

lemma cols_split (f : Matrix γ α K) (g : Matrix γ β K) :
    fromCols f g = fromCols f 0 + fromCols 0 g := by
  ext i (j|j) <;> simp

lemma rows_split (f : Matrix β α K) (g : Matrix γ α K) :
    fromRows f g = fromRows f 0 + fromRows 0 g := by
  ext (i|i) j <;> simp

omit [Field K] in
lemma cols_swap (f : Matrix γ α K) (g : Matrix γ β K) :
    reindex (Equiv.refl γ) (Equiv.sumComm α β) (fromCols f g) = fromCols g f := by
  ext i (j|j) <;> rfl

omit [Field K] in
lemma rows_swap (f : Matrix β α K) (g : Matrix γ α K) :
    reindex (Equiv.sumComm β γ) (Equiv.refl α) (fromRows f g) = fromRows g f := by
  ext (i|i) j <;> rfl

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma cols_assoc (α : Type) [DecidableEq α] (f : Matrix γ β K) :
    reindex (Equiv.sumAssoc α β γ) (Equiv.sumAssoc α β γ)
      (shearMatrix (fromCols 0 f)) = blockSum 1 (shearMatrix f) := by
  ext (i|i|i) (j|j|j) <;>
    simp [reindex_apply, blockSum, shearMatrix, one_apply]

lemma rows_assoc (γ : Type) [DecidableEq γ] (f : Matrix β α K) :
    reindex (Equiv.sumAssoc α β γ) (Equiv.sumAssoc α β γ)
      (blockSum (shearMatrix f) 1) = shearMatrix (fromRows f 0) := by
  ext (i|i|i) (j|j|j) <;>
    simp [reindex_apply, blockSum, shearMatrix, one_apply]

lemma shear_shuffle (f : Matrix γ α K) (g : Matrix δ β K) (u : Matrix δ α K) :
    reindex (Equiv.sumSumSumComm α β γ δ) (Equiv.sumSumSumComm α β γ δ)
      (shearMatrix (fromBlocks f 0 u g)) =
      fromBlocks (shearMatrix f) 0 (fromBlocks 0 0 u 0) (shearMatrix g) := by
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [reindex_apply, shearMatrix, one_apply]

lemma shear_frame [Fintype α] [Fintype β]
    {A : Matrix α α K} {B : Matrix β β K} {f g : Matrix β α K}
    (h : B*f = g*A) :
    shearMatrix g * blockSum A B = blockSum A B * shearMatrix f := by
  simp [shearMatrix,blockSum,fromBlocks_multiply,h]

end Rotor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
