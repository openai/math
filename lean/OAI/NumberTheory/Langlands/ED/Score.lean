module

public import OAI.NumberTheory.Langlands.ED.EulerDefs
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Score of a list of vectors

Use the linear map from row space (e.g., `s.vec A` of the ambient height).
On a rank-one width, the score reads off the corresponding squared norm.
The complexified score reads off actual inner products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped InnerProductSpace
open Matrix

variable {d : Type}

/-- A score is a restriction of a complex-linear form on matrices
that is real on rational widths and positive-semidefinite on squares. -/
structure IsScore (r : Width d → ℝ) : Prop where
  repr : ∃ L : Matrix d d ℂ →ₗ[ℂ] ℂ, ∀ W : Width d, L W.complex.val = r W
  sq (x : d → GaussRat) : 0 ≤ r (Width.sq x)

/-- Widths with strictly positive effective width (given `w`). -/
def effective (r : Width d → ℝ) (w : ℝ) := {W | 0 < w + r W}

section

variable [Fintype d]
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (v : (d → ℂ) →ₗ[ℂ] E)

open scoped Classical in
/-- Complexified score from Hermitian Gram. -/
def scoreC : Matrix d d ℂ →ₗ[ℂ] ℂ where
  toFun W := ∑ i, ∑ j, W i j * ⟪v (Pi.single i 1), v (Pi.single j 1)⟫_ℂ
  map_add' W U := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' z W := by simp [mul_assoc, Finset.mul_sum]

/-- Score assigned to a (rational, Hermitian) width by `v`. -/
def score (W : Width d) : ℝ := (scoreC v W.complex.val).re

theorem scoreC_apply [DecidableEq d] (W : Matrix d d ℂ) :
    scoreC v W = ∑ i, ∑ j, W i j * ⟪v (Pi.single i 1), v (Pi.single j 1)⟫_ℂ := by
  unfold scoreC
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr!

theorem scoreC_dir (x y : d → ℂ) :
    scoreC v (dir x y) = ⟪v y, v x⟫_ℂ := by
  classical
  have h (z : d → ℂ) : v z = ∑ i, z i • v (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [scoreC_apply, h y, h x, sum_inner]
  simp [inner_sum, inner_smul_left, inner_smul_right, dir, vecMulVec, mul_assoc,
    mul_left_comm]

theorem scoreC_conjTranspose (W : Matrix d d ℂ) :
    scoreC v Wᴴ = star (scoreC v W) := by
  classical
  rw [scoreC_apply, scoreC_apply, Finset.sum_comm]
  simp

theorem scoreC_width (W : Width d) :
    scoreC v W.complex.val = score v W := by
  let z := scoreC v W.complex.val
  have h : star z = z := by
    unfold z
    rw [← scoreC_conjTranspose, W.complex.hermitian.eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem score_sq (x : d → GaussRat) :
    score v (Width.sq x) = ‖v (GaussRat.toComplex ∘ x)‖ ^ 2 := by
  rw [score, Width.complex_sq, Width.sq_val, ← dir, scoreC_dir,
    inner_self_eq_norm_sq_to_K]
  simp [pow_two]

theorem isScore_score : IsScore (score v) where
  repr := ⟨scoreC v, scoreC_width v⟩
  sq x := by rw [score_sq]; exact sq_nonneg _

end

end OAI.NumberTheory.Langlands.ED
