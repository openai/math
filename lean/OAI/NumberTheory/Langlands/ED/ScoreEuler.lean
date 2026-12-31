module

public import OAI.NumberTheory.Langlands.ED.Score
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
import OAI.NumberTheory.Langlands.ED.Euler

/-! # Computing Euler polynomials with affine score -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped InnerProductSpace

variable [Division] {d : Type} [Fintype d]

theorem euler_scale_score {C : Ac} {f : C → ℝ} {D : Set (Width d)}
    (h : Upper D) (A : Diagram d C)
    (M : Matrix d d ℂ →ₗ[ℂ] ℂ) {r : Width d → ℝ}
    (hr : ∀ W : Width d, M W.complex.val = r W)
    (a b : ℝ) (hd : ∀ W ∈ D, f (A W) = a + r W * b) :
    euler f D A = fun W => a + M W * b := by
  refine IsEuler.euler_eq ⟨⟨?_,?_⟩,?_⟩ h
  · exact (.add (.const _) (.mul (.linear M) (.const _)))
  · intro W x y t
    rw [map_add,map_smul,smul_eq_mul,map_add]
    ring
  · intro W hw
    rw [hd W hw, hr, Complex.ofReal_add, Complex.ofReal_mul]

variable {R : Arith} {A : Diagram d R.B}

theorem gram_scale_score
    (M : Matrix d d ℂ →ₗ[ℂ] ℂ) {r : Width d → ℝ}
    (hr : ∀ W : Width d, M W.complex.val = r W)
    (a b : ℝ) (hd : ∀ W, bdeg (A W) = a + r W * b)
    (x y) :
    gram A x y = M (dir x y) * b / brank (A 0) := by
  rw [gram,dxy,euler_scale_score Upper.univ A M hr a b (fun W _ => hd W)]
  simp

/-- A family with exact list costs thus has the internal Gram of the list. -/
theorem gram_of_score {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : (d → ℂ) →ₗ[ℂ] E) (hp : 0 < brank (A 0)) (a : ℝ)
    (hd : ∀ W, bdeg (A W) = a + score v W * brank (A 0))
    (x y) :
    gram A x y = ⟪v y, v x⟫_ℂ := by
  rw [gram_scale_score (scoreC v) (scoreC_width v) _ _ hd,
    scoreC_dir,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

end OAI.NumberTheory.Langlands.ED
