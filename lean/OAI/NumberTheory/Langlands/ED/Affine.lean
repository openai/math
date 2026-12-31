module

public import OAI.NumberTheory.Langlands.ED.Horizontal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linearized degree calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


omit [Division] in
/-- Induction on complex matrices from Gaussian rational Hermitian matrices,
using addition and complex scaling. -/
@[elab_as_elim] theorem mat_induction {P : Matrix d d ℂ → Prop} (V)
    (mat : ∀ W : Width d, P W.mat)
    (add : ∀ X Y, P X → P Y → P (X + Y))
    (smul : ∀ (a : ℂ) X, P X → P (a • X)) : P V := by
  by_contra hn
  let S : Submodule ℂ (Matrix d d ℂ) :=
    ⟨⟨⟨{X | P X}, fun {x y} => add x y⟩, show P 0 by rw [← Width.mat_zero]; apply mat⟩,
      fun a x => smul a x⟩
  obtain ⟨f,ne,k⟩ := S.exists_dual_map_eq_bot_of_notMem (show V ∉ S from hn) inferInstance
  suffices (f : Matrix d d ℂ → ℂ) = 0 from ne (congr_fun this V)
  apply Poly.ext_mat (.linear f) .zero
  intro W
  rw [Pi.zero_apply, ← Submodule.mem_bot ℂ, ← k]
  exact ⟨_,mat W,rfl⟩

namespace Scalar.Family

variable [PencilExtension.{0}] [R.Coherent] {s : Scalar R}
    {A : Diagram d R.B} (ha : s.Family Set.univ A)

def degreeForm (ha : s.Family Set.univ A) :
    Matrix d d ℂ →ₗ[ℂ] ℂ :=
  ha.isDegree.poly.diff 0

theorem degreeForm_mat (W : Width d) :
    ha.degreeForm W.mat = bdeg (A W) - (bdeg (A 0) : ℂ) := by
  rw [← ha.isDegree.eval (Set.mem_univ W), ha.degree_affine]
  rw [add_sub_cancel_left]
  rfl

theorem gram_eq (x y) :
    gram A x y = ha.degreeForm (dir x y) / brank (A 0) := by
  unfold gram dxy
  rw [zero_add, ha.degree_affine, ha.degree_affine, map_zero,
    add_zero, add_sub_cancel_left]
  rfl

theorem degreeForm_step (W : Width d) (x : d → GaussRat) (q : ℚ) :
    q * ha.degreeForm (dir (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)) =
      bdeg (A (W + q • Width.sq x)) - (bdeg (A W) : ℂ) := by
  have m := ha.degreeForm_mat (W + q • Width.sq x)
  rw [Width.mat_add, Width.mat_smul, Width.mat_sq, map_add, map_smul, degreeForm_mat,
    smul_eq_mul] at m
  linear_combination m

end Scalar.Family
end OAI.NumberTheory.Langlands.ED
