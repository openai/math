module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Reindex
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.CovariantDerivative
public import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction

/-!
# Covariant sums and tensor products
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

section

variable {K I J : Type} [Field K] [CharZero K]
  [Fintype I] [Fintype J] (D : Derivation ℚ K K)

lemma cov_sum (A : Matrix I I K) (B : Matrix J J K) (x y) :
    cov D (fromBlocks A 0 0 B) (Sum.elim x y) =
      Sum.elim (cov D A x) (cov D B y) := by
  simp only [cov_apply,fromBlocks_mulVec_sumElim_diag]
  ext (i|j) <;> rfl

lemma cov_through (e : I ≃ J) (A : Matrix J J K) (x) :
    cov D (A.submatrix e e) (x ∘ e) = cov D A x ∘ e := by
  rw [cov_apply,submatrix_mulVec_equiv,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id]
  rfl

lemma cov_copies [DecidableEq I] [DecidableEq J] (A : Matrix J J K) (x : I × J → K) :
    Function.curry (cov D (Period.cross 0 A) x) =
      fun i => cov D A (Function.curry x i) := by
  funext i j
  simp [cov_apply,Function.curry,mulVec,dotProduct,Period.cross,
    Fintype.sum_prod_type_right]
end

lemma cross_ns : ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
    [DecidableEq I] [DecidableEq J]
    (A : iMat ℂ I I) (B : iMat ℂ J J),
    Period.cross (asMat ℂ I I A) (asMat ℂ J J B) =
      asMat ℂ (I × J) (I × J) ✧(Period.cross A B) := by
  eventually M =>
  intros
  rw [cross_eq]
  lin_transfer
  rw [cross_eq]
lin_bill cross_ns

section
variable {T J W Y K : Type} [Fintype T] [Fintype J] [Fintype W] [Fintype Y]
  [DecidableEq J] [DecidableEq Y] [Field K] [CharZero K]

lemma compatible_of_slots (e : Layout T J W Y)
    {p : Op.JetAction K (W → K)} {q : Op.JetAction K (Y → K)} (D : Op.Dir K)
    (A : Matrix W W K) (B : Matrix Y Y K)
    (hp : ∀ x, p.X D x = cov D A x)
    (hq : ∀ x, q.X D x = cov D B x) :
    compatible e p q D
      (cov D ((fromBlocks 0 0 0
        (fromBlocks A 0 0 (Period.cross 0 B))).submatrix e e)) := by
  intro x
  obtain ⟨b,z,v,rfl⟩ := glue_surj e x
  rw [leaf_glue, glue,cov_through,cov_sum,cov_sum, ← glue, leaf_glue,
    cov_copies, cov_apply,zero_mulVec,add_zero]
  simp only [Op.deriv,hp,hq]
  rfl

end

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
