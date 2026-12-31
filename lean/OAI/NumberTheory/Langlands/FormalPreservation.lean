module
public import OAI.NumberTheory.Langlands.FormalSpecTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.FormalSpecGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Sb.SbTensorLength

/-! # Preservation of tensor and PP in deep windows -/

public section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac

namespace FG
open MeasureTheory

variable [GenericKit.{0}] {D : Ac.{0}} [Abel D] [TauDepth D]
    [Measured D] [LengthComplete D] [LocalCore D] [SemTensor D] [TailTensor D]

theorem genLen_fixed (P : FG D)
    (le : len (FG D) (P ⊗ₒ P) ≤ (len (FG D) P)^2) :
    ∀ v, genLen v P = len (FG D) P := by
  let r := len (FG D) P
  let f (v : Eval D) := genLen v (P ⊗ₒ P) - (2*r) * genLen v P + r^2
  have ff v : f v = (genLen v P - r)^2 := by unfold f; rw [genLen_tensor]; ring
  have n v : 0 ≤ f v := (ff v).symm ▸ sq_nonneg _
  have i : (∫ v, f v ∂evalLaw D) ≤ 0 := by
    have j := (integrable_genLen P).const_mul (2*r)
    unfold f
    rw [integral_add ((integrable_genLen (P ⊗ₒ P)).sub' j)
      (integrable_const _), integral_sub (integrable_genLen _) j, integral_genLen,
      integral_const_mul, integral_genLen,integral_const]
    simp only [probReal_univ,one_smul]
    dsimp [r]
    linarith
  have c : Continuous f := (continuous_genLen _ |>.sub
    (continuous_const.mul (continuous_genLen _))).add continuous_const
  intro v
  by_contra h
  exact i.not_gt (integral_pos_of_integrable_nonneg_nonzero (x := v) c
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) n
    (by rw [ff]; exact pow_ne_zero _ (sub_ne_zero.mpr h)))
end FG

namespace ArithmeticIntersections.Arith.Specialization
variable {R : Arith} {v : R.Place} [v.Central] (s : Specialization v) [s.Good]
variable [GenericKit.{0}] {D : Ac.{0}} [Abel D] [TauDepth D]
    [Measured D] [LengthComplete D] [LocalCore D] [SemTensor D] [TailTensor D]
variable [SlopeTensor R] {F : STFun v.Tors D} (h : F.LocalTensor)
variable (r : s.SpGenRank h.toLocalExact) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)

local notation "sp" => s.spGen h.toLocalExact
local notation "L" => len (FG D)

private theorem rk_tensor :
    rk (((genTarget h).mul A.inB B.inB).hom.push ((sp A X).tensor (sp B Y))) =
      L ((sp A X).obj ⊗ₒ (sp B Y).obj) :=
  ((L).sb_push_monic ((genTarget h).mul A.inB B.inB).hom_monic _).trans
    ((L).rk_monic ((sp A X).incl_monic.tensor (sp B Y).incl_monic))

include r

/-- Evaluated ranks at **all** evaluations agree, by zero variance. -/
theorem genLen_spGen (w : Eval D) : genLen w (sp A X).obj = rk X := by
  have eq : L (sp A X).obj = rk X := r A X
  refine (FG.genLen_fixed _ ?_ w).trans eq
  rw [eq,← rk_tensor]
  exact (rk_mono (s.spGen_tensor_le h A A X X)).trans
    (((r _ _).trans (X.len_sb_tensor X)).trans (sq _).symm).le

/-- Tensor compatibility without multiplicativity in the target. -/
theorem spGen_tensor_eq :
    ((genTarget h).mul A.inB B.inB).hom.push ((sp A X).tensor (sp B Y)) =
      sp (A.tensor B) (X.tensor Y) := by
  apply eq_of_le_of_rk_ge (s.spGen_tensor_le h A B X Y)
  have eq : L (sp B Y).obj = rk Y := r B Y
  rw [r, rk_tensor, FG.len_tensor_eq (s.genLen_spGen h r A X),eq]
  exact (X.len_sb_tensor Y).le

end ArithmeticIntersections.Arith.Specialization
end OAI.NumberTheory.Langlands
