module

public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.NumberTheory.Langlands.TensorPP.PPPull
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityScalar
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Criterion for tensor measurement: test on rectangles of subobjects of generating wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac


universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] [Abel D] [TensorExact D]

-- DELETE once ofCategory_rect
private theorem rect_eq {X Y : D} (p : Sb X) (q : Sb Y) :
    (TensorPP.ofCategory D).rect p q = p.tensor q := by
  rw [Sb.tensor_eq_inf]
  unfold TensorPP.rect TensorPP.lcyl
  rw [TensorPP.ofCategory_cyl, TensorPP.ofCategory_cyl]
  have h : (tBraid Y X).hom.push ((tRight X).sub q) = (tLeft X).sub q := by
    rw [← Sb.tensor_top, ← Sb.top_tensor]
    exact Sb.braid_push_tensor q ⊤
  rw [← h]
  rfl

theorem TFun.tensorMeasured [Measured D] (F : TFun C D) (d : F.SubquotDense)
    (hu : len D (F (tUnit C)) = 1)
    (h : ∀ {X Y} (p : Sb (F X)) (q : Sb (F Y)),
      (len D).sb (((TensorPP.ofCategory D).pull F).rect p q) =
        (len D).sb p * (len D).sb q) :
    TensorMeasured D where
  len_tUnit' := ((len D).iso F.unit).trans hu
  len_tObj X Y := by
    rw [mul_comm]
    refine d.length_scalar ((len D).precomp (tRight_exact Y)) _ _ (fun {A} p => ?_) X
    rw [mul_comm]
    refine d.length_scalar ((len D).precomp (tLeft_exact p.obj)) _ _ (fun {B} q => ?_) Y
    rw [← h, TensorPP.pull_rect, rect_eq]
    change len D _ = (len D).sb ((F.mul _ _).hom.push (p.tensor q))
    rw [(len D).sb_push_monic (F.mul _ _).hom_monic]
    exact ((len D).rk_monic (p.incl_monic.tensor q.incl_monic)).symm

end OAI.NumberTheory.Langlands
