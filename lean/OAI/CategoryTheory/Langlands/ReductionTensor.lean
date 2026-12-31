module

public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.CategoryTheory.Langlands.ReductionTail
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TailTensorBasic

/-!
# Tensor and reduction
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {A A' B B' : FB C}

private theorem strict_tensor {f : Mor A A'} {g : Mor B B'} (hf : f.StrictMono)
    (hg : g.StrictMono) : (f ⊗ₐ g).StrictMono :=
  wr_seq_wl f g ▸ (hf.tensor_right B).seq (hg.tensor_left A')

variable [GenericKit.{u}] [LengthComplete C]

theorem genRed_tensor (d : ℝ) (S : Sb (gen C A)) (T : Sb (gen C B)) :
    genRed (B := A ⊗ₒ B) d (S.tensor (Y := gen C B) T) =
      (genRed d S).tensor (genRed d T) := by
  obtain ⟨_,_,i,_,hi,rfl⟩ := gen_lift_cut S
  obtain ⟨_,_,j,_,hj,rfl⟩ := gen_lift_cut T
  rw [← Mor.range_tensor, genRed_range hi.mono, genRed_range hj.mono,
    ← Mor.range_tensor]
  rw [← gen_tensor]
  exact genRed_range (strict_tensor hi.mono hj.mono) d

theorem genTail_tensor (d r : ℝ) (S : Sb (gen C A)) (T : Sb (gen C B)) :
    genTail (A := A ⊗ₒ B) d r (S.tensor (Y := gen C B) T) =
      (genRed d S).tensor (genTail d r T) := by
  rw [genTail, genRed_tensor]
  change (tau _ (_ ⊗ₒ _)).push _ = _
  rw [tau_tensor, Sb.push_tensor, Mor.aid_push]
  rfl

theorem genTail_tensor_right (d r : ℝ) (S : Sb (gen C A)) (T : Sb (gen C B)) :
    genTail (A := A ⊗ₒ B) d r (S.tensor (Y := gen C B) T) =
      (genTail d r S).tensor (genRed d T) := by
  rw [genTail, genRed_tensor]
  change (tau _ (_ ⊗ₒ _)).push _ = _
  rw [tau_tensor_right, Sb.push_tensor, Mor.aid_push]
  rfl

end OAI.CategoryTheory.Langlands
