module

public import OAI.NumberTheory.Langlands.BL.BLInterval
public import OAI.NumberTheory.Langlands.BLTensor
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tensor product on windows as clipped tensor product of lattices
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BL

open CategoryTheory.Langlands

open scoped Ac
open BF

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] {A B : FB C} {d : ℝ}

theorem ofSb_tensor (hd : 0 ≤ d) (X : Sb (win d A)) (Y : Sb (win d B)) :
    ofSb (A := A ⊗ₒ B) (d := d) (X.tensor Y) =
      (ofSb X).tensor (ofSb Y) ⊔ (base _).move (-d) := by
  obtain ⟨A',a,u,h,he,rfl⟩ := exists_chart_ofSb hd X
  obtain ⟨B',b,v,k,ke,rfl⟩ := exists_chart_ofSb hd Y
  rw [he, ke, tensor_chart, ← Mor.range_tensor]
  exact ofSb_range_iso hd _ (u ⊗ₐ v) (by rw [bd_tensor', h, k, btensorIso_hom])

theorem ofSb_tensor_top (hd : 0 ≤ d) (X : Sb (win d A)) (B : FB C) :
    ofSb (A := A ⊗ₒ B) (d := d) (X.tensor (⊤ : Sb (win d B))) =
      (ofSb X).tensor (base B) := by
  rw [ofSb_tensor hd X (⊤ : Sb (win d B)), ofSb_top]
  apply sup_eq_left.mpr
  simpa [tensor_move_left] using tensor_mono (le_ofSb hd X) (le_refl (base B))

theorem ofSb_top_tensor (hd : 0 ≤ d) (A : FB C) (Y : Sb (win d B)) :
    ofSb (A := A ⊗ₒ B) (d := d) ((⊤ : Sb (win d A)).tensor Y) =
      (base A).tensor (ofSb Y) := by
  rw [ofSb_tensor hd (⊤ : Sb (win d A)) Y, ofSb_top]
  apply sup_eq_left.mpr
  simpa [tensor_move_right] using tensor_mono (le_refl (base A)) (le_ofSb hd Y)

end OAI.NumberTheory.Langlands.BL
