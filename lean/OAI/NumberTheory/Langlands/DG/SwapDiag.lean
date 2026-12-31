module

public import OAI.NumberTheory.Langlands.DG.Swap
public import OAI.NumberTheory.Langlands.DG.CurryNat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Transpose the variables of a diagram. -/

section
variable (K L : Shape) (D : DGCat)
open Strict

@[instance_reducible]
def swapDiag : Strict (K ⤇ L ⤇ D) (L ⤇ K ⤇ D) :=
  (curry L K D).comp (((L.swap K).pull D).comp (uncurry K L D))

theorem vert_swap (j : L.Obj) :
    (vert (K ⤇ D) j).comp (swapDiag K L D) = (vert D j).post K := by
  rw [swapDiag, ← comp_assoc, vert_curry, ← comp_assoc,
    ← Shape.Hom.comp_pull, Shape.swap_inr, inl_uncurry]

theorem post_vert_swap (i : K.Obj) :
    ((vert D i).post L).comp (swapDiag K L D) = vert (L ⤇ D) i := by
  rw [swapDiag, ← comp_assoc, post_vert_curry, ← comp_assoc,
    ← Shape.Hom.comp_pull, Shape.swap_inl, inr_uncurry]

theorem uncurry_swap :
    (uncurry L K D).comp (swapDiag K L D) = ((L.swap K).pull D).comp (uncurry K L D) := by
  rw [swapDiag, ← comp_assoc, uncurry_curry, id_comp]

theorem swapDiag_swapDiag : (swapDiag L K D).comp (swapDiag K L D) = .id _ := by
  apply uncurry_cancel
  rw [← comp_assoc,uncurry_swap,comp_assoc,uncurry_swap,← comp_assoc,
    ← Shape.Hom.comp_pull,Shape.swap_swap,Shape.Hom.id_pull,id_comp,comp_id]

theorem swap_post {C : DGCat} (F : Strict C D) :
    (swapDiag K L D).comp ((F.post L).post K) =
      ((F.post K).post L).comp (swapDiag K L C) := by
  apply uncurry_cancel
  rw [← comp_assoc,uncurry_swap,comp_assoc,uncurry_post,← comp_assoc,← post_pull]
  conv => rhs; rw [← comp_assoc, uncurry_post,comp_assoc,uncurry_swap]
  rw [comp_assoc]

variable {K}
theorem swap_pull_left {K'} (r : K.Hom K') :
    (swapDiag K L D).comp (r.pull (L ⤇ D)) =
      ((r.pull D).post L).comp (swapDiag K' L D) := by
  apply uncurry_cancel
  rw [← comp_assoc,uncurry_swap,comp_assoc,uncurry_pull_left,← comp_assoc,
    ← Shape.Hom.comp_pull]
  conv =>
    rhs
    rw [← comp_assoc,uncurry_pull_right,comp_assoc,uncurry_swap,← comp_assoc,
      ← Shape.Hom.comp_pull,Shape.swap_tensor]

variable (K) {L}
theorem swap_pull_right {L'} (s : L.Hom L') :
    (swapDiag K L D).comp ((s.pull D).post K) =
      (s.pull (K ⤇ D)).comp (swapDiag K L' D) := by
  apply uncurry_cancel
  rw [← comp_assoc,uncurry_swap,comp_assoc,uncurry_pull_right,← comp_assoc,
    ← Shape.Hom.comp_pull]
  conv =>
    rhs
    rw [← comp_assoc,uncurry_pull_left,comp_assoc,uncurry_swap,← comp_assoc,
      ← Shape.Hom.comp_pull,Shape.swap_tensor]

end
end OAI.NumberTheory.Langlands.DG
