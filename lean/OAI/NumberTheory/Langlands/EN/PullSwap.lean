module

public import OAI.NumberTheory.Langlands.EN.PullSplit
public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Swap splitting pulls back -/

public section
namespace OAI.NumberTheory.Langlands.EN

open Lab
variable {K L : LabelKit} {G : Geo L} {F : KitFun K L} {A B : Lab K}

theorem dist_swapFirst_pull (x : State (G.pull F) (A.prod B)) :
    dist (x ⊗ₑ x) (push (swapFirst A B) (x ⊗ₑ x)) =
      dist (repeated₂ x ⊗ₑ repeated₂ x) (push (swapFirst _ _) (repeated₂ x ⊗ₑ repeated₂ x)) := by
  rw [← dist_repeated₂, repeated₂_tens,
    ← dist_push ((F.mul A B).symm.prod (F.mul A B).symm), push_prod]
  unfold repeated₂
  rw [repeated_push, repeated_tens, ← push_prod]
  simp only [← push_trans]
  congr 2
  apply Gate.ext
  intro z
  apply Prod.ext <;> apply Prod.ext <;> exact F.read_ext fun _ => by simp

theorem SwapSplit.pull (h : SwapSplit G) (F : KitFun K L) : SwapSplit (G.pull F) := by
  intro A B x hx
  rw [eq_comm, ← dist_eq_zero, dist_swapFirst_pull, dist_eq_zero] at hx
  obtain ⟨y,z,he⟩ := h _ hx.symm
  refine ⟨y,z,?_⟩
  erw [← dist_eq_zero, ← dist_repeated₂, repeated₂_tens, dist_eq_zero]
  exact he

end OAI.NumberTheory.Langlands.EN
