module

public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Split projection after pullback
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K L : LabelKit} {G : Geo L} {F : KitFun K L} {A B C D : Lab K}

/-- A pair state in the pulled geometry as a pair state on repeated labels. -/
def repeated₂ (x : State (G.pull F) (A.prod B)) : State G ((F A).prod (F B)) :=
  push (F.mul A B).symm (repeated x)

@[simp]
lemma repeated₂_tens (x : State (G.pull F) A) (y : State (G.pull F) B) :
    repeated₂ (x ⊗ₑ y) = repeated x ⊗ₑ repeated y := by
  rw [repeated₂, repeated_tens, push_symm_push]

@[simp]
lemma dist_repeated₂ (x y : State (G.pull F) (A.prod B)) :
    dist (repeated₂ x) (repeated₂ y) = dist x y := by
  rw [repeated₂, repeated₂, dist_push, dist_repeated]

lemma IsSplit.repeated₂ {x : State (G.pull F) (A.prod B)} (hx : IsSplit x) :
    IsSplit (repeated₂ x) := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨_, _, repeated₂_tens a b⟩

lemma split_repeated₂ (x : State (G.pull F) (A.prod B)) :
    split (repeated₂ x) = (repeated (split x).1, repeated (split x).2) := by
  change split (repeated₂ x) = split x
  unfold split
  apply congrArg Classical.epsilon
  ext p
  simp only [← dist_repeated₂ x, repeated₂_tens]
  rfl

@[simp]
lemma repeated₂_splitProj (x : State (G.pull F) (A.prod B)) :
    repeated₂ (splitProj x) = splitProj (repeated₂ x) := by
  rw [splitProj, splitProj, split_repeated₂, repeated₂_tens]

lemma repeated₂_shuffle (x : State (G.pull F) (A.prod B)) (y : State (G.pull F) (C.prod D)) :
    repeated₂ (push (.shuffle ..) (x ⊗ₑ y)) =
      push ((F.mul A C).prod (F.mul B D))
        (push (.shuffle ..) (repeated₂ x ⊗ₑ repeated₂ y)) := by
  rw [repeated₂, repeated_push, repeated_tens, repeated₂, repeated₂, ← push_prod]
  simp only [← push_trans]
  congr 1
  apply Gate.ext
  intro z
  apply Prod.ext <;> exact F.read_ext fun _ => by simp

instance Split.pull [Split G] : Split (G.pull F) where
  grouped x y := by
    have h := split_repeated₂ (push (.shuffle ..) (x ⊗ₑ y))
    rw [repeated₂_shuffle, split_push_prod, Split.grouped, split_repeated₂, split_repeated₂] at h
    exact h.symm

end OAI.NumberTheory.Langlands.EN
