module
public import OAI.NumberTheory.HeckeWeil.G.Web

/-!
# Approximate splitting by a swap
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-- In two copies of `AB`, exchange the `B` registers. -/
def Frame.swapRight (F : Frame) (A B : F) :
    ((A ▣ B) ▣ A ▣ B) ⟶ᵍ ((A ▣ B) ▣ A ▣ B) :=
  F.shuffle _ _ _ _ ≫ᵍ F.id _ ⊠ᵍ F.swap _ _ ≫ᵍ F.shuffle _ _ _ _

@[simp] lemma Frame.eval_swapRight (F : Frame) (A B : F) (ω a b c d) :
    F.eval (F.swapRight A B) ω (F.pack (F.pack (a, b), F.pack (c, d))) =
    F.pack (F.pack (a, d), F.pack (c, b)) := by
  simp [Frame.swapRight]

variable {F : Frame} {W : Web F} {A B : F}

/-- Displacement swapping the `B` parts of two copies. -/
def swapDefect (x : W (A ▣ B)) : ℝ :=
  dist (x ⊗ᵍ x) (F.swapRight A B ▷ᵍ (x ⊗ᵍ x))

/-- Quantitative splitting property. -/
def Factor (W : Web F) : Prop :=
  ∀ {A B : F} (x : W (A ▣ B)), Center x →
    ∃ a : W A, ∃ b : W B, Center a ∧ Center b ∧
      dist x (a ⊗ᵍ b) ≤ swapDefect x

end OAI.NumberTheory.HeckeWeil.G
