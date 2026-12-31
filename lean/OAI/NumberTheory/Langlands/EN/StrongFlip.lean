module

public import OAI.NumberTheory.Langlands.EN.Flips.Flip
public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.EN.SwapDefs

/-!
# Quantitative flipping and swap splitting

These strengthen `Replicates` resp. `SwapSplit` and are well-behaved under
ultralimits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {V : Type}

/-- Compatible flips throughout the world, fixing everything on whole
registers, detecting splitting with a quantitative bound. `top` filter
means "eventually" = "everywhere". -/
def StrongFlip (W : World K V) : Prop :=
  ∃ (ι : Type) (m : ι → Motions W), Nonempty ι ∧
    (∀ i, Preserves W (m i)) ∧
    (∀ p, Flips ⊤ (fun i => m i p)) ∧
    (∀ i p {A} (x : State (W.geo p) A), (m i p).whole x = x) ∧
    (∀ p {A B : Lab K} (x : State (W.geo p) (A.prod B)),
      ∃ i y z, dist x (y ⊗ₑ z) ≤ 3 * dist x ((m i p).left x))

def StrongSwap (G : Geo K) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)),
    ∃ y z, dist x (y ⊗ₑ z) ≤ dist (x ⊗ₑ x) (push (swapFirst A B) (x ⊗ₑ x))

theorem StrongSwap.swapSplit {G : Geo K} (h : StrongSwap G) : SwapSplit G := by
  intro A B x hx
  obtain ⟨y, z, hy⟩ := h x
  rw [hx, dist_self, dist_le_zero] at hy
  exact ⟨y, z, hy⟩

end OAI.NumberTheory.Langlands.EN
