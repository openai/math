module

public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Swap test

Quantitative criterion to recognize close-to-split states.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

/-- Distance to split controlled by displacement under swapping the
first register between two independent copies. -/
def SwapBound {K : LabelKit} (G : Geo K) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B))
    (e : Gate ((A.prod B).prod (A.prod B)) ((A.prod B).prod (A.prod B))),
    (∀ z, e z = ((z.2.1, z.1.2), z.1.1, z.2.2)) →
    dist (splitProj x) x ≤ 2 * dist (push e (x ⊗ₑ x)) (x ⊗ₑ x)

variable {K : LabelKit} {G : Geo K}

lemma swapBound_iff : SwapBound G ↔
    ∀ {A B : Lab K} (x : State G (A.prod B)),
      dist (splitProj x) x ≤ 2 * dist (push (swapFirst A B) (x ⊗ₑ x)) (x ⊗ₑ x) := by
  constructor
  · intro h A B x
    exact h x _ (fun _ => rfl)
  · intro h A B x e he
    have : e = swapFirst A B := Gate.ext he
    rw [this]
    exact h x

lemma SwapBound.swapSplit (h : SwapBound G) : SwapSplit G := by
  intro A B x hx
  have hd := swapBound_iff.mp h x
  rw [hx, dist_self, mul_zero] at hd
  exact ⟨_, _, (dist_le_zero.mp hd).symm⟩

end OAI.NumberTheory.Langlands.EN
