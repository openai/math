module

public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Composition of universal equivalences
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [BMLaws C] [HasPullbacks C]
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma BEquiv.comp (hf : BEquiv f) (hg : BEquiv g) : BEquiv (f ≫ g) where
  proper := hf.proper.comp hg.proper
  bijective := by
    intro T U _ u w r s
    obtain ⟨V,v,p,t⟩ := obtain_pb g u
    obtain ⟨q,l,rfl⟩ := split_pb s t
    have := hg.proper.rep t
    have := hf.proper.rep l
    have : ⇑(push (q ≫ p)) = push p ∘ push q :=
      funext (push_comp (hf.proper.base l) (hg.proper.base t))
    rw [this]
    exact (hg.bijective t).comp (hf.bijective l)
  reflect := by
    intro T U _ u w r s i x hx
    obtain ⟨V,v,p,t⟩ := obtain_pb g u
    obtain ⟨q,l,rfl⟩ := split_pb s t
    have := hg.proper.rep t
    have := hf.proper.rep l
    rw [push_comp (hf.proper.base l) (hg.proper.base t)] at hx
    exact hf.reflect l (hg.reflect t hx)

end OAI.NumberTheory.Langlands.AG
