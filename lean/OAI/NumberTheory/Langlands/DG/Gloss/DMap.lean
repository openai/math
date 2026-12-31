module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.DGCat.Equiv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open CategoryTheory Limits

theorem dmap_equivalence {A B : DGCat.{0}} [Stable A] [Stable B]
    (f : A ⟶ B) [IsIso f] :
    f.h.IsEquivalence ∧ f.rep.QFF :=
  ⟨inferInstance, by
    have : f.rep.h.IsEquivalence := inferInstanceAs f.h.IsEquivalence
    exact f.rep.qff⟩

end Gloss
end OAI.NumberTheory.Langlands.DG
