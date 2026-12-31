module

public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.DisplayEtale
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.Represent

/-!
# Geometric realization via descent
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG

variable [Concrete] [FpqcLocal (k := ℤ) (fun f => FiniteMap f ∧ Etale f)]

theorem carouselTheory : CarouselTheory where
  cover h := by
    intro _ _ _ C
    obtain ⟨D⟩ := (C.tickets h).represent
    exact ⟨⟨D,D.finite_etale.1,D.finite_etale.2⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
