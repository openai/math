module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Values
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ValuesProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure

/-!
# Unconditional Carousel separator
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

lemma carouselClosed : CarouselTheory := by
  have := concrete
  exact carouselTheory

lemma valuesClosed : ValuesAPI := by
  have := concrete
  have := carouselClosed
  exact valuesAPI

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
