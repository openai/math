module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-! # Properties of the projective line -/

public section

namespace OAI.NumberTheory.Langlands.AG.Lyn

open QC

variable [Grass.API] {k : Type} [CommRing k] (X : Space k)

lemma fibers : FibersPureDim (π X) 1 :=
  Grass.fibersPureDim_π (free_fin_hasRank X 2) 1

lemma smooth : Smooth (π X) :=
  Grass.smooth_π (free_fin_hasRank X 2).isBundle 1

lemma proper : Proper (π X) :=
  Grass.proper_π (M := free X (Fin 2))
    (fun _ x => ((free_fin_hasRank X 2).isBundle x).finite) 1

end OAI.NumberTheory.Langlands.AG.Lyn
