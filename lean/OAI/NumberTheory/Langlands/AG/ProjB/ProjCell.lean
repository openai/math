module

public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ProjB.Cell

/-!
# Smoothness of cell projections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [GrassChowAPI k] [FlatBasic k]

namespace ProjB

lemma Cell.bsmooth {X W : Space k} {n : ℕ} {g : W ⟶ X} (h : Cell g n) :
    BSmooth g n := by
  obtain ⟨_,he,_,_,_,_,hj,_,rfl⟩ := h
  simpa using hj.bsmooth.comp (grass_smooth he 1)

variable [CellAPI]

lemma totalChowAPI : TotalChowAPI k where
  smooth he := (cell_totalProj he).bsmooth

lemma smooth_totalMap {X : Space k} {E F : QC X} {n m : ℕ} {q : E ⟶ F}
    (he : E.HasRank n) (hf : F.HasRank m) (hq : Surjective q) :
    BSmooth (totalMap q) (n-m) :=
  (cell_totalMap he hf hq).bsmooth

end ProjB
end OAI.NumberTheory.Langlands.AG
