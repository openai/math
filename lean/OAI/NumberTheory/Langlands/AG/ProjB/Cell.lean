module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Cells in projective bundles

Open complement of the "hyperplane at infinity" defined by a nowhere-zero
(possibly twisted) vector in the bundle. Geometrically, an affine bundle.
Compactification API for total spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X W : Space k} {E : QC X} {n : ℕ}

namespace ProjB

/-- Tautological section from a vector in the base bundle twisted by a line. -/
def twisted (L : Line X) (s : (E.tensor L.sheaf).Sec) :
    ((Grass.Q E 1).tensor (L.pull (Grass.π E 1)).sheaf).Sec :=
  (s.pull (Grass.π E 1)).map (tensorHom (Grass.q E 1) (𝟙 _))

/-- A cell of relative dimension `n`. -/
def Cell (g : W ⟶ X) (n : ℕ) : Prop :=
  ∃ E : QC X, E.HasRank (n+1) ∧ ∃ (L : Line X) (s : (E.tensor L.sheaf).Sec),
    s.nonvanishing = Set.univ ∧ ∃ j : W ⟶ ProjB E, OpenImm j ∧
      Set.range (ptMap j) = (twisted L s).nonvanishing ∧
      j ≫ Grass.π E 1 = g

/-- Cell from an untwisted section. -/
lemma cell_of_section (he : E.HasRank (n+1)) {s : E.Sec} (hs : s.nonvanishing = Set.univ)
    {j : W ⟶ ProjB E} (hj : OpenImm j)
    (hr : Set.range (ptMap j) = ((s.pull (Grass.π E 1)).map (Grass.q E 1)).nonvanishing) :
    Cell (j ≫ Grass.π E 1) n := by
  let t := s.map (tensorRid E).inv
  refine ⟨E,he,Line.one X,t,
    (s.nonvanishing_map_iso (tensorRid E).symm).trans hs,j,hj,hr.trans ?_,rfl⟩
  have : twisted (Line.one X) t =
      ((s.pull (Grass.π E 1)).map (Grass.q E 1)).map (tensorRid _).inv := rfl
  rw [this]
  exact (QC.Sec.nonvanishing_map_iso _ (tensorRid _).symm).symm

/-- Compactification input. -/
class CellAPI : Prop where
  cell_totalProj {k : Type} [CommRing k] {X : Space k}
      {E : QC X} {n : ℕ} (he : E.HasRank n) : Cell E.totalProj n
  cell_totalMap {k : Type} [CommRing k] {X : Space k}
      {E F : QC X} {n m : ℕ} {q : E ⟶ F}
      (he : E.HasRank n) (hf : F.HasRank m) (hq : Surjective q) :
    Cell (totalMap q) (n-m)

export CellAPI (cell_totalProj cell_totalMap)

end ProjB
end OAI.NumberTheory.Langlands.AG
