module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic

/-! # Relative projective space -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

open QC

/-- Twisting line bundle. -/
abbrev ProjB.O1 (M : QC X) : Line (ProjB M) :=
  ⟨Grass.Q M 1, Grass.hasRank_Q M 1⟩

/-- Relative projective space, with coordinates indexed by `ι`. -/
abbrev ProjSpace (X : Space k) (ι : Type) : Space k :=
  ProjB (free X ι)

namespace ProjSpace

abbrev π (X : Space k) (ι : Type) : ProjSpace X ι ⟶ X :=
  Grass.π (free X ι) 1

abbrev O1 (X : Space k) (ι : Type) : Line (ProjSpace X ι) :=
  ProjB.O1 (free X ι)

/-- Coordinate section. -/
def coord (X : Space k) (i : ι) : (O1 X ι).sheaf.Sec :=
  Sec.map (Grass.q (free X ι) 1) (freeGen _ i)

lemma freeLift_coord :
    freeLift (coord X : ι → _) = Grass.q (free X ι) 1 :=
  freeLift_map_gen (Grass.q (free X ι) 1)

lemma eval_coord (x : ProjSpace X ι A) (i : ι) :
    (coord X i).eval x = (Grass.q (free X ι) 1).app x (Finsupp.single i 1) := rfl

end ProjSpace
end OAI.NumberTheory.Langlands.AG
