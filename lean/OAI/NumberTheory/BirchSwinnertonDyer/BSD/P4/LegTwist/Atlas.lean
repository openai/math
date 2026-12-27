module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat

variable {I J P S L : Type*} {W : Type}
  [AddCommGroup P] [PartialOrder P] [Apart P]
  [AddCommGroup W] [PartialOrder W] [Mass P W]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup L] [PartialOrder L]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L]

theorem inflateTMap_rays (A : Atlas P) (r : P) (e : I ↪ J) :
    (inflateTMap r e).Rays (rays (A.rays I S) L) (rays (A.rays J S) L) := by
  intro i x y
  have h (p : P) :
      (plain (S := S) (L := L) (Twist.unary i p)).extend e = plain (Twist.unary (e i) p) := by
    refine LegTwist.ext (by simp) (map_zero (piExtend (L := L) e))
  exact ⟨e i, x, y, Subtype.ext (h (A.ray false x)), Subtype.ext (h (A.ray true y))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
