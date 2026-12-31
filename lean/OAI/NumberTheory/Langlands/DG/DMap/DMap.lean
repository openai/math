module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.Price.MapBounded

/-! # Price transport along dg functors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.DMap

open CategoryTheory

variable {A B : DGCat.{0}} [Stable A] [Stable B]

/-- Display up to strictly positive scale. -/
structure Shows (F : A ⟶ B) (P : Price A.triCat) (Q : Price B.triCat) (r : ℝ) : Prop where
  pos : 0 < r
  charge (X) : Q.Z (F.obj X) = r * P.Z X
  high ⦃p X⦄ : P.High p X → Q.High p (F.obj X)
  low ⦃p X⦄ : P.Low p X → Q.Low p (F.obj X)

/-- Bounded functor: phases translated and masses multiplied with a single additive cost parameter. -/
structure Toll (F : A ⟶ B) (P : Price A.triCat) (Q : Price B.triCat) (d : ℝ) : Prop where
  sends : P.Sends Q F.h d
  mass (X) : Q.mass (F.obj X) ≤ Real.exp d * P.mass X

end OAI.NumberTheory.Langlands.DG.DMap
