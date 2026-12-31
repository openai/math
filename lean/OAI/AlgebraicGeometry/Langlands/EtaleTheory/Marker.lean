module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.NumberTheory.Langlands.AG.LinePic

/-! # Marking point in an open of P¹ (API) -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

/-- A closed point in U of degree prime to ℓ, trivializing a power
of O(1) on the complement. -/
structure Marker {K : Type} [Field K] (U : Set (Lyn (spec K)).Pt) (ℓ : ℕ) where
  E : Type
  [field : Field E]
  [algebra : Algebra K E]
  [ext : Module.Finite K E]
  x : spec E ⟶ Lyn (spec K)
  over : x ≫ Lyn.π _ = sp (algebraMap K E)
  closed : ClosedImm x
  range : Set.range (ptMap x) ⊆ U
  etale : Etale (x ≫ Lyn.π _)
  finite : FiniteMap (x ≫ Lyn.π _)
  coprime : ℓ.Coprime (Module.finrank K E)
  off {V : Space ℤ} (i : V ⟶ Lyn (spec K))
    (h : Disjoint (Set.range (ptMap x)) (Set.range (ptMap i))) :
    Pic.pull i (Module.finrank K E • (Lyn.O1 (spec K)).cls) = 0

attribute [instance] Marker.field Marker.algebra Marker.ext

class MarkerAPI : Prop where
  marker {K : Type} [Field K] [Finite K] {U : Set (Lyn (spec K)).Pt} (h : IsOpen U) (h' : U.Nonempty)
    {ℓ : ℕ} (hp : ℓ.Prime) :
    Nonempty (Marker U ℓ)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
