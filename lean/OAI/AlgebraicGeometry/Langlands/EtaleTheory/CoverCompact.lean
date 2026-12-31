module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve
public import Mathlib.FieldTheory.Perfect

/-! # Compactifying a finite étale cover of an open of P¹ (API) -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {S U Y : Space ℤ}

/-- `j : U ↪ P¹`, `g : Y → U`.
Extension finite over P¹, with source a family of smooth curves. -/
structure CoverCompact (j : U ⟶ Lyn S) (g : Y ⟶ U) where
  C : Space ℤ
  f : C ⟶ Lyn S
  i : Y ⟶ C
  sq : IsPullback i g f j
  finite : FiniteMap f
  curve : Curve (f ≫ Lyn.π S)

/-- Complement of a dense open, a finite étale scheme
(the perfect-field case). -/
structure EtaleBoundary {C : Space ℤ} (s : C ⟶ S) (i : Y ⟶ C) where
  dense : DenseRange (ptMap i)
  D : Space ℤ
  d : D ⟶ C
  closed : ClosedImm d
  etale : Etale (d ≫ s)
  finite : FiniteMap (d ≫ s)
  complement : (Set.range (ptMap i))ᶜ = Set.range (ptMap d)

/-- Complement of an open is a union of disjoint sections. -/
structure SplitBoundary {C : Space ℤ} (s : C ⟶ S) (i : Y ⟶ C) where
  n : ℕ
  d : Fin n → (S ⟶ C)
  over (k : Fin n) : d k ≫ s = 𝟙 S
  disjoint : Pairwise fun k l => Disjoint (Set.range (ptMap (d k))) (Set.range (ptMap (d l)))
  complement : (Set.range (ptMap i))ᶜ = ⋃ k, Set.range (ptMap (d k))

structure SplitCompact (j : U ⟶ Lyn S) (g : Y ⟶ U) extends CoverCompact j g where
  below : SplitBoundary (Lyn.π S) j
  above : SplitBoundary (f ≫ Lyn.π S) i

/-- Conclusion after base change by u. -/
def SplitAfter (j : U ⟶ Lyn S) (g : Y ⟶ U) {S' : Space ℤ} (u : S' ⟶ S) : Prop :=
  ∃ (U' : Space ℤ) (a : U' ⟶ U) (j' : U' ⟶ Lyn S'),
    IsPullback a j' j (Lyn.map u) ∧
    ∃ (Y' : Space ℤ) (b : Y' ⟶ Y) (g' : Y' ⟶ U'),
      IsPullback b g' g a ∧ Nonempty (SplitCompact j' g')

/-- Shrink, then finite surjective. -/
structure FiniteRefinement (S : Space ℤ) where
  S₀ : Space ℤ
  i : S₀ ⟶ S
  openImm : OpenImm i
  dense : DenseRange (ptMap i)
  B : Type
  [ring : CommRing B]
  [domain : IsDomain B]
  [noetherian : IsNoetherianRing B]
  v : spec B ⟶ S₀
  finite : FiniteMap v
  surj : Function.Surjective (ptMap v)

attribute [instance] FiniteRefinement.ring FiniteRefinement.domain FiniteRefinement.noetherian

class CoverCompactAPI : Prop where
  field {K : Type} [Field K] [PerfectField K] {U Y : Space ℤ}
    {j : U ⟶ Lyn (spec K)} (ho : OpenImm j) (hd : Nonempty U.Pt)
    {g : Y ⟶ U} (hf : FiniteMap g) (he : Etale g) :
    ∃ c : CoverCompact j g, Nonempty (EtaleBoundary (c.f ≫ Lyn.π _) c.i)
  relative {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] {U Y : Space ℤ}
    {j : U ⟶ Lyn (spec A)} (ho : OpenImm j) (hd : Nonempty U.Pt)
    {g : Y ⟶ U} (hf : FiniteMap g) (he : Etale g) :
    ∃ b : FiniteRefinement (spec A), SplitAfter j g (b.v ≫ b.i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
