module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.Order.KrullDimension

/-!
# Dimension of schemes

We use chains in the specialization preorder on points as the basic
notion of dimension. On schemes, this is also the Krull dimension of the
topological space via irreducible closed sets. It will recover the usual
transcendence degree formulas on schemes of finite type over a field and,
more generally, of finite expansion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k}

/-- Like `PrimeSpectrum`, order points with the more generic one smaller:
`x ≤ y` iff `x` specializes to `y`. -/
instance : Preorder X.Pt where
  le x y := x ⤳ y
  le_refl _ := specializes_refl _
  le_trans _ _ _ := Specializes.trans

lemma Space.Pt.le_iff {x y : X.Pt} : x ≤ y ↔ x ⤳ y := Iff.rfl

instance [T0Space X.Pt] : PartialOrder X.Pt where
  le_antisymm _ _ h h' := (Specializes.antisymm h h').eq

/-- Dimension: supremum of lengths of chains of strict specializations. -/
def dim (X : Space k) : WithBot ℕ∞ := Order.krullDim X.Pt

/-- Dimension of the closure of a point. -/
def dimCl (x : X.Pt) : ℕ∞ := Order.coheight x

/-- Pure dimension: all generic points have closures of dimension `n`.
Allows the empty scheme. -/
def PureDim (X : Space k) (n : ℕ) : Prop := ∀ x : X.Pt, IsMin x → dimCl x = n


/-- Dimension carried by a subset, computed by its points individually.
For arbitrary subsets, do *not* mistake this for the topological Krull
dimension as a subspace, nor the dimension of the closure. It is the
supremum of dimensions of point closures (in the ambient scheme). -/
def dimSet (s : Set X.Pt) : WithBot ℕ∞ := ⨆ x ∈ s, (dimCl x : WithBot ℕ∞)

end OAI.NumberTheory.Langlands.AG
