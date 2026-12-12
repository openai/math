module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Indices for internal and external linear algebra
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix

instance : Nonempty FI := ⟨FI.of Unit⟩

variable [M : World]

/-- An internal finite index (bundle with internal Fintype and DecidableEq). -/
abbrev Ix := ★ FI

/-- External type of coordinate indices. -/
abbrev Ix.E (i : Ix) : Type := ★(i.α)

instance (i : Ix) : DecidableEq i.E := Classical.typeDecidableEq _
instance (i : Ix) [Finite i.E] : Fintype i.E := Fintype.ofFinite _

/-- Frame an external index by identifying it with the externalization of
an internal index. -/
class FrameIx (I : Type) where
  ix : Ix
  equiv : I ≃ ix.E

abbrev ixOf (I : Type) [FrameIx I] : Ix := FrameIx.ix I
abbrev toIx (I : Type) [FrameIx I] : I ≃ (ixOf I).E := FrameIx.equiv

instance (i : Ix) : FrameIx i.E := ⟨i, .refl _⟩

abbrev Ix.card (i : Ix) : ★ ℕ := ☆(Fintype.card i.α)
abbrev Ix.empty : Ix := ☆(FI.of Empty)
abbrev Ix.unit : Ix := ☆(FI.of Unit)
abbrev Ix.prod (i j : Ix) : Ix := ☆(FI.of (i.α × j.α))
abbrev Ix.sum (i j : Ix) : Ix := ☆(FI.of (i.α ⊕ j.α))
abbrev Ix.number (n : ★ ℕ) : Ix := ☆(FI.of (Fin n))

variable [Arith M]

abbrev Ix.fin (n : ℕ) : Ix := Ix.number n
/-- Value of a coordinate of a numeric index. -/
abbrev Ix.value {n : ★ ℕ} (x : (Ix.number n).E) : ★ ℕ := ☆(x.val)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

class IndexWorld (M : World) [Arith M] : Prop where
  finite (i : Ix) (n : ℕ) : i.card ≤ n → Finite i.E
  card (i : Ix) [Finite i.E] : (Fintype.card i.E : ★ ℕ) = i.card
  isEmpty : IsEmpty Ix.empty.E
  hasUnit : Nonempty (Unit ≃ Ix.unit.E)
  hasProd (i j : Ix) :
    ∃ e : i.E × j.E ≃ (i.prod j).E,
      ∀ x y, ☆(⬡(e (x,y)) = (x,y))
  hasSum (i j : Ix) :
    ∃ e : i.E ⊕ j.E ≃ (i.sum j).E,
      (∀ x, ☆(⬡(e (.inl x)) = Sum.inl x)) ∧
      ∀ y, ☆(⬡(e (.inr y)) = Sum.inr y)
  hasFin (n : ℕ) :
    ∃ e : Fin n ≃ (Ix.fin n).E,
      ∀ x, Ix.value (e x) = x.val

variable [M : World] [Arith M] [IndexWorld M]

instance : IsEmpty Ix.empty.E := IndexWorld.isEmpty
instance : FrameIx Empty := ⟨Ix.empty, Equiv.equivOfIsEmpty _ _⟩
instance : FrameIx Unit := ⟨Ix.unit, IndexWorld.hasUnit.some⟩

def Ix.pairEquiv (i j : Ix) : i.E × j.E ≃ (i.prod j).E :=
  (IndexWorld.hasProd i j).choose

def Ix.sumEquiv (i j : Ix) : i.E ⊕ j.E ≃ (i.sum j).E :=
  (IndexWorld.hasSum i j).choose

variable (I J : Type) [FrameIx I] [FrameIx J]

instance : FrameIx (I × J) :=
  ⟨(ixOf I).prod (ixOf J),
    ((toIx I).prodCongr (toIx J)).trans (Ix.pairEquiv _ _)⟩

instance : FrameIx (I ⊕ J) :=
  ⟨(ixOf I).sum (ixOf J),
    ((toIx I).sumCongr (toIx J)).trans (Ix.sumEquiv _ _)⟩

instance (n : ℕ) : FrameIx (Fin n) := ⟨Ix.fin n, (IndexWorld.hasFin n).choose⟩

lemma toIx_prod (x : I) (y : J) :
    ☆(⬡(toIx (I × J) (x,y)) = (⬡(toIx I x), ⬡(toIx J y))) :=
  (IndexWorld.hasProd (ixOf I) (ixOf J)).choose_spec (toIx I x) (toIx J y)

lemma toIx_inl (x : I) :
    ☆(⬡(toIx (I ⊕ J) (.inl x)) = Sum.inl ⬡(toIx I x)) :=
  (IndexWorld.hasSum (ixOf I) (ixOf J)).choose_spec.1 (toIx I x)

lemma toIx_inr (y : J) :
    ☆(⬡(toIx (I ⊕ J) (.inr y)) = Sum.inr ⬡(toIx J y)) :=
  (IndexWorld.hasSum (ixOf I) (ixOf J)).choose_spec.2 (toIx J y)

lemma toIx_fin {n : ℕ} (x : Fin n) :
    Ix.value (toIx (Fin n) x) = x.val :=
  (IndexWorld.hasFin n).choose_spec x

omit [Arith M] [IndexWorld M] in
lemma ixOf_finite [Finite I] : Finite (ixOf I).E :=
  Finite.of_equiv _ (toIx I)

instance : Finite Ix.unit.E := ixOf_finite Unit
instance (i j : Ix) [Finite i.E] [Finite j.E] : Finite (i.prod j).E :=
  ixOf_finite (i.E × j.E)
instance (i j : Ix) [Finite i.E] [Finite j.E] : Finite (i.sum j).E :=
  ixOf_finite (i.E ⊕ j.E)
instance (n : ℕ) : Finite (Ix.fin n).E :=
  ixOf_finite (Fin n)

lemma ixOf_card [Fintype I] : (Fintype.card I : ★ ℕ) = (ixOf I).card := by
  have := ixOf_finite I
  rw [Fintype.card_congr (toIx I)]
  exact IndexWorld.card _

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
