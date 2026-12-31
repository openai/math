module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.Lyn.Pole
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.ImIdeal
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Curves finite over the projective line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S C : Space ℤ}

/-- A family of smooth proper curves, admitting a finite map to P¹.
No connectedness or nonemptiness requirement. -/
structure Curve (f : C ⟶ S) : Prop where
  smooth : Smooth f
  fibers : FibersPureDim f 1
  proper : Proper f
  cover : ∃ g : C ⟶ Lyn S, g ≫ Lyn.π S = f ∧ FiniteMap g

/-- Divisor class (totalized; intended for effective Cartier divisors).
For `x` a section of a family of curves, this is `O(x)`. -/
def ofDivisor (x : S ⟶ C) : Pic C := (imIdeal x).pic

class CurveAPI : Prop where
  lyn (S : Space ℤ) : Curve (Lyn.π S)
  base {S T C D : Space ℤ} {f : C ⟶ S} {g : D ⟶ T} {i : D ⟶ C} {u : T ⟶ S}
    (h : Curve f) (sq : IsPullback i g f u) :
    Curve g
  component {S C D : Space ℤ} {f : C ⟶ S} {i : D ⟶ C}
    (h : Curve f) (ho : OpenImm i) (hc : ClosedImm i) :
    Curve (i ≫ f)
  cartier {S C : Space ℤ} [IsScheme S] {f : C ⟶ S} (h : Curve f)
    {x : S ⟶ C} (hx : x ≫ f = 𝟙 S) :
    (imIdeal x).Cartier
  off {S C : Space ℤ} [IsScheme S] {f : C ⟶ S} (h : Curve f)
    {x : S ⟶ C} (hx : x ≫ f = 𝟙 S)
    {D : Space ℤ} (i : D ⟶ C)
    (hd : Disjoint (Set.range (ptMap x)) (Set.range (ptMap i))) :
    Pic.pull i (ofDivisor x) = 0
  pull {S T C D : Space ℤ} [IsScheme S] [IsScheme T] {f : C ⟶ S} {g : D ⟶ T}
    (h : Curve f) {x : S ⟶ C} (hx : x ≫ f = 𝟙 S)
    (hg : Curve g) {y : T ⟶ D} (hy : y ≫ g = 𝟙 T)
    {i : D ⟶ C} {u : T ⟶ S} (sq : IsPullback u y x i) :
    Pic.pull i (ofDivisor x) = ofDivisor y
  pole (S : Space ℤ) [IsScheme S] (i : Fin 2) :
    ofDivisor (Lyn.pole S i) = (Lyn.O1 S).cls
  lyn_field {K : Type} [Field K] {x : spec K ⟶ Lyn (spec K)}
    (hx : x ≫ Lyn.π _ = 𝟙 _) :
    ofDivisor x = (Lyn.O1 (spec K)).cls
  order {K : Type} [Field K] [IsAlgClosed K] {C : Space ℤ}
    {f : C ⟶ spec K} (h : Curve f) (hc : ConnectedSpace C.Pt)
    {x : spec K ⟶ C} (hx : x ≫ f = 𝟙 _)
    {n a : ℕ} [NeZero n] {m : Pic C} (hm : a • ofDivisor x = n • m) :
    n ∣ a

namespace Curve
export CurveAPI (lyn base component cartier off pull pole lyn_field order)

variable [CurveAPI]

lemma pull_base {S T C D : Space ℤ} [IsScheme S] [IsScheme T]
    {f : C ⟶ S} {g : D ⟶ T} (h : Curve f)
    {i : D ⟶ C} {u : T ⟶ S} (sq : IsPullback i g f u)
    {x : S ⟶ C} (hx : x ≫ f = 𝟙 S)
    {y : T ⟶ D} (hy : y ≫ g = 𝟙 T)
    (w : y ≫ i = u ≫ x) :
    Pic.pull i (ofDivisor x) = ofDivisor y := by
  refine h.pull hx (h.base sq) hy (.of_bot ?_ w.symm sq)
  rw [hx, hy]
  exact .of_vert_isIso ⟨rfl⟩

lemma snd {T : Space ℤ} {f : C ⟶ S} (h : Curve f) (u : T ⟶ S) :
    Curve (pb.snd f u) :=
  h.base (pb.isPullback ..)

lemma fst {T : Space ℤ} {f : C ⟶ S} (h : Curve f) (u : T ⟶ S) :
    Curve (pb.fst u f) :=
  h.base (pb.isPullback ..).flip

/-- Restricting O(Δ) along (x, id). -/
lemma slice [IsScheme S] [IsScheme C]
    {f : C ⟶ S} (h : Curve f)
    {x : S ⟶ C} (hx : x ≫ f = 𝟙 S)
    {i : C ⟶ pb f f} (h₁ : i ≫ pb.fst _ _ = f ≫ x) (h₂ : i ≫ pb.snd _ _ = 𝟙 _) :
    Pic.pull i (ofDivisor (diagonal f)) = ofDivisor x := by
  have sq : IsPullback i f (pb.fst _ _) x := by
    refine .of_right ?_ h₁ (pb.isPullback ..).flip
    rw [h₂, hx]
    exact .of_horiz_isIso ⟨rfl⟩
  apply (h.fst f).pull_base sq rfl hx
  apply pb.hom_ext
  · rw [Category.assoc, h₁, ← Category.assoc, hx]
    rfl
  · rw [Category.assoc, h₂]
    rfl

end Curve
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
