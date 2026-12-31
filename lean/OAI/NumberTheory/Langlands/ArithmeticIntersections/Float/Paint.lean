module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
public import OAI.ArithmeticGeometry.Langlands.DenomCat.Category
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Painting the denominator category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticGeometry.Langlands.DenomCat DC Render

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {r : Admits C}
  {X Y Z : DC r}

/-- Conditions on the starting wire system to extend to the denominator category. -/
structure Float {C : Ac.{0}} [Tensor C] (S : WireSys C) (r : Admits C) : Prop where
  mass {u} : r.good u → S.mass u = 1
  descend {u} : r.good u → ∀ {A : C} (p : S.pred (A ⊗ₒ u)),
    S.map (tSwapRight A u u).hom (S.ten.cyl u p) = S.ten.cyl u p →
    ∃ q, p = S.ten.cyl u q

namespace Float

def paint (i : IsoA X.den Y.den) : Mor X Y →+ Mor X.num Y.num where
  toFun f := (Picture.obtain_picture i f).choose
  map_zero' := (Picture.obtain_picture i _).choose_spec.unique (Picture.zero i)
  map_add' f g := (Picture.obtain_picture i _).choose_spec.unique
    ((Picture.obtain_picture i f).choose_spec.add (Picture.obtain_picture i g).choose_spec)

theorem spec (i : IsoA X.den Y.den) (f : Mor X Y) :
    Picture i f (paint i f) :=
  (Picture.obtain_picture i f).choose_spec

theorem depict (i : IsoA X.den Y.den) (f : Mor X Y) :
    X.num ◁ₐ i.hom ≫ₐ f.crossing = X.swap ≫ₐ paint i f ▷ₐ X.den := by
  rw [← (spec i f).source, ← Mor.seq_assoc]
  change (((tLeft _).iso i).hom ≫ₐ ((tLeft _).iso i).inv) ≫ₐ _ = _
  rw [IsoA.hom_inv, Mor.aid_seq]

private def AtD (X : DC r) (u : C) : Prop :=
  Nonempty (Easel (D := DC r) Obj.den u X)

private theorem right {u v} (hv : r.good v) : AtD X u → AtD X (u ⊗ₒ v) := by
  rintro ⟨⟨Y,a,b⟩⟩
  obtain ⟨Z,⟨i⟩,⟨j⟩⟩ := pad Y v hv
  exact ⟨⟨Z,a.trans i, j.trans (b.tensor (.refl _))⟩⟩

private theorem left {u v} (hu : r.good u) (h : AtD X v) : AtD X (u ⊗ₒ v) := by
  obtain ⟨⟨Y,a,b⟩⟩ := right hu h
  exact ⟨⟨Y,a,b.trans (tBraid v u)⟩⟩

private theorem pair (X Y : DC r) : ∃ u, r.good u ∧ AtD X u ∧ AtD Y u :=
  ⟨_, r.mul X.ok Y.ok,
   right Y.ok ⟨⟨_,.refl _,.refl _⟩⟩, left X.ok ⟨⟨_,.refl _,.refl _⟩⟩⟩

def frame (h : Float S r) : Render S (DC r) where
  num := Obj.num
  den := Obj.den
  mass X := h.mass X.ok
  descend X := h.descend X.ok
  cross := Arrow.crossing
  iso := cross_iso
  triangle := cross_tri
  pic := paint
  depicts := depict
  pic_aid X := (spec _ _).unique (Picture.id X)
  pic_seq i j f g := (spec _ _).unique ((spec i f).seq (spec j g))
  align X Y Z W := by
    obtain ⟨u,hu,x,y⟩ := pair X Y
    obtain ⟨v,hv,z,w⟩ := pair Z W
    exact ⟨_, right hv x, right hv y, left hu z, left hu w⟩

end Float
end OAI.NumberTheory.Langlands.ArithmeticIntersections
