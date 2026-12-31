module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.ThinBare

/-!
# Two patches
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch

open Langlands

variable (t : Param X) (f : U ⟶ X)

lemma in_locus (x : X A) : (∀ p, point x p ∈ locus t) ↔ IsUnit (t.val x) := by
  simp only [point_locus]
  constructor
  · intro h
    by_contra d
    obtain ⟨m,hm,e⟩ := Ideal.exists_le_maximal (Ideal.span {t.val x})
      (mt Ideal.span_singleton_eq_top.mp d)
    exact h ⟨m, hm.isPrime⟩ (e (Ideal.subset_span (mem_singleton _)))
  · intro h p e
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ e h)

abbrev left := X.onSet (locus t)

def Patch (_f : U ⟶ X) : Bool → Space k
  | true => U
  | false => (left t).space

def side : ∀ i, Patch t f i ⟶ X
  | true => f
  | false => (left t).ι

def Both := FpqcJoint (side t f)

def leftPoint (x : X A) (hx : IsUnit (t.val x)) : Patch t f false A :=
  ⟨x,(in_locus _ _).mpr hx⟩

def UnitAt {i} (x : Patch t f i A) : Prop :=
  IsUnit (t.val ((side t f i).app x))

variable {t f} {i j : Bool}

lemma unit_left (x : Patch t f false A) : UnitAt t f x :=
  (in_locus _ _).mp x.property

lemma UnitAt.tr {x : Patch t f i A} {y : Patch t f j A}
    (h : UnitAt t f x) (e : (side t f i).app x = (side t f j).app y) :
    UnitAt t f y := by unfold UnitAt; rw [← e]; exact h

lemma true_of {x : Patch t f i A} (h : ¬ UnitAt t f x) : i = true := by
  cases i
  · exact (h (unit_left _)).elim
  rfl

lemma UnitAt.map {x : Patch t f i A} (h : UnitAt t f x) (φ : A ⟶ B) :
    UnitAt t f ((Patch t f i).map φ x) := by
  unfold UnitAt
  rw [Hom.naturality, ← t.map]
  exact IsUnit.map φ.hom h

def leftMap (t : Param X) (q : Y ⟶ X) :
    (left (t.over q)).space ⟶ (left t).space where
  app y := ⟨q.app y.val,(in_locus _ _).mpr ((in_locus (t.over q) y.val).mp y.property)⟩
  naturality φ _ := Subtype.ext (q.naturality φ _)

lemma left_sq (t : Param X) (q : Y ⟶ X) :
    IsPullback (leftMap t q) (left _).ι (left t).ι q :=
  isPullback_of_app rfl (fun _ _ _ _ e => Subtype.ext e)
    (fun _ x y e => ⟨⟨y,(in_locus _ _).mpr (by
      change IsUnit (t.val (q.app y))
      rw [← e]
      exact (in_locus _ _).mp x.property)⟩,Subtype.ext e.symm,rfl⟩)

lemma Both.base (h : Both t f) {a : Z ⟶ U} {g : Z ⟶ Y} {q : Y ⟶ X}
    (sq : IsPullback a g f q) : Both (t.over q) g := by
  let b : ∀ i, Patch (t.over q) g i ⟶ Patch t f i
    | true => a
    | false => leftMap t q
  apply FpqcJoint.base h (g := q) (a := b)
  rintro (_ | _)
  · exact left_sq t q
  exact sq

lemma Thin.base (h : Thin t f) {a : Z ⟶ U} {g : Z ⟶ Y} {q : Y ⟶ X}
    (sq : IsPullback a g f q) : Thin (t.over q) g := by
  intro A B φ x y e p
  refine sq.app_ext ?_ (by simp only [Hom.naturality,e])
  simp only [Hom.naturality]
  apply h
  · rw [sq.w_app, sq.w_app, e]
  · rw [sq.w_app]; exact p

end ThinPatch
end OAI.NumberTheory.Langlands.AG
