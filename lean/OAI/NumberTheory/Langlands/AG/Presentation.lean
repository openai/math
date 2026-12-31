module

public import OAI.NumberTheory.Langlands.Fpqc

/-!
# Short presentations in the fpqc topology

For flat base change of sections we want an equalizer presentation on affines.
We isolate the geometric hypothesis and show stability under base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B : CommAlgCat.{0} k}

/-- Parameter, i.e., bundled affine point. -/
structure Param (X : Space k) where
  R : CommAlgCat.{0} k
  pt : X R

namespace Param

structure Hom (x y : Param X) where
  φ : x.R ⟶ y.R
  w : X.map φ x.pt = y.pt

instance : Category (Param X) where
  Hom := Hom
  id x := ⟨𝟙 _, X.map_id _⟩
  comp α β := ⟨α.φ ≫ β.φ, by rw [X.map_comp, α.w, β.w]⟩

variable {x y z : Param X}

@[ext] lemma hom_ext {α β : x ⟶ y} (h : α.φ = β.φ) : α = β := by
  cases α; cases β; congr

@[simp] lemma id_φ : (𝟙 x : x ⟶ x).φ = 𝟙 _ := rfl

@[simp] lemma comp_φ (α : x ⟶ y) (β : y ⟶ z) :
    (α ≫ β).φ = α.φ ≫ β.φ := rfl

/-- Data of base change on parameters. -/
structure Base (u : Y ⟶ X) where
  obj : Param X → Param Y
  i (x : Param X) : x.R ⟶ (obj x).R
  sq (x : Param X) : IsPullback (Spec.map (i x)) (ofPoint (obj x).pt) (ofPoint x.pt) u

namespace Base

open Langlands

variable {u : Y ⟶ X} (D : Base u)


lemma w (x : Param X) : X.map (D.i x) x.pt = u.app (D.obj x).pt := by
  simpa only [Spec.map_app, Category.comp_id, ofPoint_id] using! (D.sq x).w_app (𝟙 _)

lemma w_app (x : Param X) (r : (D.obj x).R ⟶ A) :
    X.map (D.i x ≫ r) x.pt = u.app (Y.map r (D.obj x).pt) :=
  (D.sq x).w_app r

lemma ext (x : Param X) {r s : (D.obj x).R ⟶ A}
    (h : D.i x ≫ r = D.i x ≫ s)
    (h' : Y.map r (D.obj x).pt = Y.map s (D.obj x).pt) :
    r = s :=
  (D.sq x).app_ext h h'

lemma exists_lift (x : Param X) (r : x.R ⟶ A) (y : Y A)
    (e : X.map r x.pt = u.app y) :
    ∃ s, D.i x ≫ s = r ∧ Y.map s (D.obj x).pt = y :=
  (D.sq x).exists_app r y e

lemma exists_map (a : x ⟶ y) :
    ∃ b : D.obj x ⟶ D.obj y, D.i x ≫ b.φ = a.φ ≫ D.i y :=
  let ⟨s, h, h'⟩ := D.exists_lift x (a.φ ≫ D.i y) (D.obj y).pt
    (by rw [X.map_comp, a.w, D.w])
  ⟨⟨s, h'⟩, h⟩

def map (a : x ⟶ y) : D.obj x ⟶ D.obj y :=
  (D.exists_map a).choose

@[reassoc] lemma naturality (a : x ⟶ y) :
    D.i x ≫ (D.map a).φ = a.φ ≫ D.i y :=
  (D.exists_map a).choose_spec


variable {f : X ⟶ Spec A} {g : Y ⟶ Spec B} {φ : A ⟶ B}

lemma pushout (sq : IsPullback u g f (Spec.map φ)) (x : Param X) :
    IsPushout (f.app x.pt) φ (D.i x) (g.app (D.obj x).pt) := by
  have t := (D.sq x).paste_vert sq
  rw [ofPoint_comp, ofPoint_comp] at t
  exact IsPullback.of_spec t

open Limits in
lemma nonempty (sq : IsPullback u g f (Spec.map φ)) : Nonempty (Base u) := by
  have (x : Param X) :
      ∃ (y : Param Y) (i : x.R ⟶ y.R),
        IsPullback (Spec.map i) (ofPoint y.pt) (ofPoint x.pt) u := by
    let α : A ⟶ x.R := f.app x.pt
    let i := pushout.inl α φ
    obtain ⟨y, h, h'⟩ := sq.exists_app (X.map i x.pt) (pushout.inr α φ)
      (by rw [f.naturality]; exact pushout.condition)
    refine ⟨⟨_, y⟩, i, IsPullback.of_bot ?_ ?_ sq⟩
    · rw [ofPoint_comp, ofPoint_comp]
      change IsPullback (Spec.map i) (ofPoint (g.app y)) _ _
      rw [h']
      exact (IsPushout.of_hasPushout α φ).spec
    · rw [← ofPoint_map, ofPoint_comp, ← h]
  choose obj i h using this
  exact ⟨obj, i, h⟩

end Base
end Param

/-- A finite family of affine points jointly surjective in the fpqc topology. -/
structure ShortCover (X : Space k) where
  I : Type
  [finite : Finite I]
  x : I → Param X
  joint : FpqcJoint (fun i => ofPoint (x i).pt)

attribute [instance] ShortCover.finite

/-- A finite two-level fpqc presentation by affines. -/
structure ShortPresentation (X : Space k) extends ShortCover X where
  J : I → I → Type
  [finiteJ : ∀ i j, Finite (J i j)]
  z {i j} : J i j → Param X
  a {i j} (d : J i j) : x i ⟶ z d
  b {i j} (d : J i j) : x j ⟶ z d
  pair (i j) ⦃A⦄ (r : (x i).R ⟶ A) (s : (x j).R ⟶ A)
    (w : X.map r (x i).pt = X.map s (x j).pt) :
    FLocal A fun φ => ∃ (d : J i j), ∃ t, (a d).φ ≫ t = r ≫ φ ∧ (b d).φ ≫ t = s ≫ φ

attribute [instance] ShortPresentation.finiteJ

namespace ShortPresentation

variable (P : ShortPresentation X)

/-- Indices of overlaps -/
abbrev Jtot := Σ i j, P.J i j

def ztot (d : P.Jtot) : Param X := P.z d.2.2

def base {u : Y ⟶ X} (D : Param.Base u) : ShortPresentation Y where
  I := P.I
  x i := D.obj (P.x i)
  joint := P.joint.base (fun i => D.sq (P.x i))
  J := P.J
  z d := D.obj (P.z d)
  a d := D.map (P.a d)
  b d := D.map (P.b d)
  pair := by
    intro i j A r s w
    refine (P.pair i j (D.i (P.x i) ≫ r) (D.i (P.x j) ≫ s)
      (by rw [D.w_app, D.w_app, w])).mono ?_
    rintro B φ ⟨d, t, ha, hb⟩
    obtain ⟨t', ht, ht'⟩ := D.exists_lift (P.z d) t
      (Y.map (r ≫ φ) (D.obj (P.x i)).pt)
      (by rw [← (P.a d).w, ← X.map_comp, ha, Category.assoc, D.w_app])
    refine ⟨d, t', D.ext _ ?_ ?_, D.ext _ ?_ ?_⟩
    · rw [D.naturality_assoc, ht, ha, Category.assoc]
    · rw [Y.map_comp, (D.map (P.a d)).w, ht']
    · rw [D.naturality_assoc, ht, hb, Category.assoc]
    · rw [Y.map_comp, (D.map (P.b d)).w, ht', Y.map_comp, w, ← Y.map_comp]

/-- Build a presentation from covers of pairwise intersections. -/
def ofCover (C : ShortCover X)
    (D : ∀ i j, ShortCover (pb (ofPoint (C.x i).pt) (ofPoint (C.x j).pt))) :
    ShortPresentation X where
  toShortCover := C
  J i j := (D i j).I
  z {i j} d := ⟨_, X.map ((D i j).x d).pt.val.1 (C.x i).pt⟩
  a {i j} d := ⟨((D i j).x d).pt.val.1, rfl⟩
  b {i j} d := ⟨((D i j).x d).pt.val.2, ((D i j).x d).pt.property.symm⟩
  pair := by
    intro i j A r s w
    refine ((D i j).joint (A := A) ⟨(r, s), w⟩).mono ?_
    rintro B φ ⟨d, t, ht⟩
    exact ⟨d, t, congrArg (·.val.1) ht, congrArg (·.val.2) ht⟩

open Limits

def ofMono (C : ShortCover X) (f : X ⟶ Spec A) [Mono f] :
    ShortPresentation X :=
  let g (i : C.I) : A ⟶ (C.x i).R := f.app (C.x i).pt
  { toShortCover := C
    J := fun _ _ => Unit
    z := fun {i j} _ => ⟨_, X.map (pushout.inl (g i) (g j)) (C.x i).pt⟩
    a := fun {i j} _ => ⟨pushout.inl _ _, rfl⟩
    b := fun {i j} _ => ⟨pushout.inr _ _, by
      change X.map _ _ = X.map _ _
      apply (mono_iff_injective f).mp inferInstance _
      rw [f.naturality, f.naturality]
      exact pushout.condition.symm⟩
    pair := by
      intro i j B r s w
      have h : g i ≫ r = g j ≫ s :=
        (f.naturality r (C.x i).pt).symm.trans ((congrArg f.app w).trans (f.naturality s _))
      exact .of_forall fun φ => ⟨(), pushout.desc r s h ≫ φ,
        pushout.inl_desc_assoc .., pushout.inr_desc_assoc ..⟩ }

lemma exists_of_surj (f : X ⟶ Spec A) [Mono f] (hf : FpqcSurj f) :
    Nonempty (ShortPresentation X) := by
  obtain ⟨c, h⟩ := (hf (𝟙 _)).exists_cover
  choose x hx using h
  refine ⟨ofMono { I := c.I, x := fun i => ⟨_, x i⟩, joint := ?_ } f⟩
  intro B y
  refine (c.joint (f.app y)).mono ?_
  rintro D φ ⟨i, r, e⟩
  refine ⟨i, r, (mono_iff_injective f).mp inferInstance _ ?_⟩
  erw [ofPoint_app, f.naturality, f.naturality, hx]
  exact e

end ShortPresentation
end OAI.NumberTheory.Langlands.AG
