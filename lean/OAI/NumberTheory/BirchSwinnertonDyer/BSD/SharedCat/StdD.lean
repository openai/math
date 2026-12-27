module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Derived-category tools for use in proofs

We explicitly use the standard, large derived category (via
`HasDerivedCategory.standard`). Intended to prove statements finally
expressed independently of the derived category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Pretriangulated
open _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]

variable (C) in
/-- The large derived category via the standard localization. -/
abbrev StdD := letI := HasDerivedCategory.standard C; DerivedCategory C

abbrev locD : CochainComplex C ℤ ⥤ StdD C :=
  letI := HasDerivedCategory.standard C; DerivedCategory.Q

namespace StdD

variable {X Y Z : CochainComplex C ℤ} {P : StdD C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma sesLift (e : IsSES f g) (y : P ⟶ locD.obj Y) (h : y ≫ locD.map g = 0) :
    ∃ x : P ⟶ locD.obj X, y = x ≫ locD.map f :=
  letI := HasDerivedCategory.standard C
  Triangle.coyoneda_exact₂ _
    (DerivedCategory.triangleOfSES_distinguished e.shortExact) y h

lemma sesDesc (e : IsSES f g) (y : locD.obj Y ⟶ P) (h : locD.map f ≫ y = 0) :
    ∃ z : locD.obj Z ⟶ P, y = locD.map g ≫ z :=
  letI := HasDerivedCategory.standard C
  Triangle.yoneda_exact₂ _
    (DerivedCategory.triangleOfSES_distinguished e.shortExact) y h

lemma map_eq {f' : X ⟶ Y} (h : Homotopy f f') :
    locD.map f = locD.map f' :=
  letI := HasDerivedCategory.standard C
  DerivedCategory.Q_map_eq_of_homotopy C h

section

open DerivedCategory
set_option backward.isDefEq.respectTransparency false

variable [CochainUpper X] [∀ i, Projective (X.X i)]

lemma homotopy {f' : X ⟶ Y} (h : locD.map f = locD.map f') :
    Nonempty (Homotopy f f') := by
  let := HasDerivedCategory.standard C
  obtain ⟨d,_⟩ := CochainUpper.bound (X := X)
  have := CochainComplex.isKProjective_of_projective X d
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective X _).1 ?_)⟩
  rw [← cancel_mono ((quotientCompQhIso C).hom.app Y),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality]
  change Q.map f = Q.map f' at h
  rw [h]

lemma rep (a : locD.obj X ⟶ locD.obj Y) : ∃ f : X ⟶ Y, locD.map f = a := by
  let := HasDerivedCategory.standard C
  obtain ⟨d,_⟩ := CochainUpper.bound (X := X)
  have := CochainComplex.isKProjective_of_projective X d
  change Q.obj X ⟶ Q.obj Y at a
  obtain ⟨b,hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective X
    ((HomotopyCategory.quotient _ _).obj Y)).2
      ((quotientCompQhIso C).hom.app X ≫ a ≫ (quotientCompQhIso C).inv.app Y)
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective b
  refine ⟨f, ?_⟩
  change Q.map f = a
  rw [← cancel_epi ((quotientCompQhIso C).hom.app X),
    ← quotientCompQhIso_hom_naturality, hb]
  simp

end

lemma roof (x : locD.obj X ⟶ locD.obj Y) :
    ∃ (X' : CochainComplex C ℤ) (s : X' ⟶ X) (f : X' ⟶ Y),
      QuasiIso s ∧ locD.map s ≫ x = locD.map f := by
  let := HasDerivedCategory.standard C
  obtain ⟨_,s,h,f,rfl⟩ := DerivedCategory.right_fac x
  exact ⟨_,s,f,(DerivedCategory.isIso_Q_map_iff_quasiIso C s).mp h,
    IsIso.hom_inv_id_assoc (DerivedCategory.Q.map s) _⟩

variable {D : Type*} [Category* D]

section Lift

variable (F : CochainComplex C ℤ ⥤ D)
  (h : (quasiIso C (.up ℤ)).IsInvertedBy F)

def lift (x : locD.obj X ⟶ locD.obj Y) : F.obj X ⟶ F.obj Y :=
  (Localization.fac F h locD).inv.app X ≫
  (Localization.lift F h locD).map x ≫
  (Localization.fac F h locD).hom.app Y

set_option backward.isDefEq.respectTransparency false

lemma lift_comp (x : locD.obj X ⟶ locD.obj Y) (y : locD.obj Y ⟶ locD.obj Z) :
    lift F h (x ≫ y) = lift F h x ≫ lift F h y := by
  simp [lift]

lemma lift_map (f : X ⟶ Y) :
    lift F h (locD.map f) = F.map f := by
  rw [lift, ← Functor.comp_map, (Localization.fac F h locD).hom.naturality f]
  simp

end Lift

/-- Cohomology of a morphism in the derived category. -/
def coh (x : locD.obj X ⟶ locD.obj Y) (i : ℤ) : X.homology i ⟶ Y.homology i :=
  lift (homologyFunctor _ _ i)
    (fun _ _ f hf => have : QuasiIso f := hf; inferInstanceAs (IsIso (homologyMap f i))) x

lemma coh_comp (x : locD.obj X ⟶ locD.obj Y) (y : locD.obj Y ⟶ locD.obj Z) (i : ℤ) :
    coh (x ≫ y) i = coh x i ≫ coh y i := lift_comp ..

@[simp]
lemma coh_map (f : X ⟶ Y) (i : ℤ) :
    coh (locD.map f) i = homologyMap f i := lift_map ..

variable [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Action by an exact functor. -/
def push (x : locD.obj X ⟶ locD.obj Y) :
    locD.obj ((F.mapHomologicalComplex (.up ℤ)).obj X) ⟶
      locD.obj ((F.mapHomologicalComplex (.up ℤ)).obj Y) :=
  lift ((F.mapHomologicalComplex (.up ℤ)) ⋙ locD) (fun _ _ f hf => have : QuasiIso f := hf;
    inferInstanceAs (IsIso (locD.map ((F.mapHomologicalComplex (.up ℤ)).map f)))) x

lemma push_comp (x : locD.obj X ⟶ locD.obj Y) (y : locD.obj Y ⟶ locD.obj Z) :
    push F (x ≫ y) = push F x ≫ push F y := lift_comp ..

@[simp]
lemma push_map (f : X ⟶ Y) :
    push F (locD.map f) = locD.map ((F.mapHomologicalComplex (.up ℤ)).map f) := lift_map ..

@[reassoc]
lemma push_coh (x : locD.obj X ⟶ locD.obj Y) (i : ℤ) :
    F.map (coh x i) ≫ (Y.mapHomologyIso F i).inv =
      (X.mapHomologyIso F i).inv ≫ coh (push F x) i := by
  obtain ⟨K,s,f,_,h⟩ := roof x
  rw [← cancel_epi (F.map (homologyMap s i)), mapHomologyIso_inv_naturality_assoc,
    ← assoc, ← F.map_comp, ← coh_map s, ← coh_comp,
    ← coh_map ((F.mapHomologicalComplex _).map s), ← push_map, ← coh_comp,
    ← push_comp, h, coh_map, push_map, coh_map, mapHomologyIso_inv_naturality]

/-- Pick a chain representative over a quasi-isomorphism. -/
lemma over [CochainUpper X] [∀ i, Projective (X.X i)]
    (y : Y ⟶ Z) [QuasiIso y] (a : locD.obj X ⟶ locD.obj Z) :
    ∃ f : X ⟶ Y, locD.map f ≫ locD.map y = a := by
  obtain ⟨f,hf⟩ := rep (a ≫ inv (locD.map y))
  exact ⟨f, by rw [hf, assoc, IsIso.inv_hom_id, comp_id]⟩

lemma over_homotopy [CochainUpper X] [∀ i, Projective (X.X i)]
    (y : Y ⟶ Z) [QuasiIso y] (a : X ⟶ Z) :
    ∃ f : X ⟶ Y, Nonempty (Homotopy (f ≫ y) a) := by
  obtain ⟨f,hf⟩ := over y (locD.map a)
  exact ⟨f, homotopy (by rwa [Functor.map_comp])⟩

end StdD
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
