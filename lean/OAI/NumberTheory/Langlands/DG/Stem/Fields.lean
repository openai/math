module

public import OAI.NumberTheory.Langlands.DG.GermFamily.StemBasic
import OAI.NumberTheory.Langlands.DG.Linear

/-!
# DG germ category and year morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory DGCat Filter


variable {I : Type} (l : Filter I) (C : I → DGCat.{0})

/-- Germ product with literal object tuples. As in `DGCat.pi`, annotate
objects as `(Stem l C).Obj` (category structure). -/
def Stem : DGCat.{0} :=
  GermFamily.localCat ⟨I,l,C⟩

namespace Stem

def project : Strict (pi C) (Stem l C) :=
  GermFamily.send ⟨I,l,C⟩

variable {l C} {X Y Z : (Stem l C).Obj}

def tuple (X : (Stem l C).Obj) : (pi C).Obj := X

def out (f : tuple X ⟶ tuple Y) : X ⟶ Y :=
  (project l C).h.map f

lemma out_surj (X Y : (Stem l C).Obj) :
    Function.Surjective (out (X := X) (Y := Y)) :=
  GermFamily.send_h_surjective ⟨I,l,C⟩ X Y

lemma out_eq (f g : tuple X ⟶ tuple Y) :
    out f = out g ↔ ∀ᶠ i in l, piEval f i = piEval g i :=
  GermFamily.send_map_eq_iff ⟨I,l,C⟩ f g

def year (f : X ⟶ Y) (i : I) : X i ⟶ Y i :=
  piEval (out_surj X Y f).choose i

lemma year_out (f : tuple X ⟶ tuple Y) :
    ∀ᶠ i in l, year (out f) i = piEval f i :=
  (out_eq _ _).mp (out_surj X Y (out f)).choose_spec

lemma ext {f g : X ⟶ Y} (h : ∀ᶠ i in l, year f i = year g i) : f = g := by
  rw [← (out_surj X Y f).choose_spec, ← (out_surj X Y g).choose_spec]
  exact (out_eq _ _).mpr h

lemma year_project {X Y : (pi C).Obj} (f : X ⟶ Y) :
    ∀ᶠ i in l, year ((project l C).h.map f) i = piEval f i :=
  year_out (X := (project l C).obj X) (Y := (project l C).obj Y) f

def pack (X Y : (Stem l C).Obj) (f : ∀ i, X i ⟶ Y i) : X ⟶ Y :=
  out (piHom f)

lemma year_pack (X Y : (Stem l C).Obj) (f : ∀ i, X i ⟶ Y i) :
    ∀ᶠ i in l, year (pack X Y f) i = f i :=
  (year_out (X := X) (Y := Y) (piHom f)).mono fun i hi => hi.trans (proj_piHom f i)

lemma year_id (X : (Stem l C).Obj) :
    ∀ᶠ i in l, year (𝟙 X) i = 𝟙 (X i) := by
  rw [← show out (𝟙 (tuple X)) = 𝟙 X from (project l C).h.map_id _]
  exact (year_out (𝟙 (tuple X))).mono fun i h => h.trans (piEval_id ..)

lemma year_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ᶠ i in l, year (f ≫ g) i = year f i ≫ year g i := by
  obtain ⟨f,rfl⟩ := out_surj _ _ f
  obtain ⟨g,rfl⟩ := out_surj _ _ g
  rw [← show out (f ≫ g) = out f ≫ out g from (project l C).h.map_comp _ _]
  filter_upwards [year_out (f ≫ g), year_out f, year_out g] with i h h1 h2
  rw [h, h1, h2]
  exact piEval_comp ..

lemma year_zero (X Y : (Stem l C).Obj) :
    ∀ᶠ i in l, year (0 : X ⟶ Y) i = 0 := by
  rw [← show out (0 : tuple X ⟶ tuple Y) = 0 from (project l C).h.map_zero _ _]
  exact (year_out (0 : tuple X ⟶ tuple Y)).mono fun i h => h.trans ((piProj C i).h.map_zero _ _)

lemma year_add (f : X ⟶ Y) (g : X ⟶ Y) :
    ∀ᶠ i in l, year (f + g) i = year f i + year g i := by
  obtain ⟨f,rfl⟩ := out_surj _ _ f
  obtain ⟨g,rfl⟩ := out_surj _ _ g
  rw [← show out (f + g) = out f + out g from (project l C).h.map_add]
  filter_upwards [year_out (f + g), year_out f, year_out g] with i h h1 h2
  rw [h, h1, h2]
  exact (piProj C i).h.map_add

open Limits

lemma zero_iff (X : (Stem l C).Obj) : IsZero X ↔ ∀ᶠ i in l, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have t := year_id X
    rw [h] at t
    filter_upwards [t,year_zero X X] with _ a b using a.symm.trans b
  · intro h
    apply ext
    filter_upwards [h,year_id X,year_zero X X] with i a b c
    rw [b,c,a]

lemma iso_year {f : X ⟶ Y} [IsIso f] : ∀ᶠ i in l, IsIso (year f i) := by
  have a := year_comp f (inv f)
  have b := year_comp (inv f) f
  rw [IsIso.hom_inv_id] at a
  rw [IsIso.inv_hom_id] at b
  filter_upwards [a,b,year_id X,year_id Y] with i a b h k
  exact ⟨_,a.symm.trans h,b.symm.trans k⟩

lemma packs (X Y : (Stem l C).Obj) (p : ∀ i, (X i ⟶ Y i) → Prop)
    (h : ∀ᶠ i in l, ∃ f, p i f) :
    ∃ f : X ⟶ Y, ∀ᶠ i in l, p i (year f i) := by
  classical
  let f i := if q : ∃ f, p i f then q.choose else 0
  refine ⟨pack X Y f, ?_⟩
  filter_upwards [year_pack X Y f,h] with i e z
  rw [e,show f i = _ from dite_eq_left z]
  exact z.choose_spec

lemma iso_of_year (f : X ⟶ Y) (h : ∀ᶠ i in l, IsIso (year f i)) : IsIso f := by
  obtain ⟨g,a⟩ := packs Y X (fun i g => year f i ≫ g = 𝟙 _ ∧ g ≫ year f i = 𝟙 _)
    (h.mono fun _ e => e.out)
  refine ⟨g,ext ?_,ext ?_⟩
  · filter_upwards [a,year_comp f g,year_id X] with i q b e
    rw [b,e,q.1]
  · filter_upwards [a,year_comp g f,year_id Y] with i q b e
    rw [b,e,q.2]

end Stem
end OAI.NumberTheory.Langlands.DG
