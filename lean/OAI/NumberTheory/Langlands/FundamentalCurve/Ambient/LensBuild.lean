module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify

/-!
Existence of realizations, via sheafification of Yoneda then transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}
namespace BuiltLens

variable {X Y : D.Test}

abbrev y : D.Test ⥤ D.Sh := yoneda ⋙ presheafToSheaf D.J _

def atY {A : D.Sh} : (y.obj X ⟶ A) ≃ SAt A.obj X :=
  ((sheafificationAdjunction D.J _).homEquiv _ _).trans yonedaEquiv
lemma atY_eq {A : D.Sh} (g : y.obj X ⟶ A) :
    atY g = yonedaEquiv ((sheafificationAdjunction D.J _).homEquiv _ _ g) := rfl

lemma atY_pull {A : D.Sh} (p : Y ⟶ X) (g : y.obj X ⟶ A) :
    atY (y.map p ≫ g) = rsec A.obj p (atY g) := by
  rw [atY_eq]
  dsimp only [y,Functor.comp_map]
  erw [Adjunction.homEquiv_naturality_left, ← yonedaEquiv_naturality]
  rfl

lemma atY_post {A B : D.Sh} (p : A ⟶ B) (g : y.obj X ⟶ A) :
    atY (g ≫ p) = asec p.hom X (atY g) := by
  rw [atY_eq]
  erw [Adjunction.homEquiv_naturality_right,yonedaEquiv_comp]
  rfl

lemma atY_id : atY (𝟙 (y.obj X)) = ηsec _ _ (𝟙 X) := by
  rw [atY_eq]
  dsimp only [y,Functor.comp_obj]
  erw [Adjunction.homEquiv_id]
  rfl

lemma atY_map (p : X ⟶ Y) : atY (y.map p) = ηsec _ _ p := by
  erw [← Category.comp_id (y.map p), atY_pull, atY_id,rsec_ηsec]
  exact congrArg _ (Category.comp_id p)

lemma y_full (a : y.obj X ⟶ y.obj Y) :
    Locally X (fun Z p => ∃ b : Z ⟶ Y, y.map b = y.map p ≫ a) := by
  refine (locally_ηsec (F := yoneda.obj Y) (atY a)).mono ?_
  rintro Z p ⟨b,h⟩
  exact ⟨b,atY.injective (by rw [atY_map,atY_pull]; exact h)⟩

lemma y_faithful {a b : X ⟶ Y} (e : y.map a = y.map b) :
    Locally X (fun _ p => p ≫ a = p ≫ b) := by
  have h := congrArg atY e
  rw [atY_map,atY_map] at h
  exact ηsec_eq_iff.mp h

variable (E : C ≌ D.Sh)

abbrev r : D.Test ⥤ C := y ⋙ E.inverse

def expose (A : C) : take (r E) A ≅ (E.functor.obj A).obj :=
  NatIso.ofComponents
    (fun _ => ((E.symm.toAdjunction.homEquiv _ A).trans atY).toIso)
    (by
      intro X Y p
      ext g
      change atY (E.symm.toAdjunction.homEquiv _ _ (E.inverse.map (y.map p.unop) ≫ g)) =
        rsec _ p.unop (atY (E.symm.toAdjunction.homEquiv _ _ g))
      erw [Adjunction.homEquiv_naturality_left,atY_pull])

lemma sheaf (A) : Presheaf.IsSheaf D.J (take (r E) A) :=
  (Presheaf.isSheaf_of_iso_iff (expose E A)).mpr (E.functor.obj A).property

def exposeIso : see _ (sheaf E) ≅ E.functor :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (expose E A))
    (by
      intro A B p
      ext X g
      change atY (E.symm.toAdjunction.homEquiv _ _ (g ≫ p)) =
        asec _ X.unop (atY (E.symm.toAdjunction.homEquiv _ _ g))
      erw [Adjunction.homEquiv_naturality_right,atY_post]
      rfl)

end BuiltLens

open BuiltLens in
theorem exists_lens (E : C ≌ D.Sh) : ∃ L : Lens D C, Nonempty (L.observe ≅ E.functor) := by
  refine ⟨⟨r E, sheaf E, Functor.isEquivalence_of_iso (exposeIso E).symm, ?_, ?_⟩, ⟨exposeIso E⟩⟩
  · intro X Y a
    obtain ⟨b,rfl⟩ := E.inverse.map_surjective (X := y.obj X) (Y := y.obj Y) a
    refine (y_full b).mono ?_
    rintro Z p ⟨c,h⟩
    exact ⟨c,(congrArg E.inverse.map h).trans (E.inverse.map_comp _ _)⟩
  · exact fun e => y_faithful (E.inverse.map_injective e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
