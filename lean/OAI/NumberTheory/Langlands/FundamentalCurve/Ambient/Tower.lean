module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentSheaf
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.LensBuild

/-!
A lens exhibiting a specified identification of ambient categories. Every equivalence has such witnesses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k : Type} [Field k]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

/-- Realization of tests relative to an ambient identification p. -/
structure Tower (p : D.Sh ⥤ C) extends Scene D C where
  window : 𝟭 D.Sh ≅ p ⋙ toLens.observe

lemma hasTower (d : Floor D) (p : D.Sh ⥤ C) [p.IsEquivalence] :
    Nonempty (Tower p) := by
  obtain ⟨L,⟨i⟩⟩ := exists_lens p.asEquivalence.symm
  exact ⟨⟨⟨L,d⟩,p.asEquivalence.unitIso ≪≫ Functor.isoWhiskerLeft p i.symm⟩⟩

namespace Tower
variable {p : D.Sh ⥤ C} (S : Tower p)
variable {A B : D.Sh} {X Y : D.Test}

/-- Section as a realized arrow. -/
def into (x : SAt A.obj X) : S.obj X ⟶ p.obj A :=
  asec (S.window.hom.app A).hom X x

lemma into_res (x : SAt A.obj X) (f : Y ⟶ X) :
    S.map f ≫ S.into x = S.into (rsec _ f x) :=
  rsec_asec (S.window.hom.app A).hom f x

lemma into_post (x : SAt A.obj X) (f : A ⟶ B) :
    S.into x ≫ p.map f = S.into (asec f.hom _ x) :=
  congrArg (fun g : A ⟶ S.observe.obj (p.obj B) => asec g.hom _ x)
    (S.window.hom.naturality f).symm

lemma into_bijective : Function.Bijective (S.into (A := A) (X := X)) := by
  let f : D.Sh ⥤ Type 1 := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (Opposite.op X)
  exact (f.mapIso (S.window.app A)).toEquiv.bijective

variable (P : Presentation D)

/-- Realizing a label. -/
def atLabel (x : P.val X) : S.obj X ⟶ p.obj P.sheaf :=
  S.into (P.η x)

lemma label_res (x : P.val X) (f : Y ⟶ X) :
    S.map f ≫ S.atLabel P x = S.atLabel P (P.map f x) := by
  rw [atLabel,atLabel,S.into_res,P.rsec_η]

lemma label_local (a : S.obj X ⟶ p.obj P.sheaf) :
    Locally X (fun _ f => ∃ x, S.atLabel P x = S.map f ≫ a) := by
  obtain ⟨x,rfl⟩ := S.into_bijective.2 a
  refine (P.locally_η x).mono ?_
  rintro Y f ⟨y,hy⟩
  exact ⟨y,by rw [S.into_res,atLabel,hy]⟩

variable {W : C}

lemma label_ext {f g : p.obj P.sheaf ⟶ W}
    (h : ∀ X (x : P.val X), S.atLabel P x ≫ f = S.atLabel P x ≫ g) : f = g := by
  apply S.ext
  intro X a
  apply S.sep
  refine (S.label_local P a).mono ?_
  rintro Y u ⟨x,hx⟩
  rw [← Category.assoc, ← Category.assoc, ← hx,h]

lemma label_desc (t : ∀ X, P.val X → (S.obj X ⟶ W))
    (ht : ∀ {X Y} (f : X ⟶ Y) x y, P.Matches f x y → t X x = S.map f ≫ t Y y) :
    ∃ g : p.obj P.sheaf ⟶ W, ∀ X (x : P.val X), S.atLabel P x ≫ g = t X x := by
  let d : P.sheaf ⟶ S.observe.obj W := P.desc t @ht
  obtain ⟨g,h⟩ := S.observe.map_surjective ((S.window.app P.sheaf).inv ≫ d)
  have l : (S.window.app P.sheaf).hom ≫ S.observe.map g = d := by rw [h]; exact Iso.hom_inv_id_assoc ..
  exact ⟨g,fun X x =>
    (congrArg (fun v : P.sheaf ⟶ S.observe.obj W => asec v.hom X (P.η x)) l).trans
      (P.desc_η _ _ _)⟩

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
