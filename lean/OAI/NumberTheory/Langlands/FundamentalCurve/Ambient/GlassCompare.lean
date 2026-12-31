module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Recognize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.FieldRead

/-!
Two affine realizations in the same ambient category are related
by a unique field relabeling (including comparison isomorphism).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Limits Functor

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]

private lemma corestrict (P : ObjectProperty C) (F : Aff k ⥤ C)
    (ff : ∀ {A B}, Function.Bijective (F.map (X := A) (Y := B)))
    (see : ∀ X, F.essImage X ↔ P X) :
    ∃ E : Aff k ⥤ P.FullSubcategory, E.IsEquivalence ∧ Nonempty (F ≅ E ⋙ P.ι) := by
  have : F.Full := ⟨ff.2⟩
  have : F.Faithful := ⟨fun h => ff.1 h⟩
  refine ⟨P.lift F (fun A => (see _).mp ⟨A,⟨Iso.refl _⟩⟩), { essSurj := ⟨fun X => ?_⟩ },
    ⟨Iso.refl F⟩⟩
  obtain ⟨A,⟨e⟩⟩ := (see _).mpr X.property
  exact ⟨A,⟨P.isoMk e⟩⟩

variable [CharZero k] [CharZero l] [HasBinaryProducts C]
variable {F : Aff k ⥤ C} {G : Aff l ⥤ C}

theorem Glass.compare (h : Glass F) (h' : Glass G) (pk : Probe k) (pl : Probe l) :
    ∃ e : Retag k l, Nonempty (F ≅ e.functor ⋙ G) := by
  let P : ObjectProperty C := Recognized
  obtain ⟨L,_,⟨a⟩⟩ := corestrict P F h.ff (h.see pk)
  obtain ⟨R,_,⟨b⟩⟩ := corestrict P G h'.ff (h'.see pl)
  let E := R.asEquivalence
  obtain ⟨e,⟨i⟩⟩ := FieldRead.retag (L ⋙ E.inverse)
  let d : e.functor ⋙ R ≅ L := isoWhiskerRight i _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ E.counitIso ≪≫ rightUnitor L
  exact ⟨e,⟨a ≪≫ isoWhiskerRight d.symm _ ≪≫ associator _ _ _ ≪≫ isoWhiskerLeft _ b.symm⟩⟩

omit [CharZero l] in
theorem Glass.compare_unique (h' : Glass G) :
    Subsingleton (Σ e : Retag k l, (F ≅ e.functor ⋙ G)) := by
  have : G.Full := ⟨h'.ff.2⟩
  have : G.Faithful := ⟨fun h => h'.ff.1 h⟩
  let W := (whiskeringRight (Aff k) _ _).obj G
  constructor
  rintro ⟨e,i⟩ ⟨e',j⟩
  obtain ⟨η,hη⟩ := W.map_surjective (show W.obj e.functor ⟶ W.obj e'.functor from i.inv ≫ j.hom)
  obtain rfl := FieldRead.retag_unique η
  have E : η = 𝟙 _ := by
    apply NatTrans.ext
    funext A
    apply Quiver.Hom.unop_inj
    ext x
    exact FieldRead.retag_rigid η A.unop x
  rw [E,W.map_id] at hη
  have e : i = j := Iso.ext ((cancel_epi i.inv).mp (i.inv_hom_id.trans hη))
  subst j
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
