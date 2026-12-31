module

public import OAI.NumberTheory.Langlands.AG.Affinization
public import OAI.NumberTheory.Langlands.AG.SecFlat
public import OAI.NumberTheory.Langlands.AG.Affine

import OAI.NumberTheory.Langlands.IsBC.Square

/-!
# Flat base change for affinization
-/

public section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y U V : Space k}
variable {A B : CommAlgCat.{0} k}

lemma ShortPresentation.sec_small (P : ShortPresentation X) (M : QC X) : Small.{0} M.Sec :=
  small_of_injective (f := fun s i => s.eval (P.x i).pt) fun _ _ e => P.sec_ext (congrFun e)

lemma ShortPresentation.has_secModel (P : ShortPresentation X) (f : X ⟶ Spec A) (M : QC X) :
    Nonempty (SecModel f M) :=
  letI := P.sec_small M
  SecModel.nonempty f M

namespace QC.SecModel

variable {f : X ⟶ Spec A} {g : Y ⟶ Spec B} (S : SecModel f (unit X)) (T : SecModel g (unit Y))
  {φ : A ⟶ B} {a : Y ⟶ X}

noncomputable def restrictUnit (w : a ≫ f = g ≫ Spec.map φ) :
    S.P →ₛₗ[φ.hom.toRingHom] T.P :=
  S.restrict T w

lemma isBC_restrictUnit (sq : IsPullback a g f (Spec.map φ))
    (hφ : φ.hom.toRingHom.Flat) (P : ShortPresentation X) :
    IsBC (S.restrictUnit T sq.w) :=
  S.isBC_restrict T sq hφ P

lemma sec_restrictUnit (w : a ≫ f = g ≫ Spec.map φ) (p) :
    T.sec (S.restrictUnit T w p) = Sec.pullAlgHom a (S.sec p) :=
  Sec.ext fun _ y => S.eval_restrict T w y p

lemma bijective_restrictUnit (w : a ≫ f = g ≫ Spec.map φ) :
    Bijective (S.restrictUnit T w) ↔ Bijective (Sec.pullAlgHom a) := by
  have e : T.sec ∘ S.restrictUnit T w = Sec.pullAlgHom a ∘ S.sec :=
    funext (S.sec_restrictUnit T w)
  rw [← Bijective.of_comp_iff' T.sec.bijective, e, Bijective.of_comp_iff _ S.sec.bijective]

lemma isBC_restrictUnit_id {g : Y ⟶ Spec A} (T : SecModel g (unit Y))
    (w : a ≫ f = g ≫ Spec.map (𝟙 A)) :
    IsBC (S.restrictUnit T w) ↔ Bijective (Sec.pullAlgHom a) := by
  rw [← S.bijective_restrictUnit T w]
  exact IsBC.bijective_iff

end QC.SecModel

variable {φ : A ⟶ B}
  {a : U ⟶ X} {b : V ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ Spec A} {f' : U ⟶ V} {g' : V ⟶ Spec B}

lemma bijective_pull_flat (sq : IsPullback a f' f b) (t : IsPullback b g' g (Spec.map φ))
    (hφ : φ.hom.toRingHom.Flat) (P : ShortPresentation X) (Q : ShortPresentation Y)
    (hf : Bijective (Sec.pullAlgHom f)) : Bijective (Sec.pullAlgHom f') := by
  let s := sq.paste_vert t
  obtain ⟨D⟩ := Param.Base.nonempty s
  obtain ⟨E⟩ := Param.Base.nonempty t
  obtain ⟨S⟩ := Q.has_secModel g (unit Y)
  obtain ⟨T⟩ := P.has_secModel (f ≫ g) (unit X)
  obtain ⟨S'⟩ := (Q.base E).has_secModel g' (unit V)
  obtain ⟨T'⟩ := (P.base D).has_secModel (f' ≫ g') (unit U)
  have h := (S.isBC_restrictUnit_id (a := f) T (by rw [Spec.map_id, Category.comp_id])).mpr hf
  apply (S'.isBC_restrictUnit_id T' (by rw [Spec.map_id, Category.comp_id])).mp
  refine (S.isBC_restrictUnit S' t hφ Q).square h (T.isBC_restrictUnit T' s hφ P) rfl ?_
  intro m
  apply T'.sec.injective
  rw [SecModel.sec_restrictUnit, SecModel.sec_restrictUnit,
    SecModel.sec_restrictUnit, SecModel.sec_restrictUnit]
  exact congrArg (fun z => Sec.pullAlgHom z (S.sec m)) sq.w.symm

lemma IsAffinization.flat (hf : IsAffinization f)
    (sq : IsPullback a f' f b) (t : IsPullback b g' g (Spec.map φ))
    (hφ : φ.hom.toRingHom.Flat) (P : ShortPresentation X) : IsAffinization f' := by
  obtain ⟨_, ⟨e⟩⟩ := hf.isAffine
  have he : FpqcSurj e.inv := fun _ _ =>
    .of_forall fun _ => ((isIso_iff_bijective e.inv).mp inferInstance _).surjective _
  obtain ⟨Q⟩ := ShortPresentation.exists_of_surj _ he
  exact ⟨((hf.isAffine.affine (.spec _) g).base t).isAffine (.spec _),
    bijective_pull_flat sq t hφ P Q hf.bijective⟩

end OAI.NumberTheory.Langlands.AG
