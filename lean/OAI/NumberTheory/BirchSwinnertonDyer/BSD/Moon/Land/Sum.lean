module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
Binary disjoint union of lands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Moon.Land

variable {X Y Z : Land}

private lemma modest_image {S : Scheme} (f : X.scm ⟶ S) [IsOpenImmersion f] (x : X.scm) :
    ∃ U : S.Opens, f x ∈ U ∧ IsAffineOpen U ∧ Countable Γ(S,U) := by
  obtain ⟨U,hx,hU,h⟩ := X.modest x
  exact ⟨f ''ᵁ U,⟨x,hx,rfl⟩,hU.image_of_isOpenImmersion f,
    (f.appIso U).commRingCatIsoToRingEquiv.injective.countable⟩

@[instance_reducible] def sum (X Y : Land) : Land where
  scm := X.scm ⨿ Y.scm
  noeth := {
    toIsLocallyNoetherian := by
      refine (isLocallyNoetherian_iff_openCover (coprodOpenCover.{_,0} _ _)).mpr ?_
      rintro (_ | _)
      · exact inferInstanceAs (IsLocallyNoetherian X.scm)
      · exact inferInstanceAs (IsLocallyNoetherian Y.scm)
    toCompactSpace := (coprodMk _ _).compactSpace
  }
  modest z := by
    obtain ⟨(x|y),rfl⟩ := (coprodMk _ _).surjective z
    · rw [coprodMk_inl]; exact modest_image _ x
    · rw [coprodMk_inr]; exact modest_image _ y

namespace sum

def inl : X ⟶ X.sum Y := arrow coprod.inl

def inr : Y ⟶ X.sum Y := arrow coprod.inr

def desc (f : X ⟶ Z) (g : Y ⟶ Z) : X.sum Y ⟶ Z :=
  arrow (coprod.desc f.scm g.scm)

@[simp] lemma inl_scm : (inl : X ⟶ X.sum Y).scm = coprod.inl := arrow_scm _

@[simp] lemma inr_scm : (inr : Y ⟶ X.sum Y).scm = coprod.inr := arrow_scm _

@[simp] lemma desc_scm (f : X ⟶ Z) (g : Y ⟶ Z) :
    (desc f g).scm = coprod.desc f.scm g.scm := arrow_scm _

@[simp] lemma inl_desc (f : X ⟶ Z) (g : Y ⟶ Z) : inl ≫ desc f g = f :=
  arrow_ext (by rw [comp_scm,inl_scm,desc_scm]; exact coprod.inl_desc ..)

@[simp] lemma inr_desc (f : X ⟶ Z) (g : Y ⟶ Z) : inr ≫ desc f g = g :=
  arrow_ext (by rw [comp_scm,inr_scm,desc_scm]; exact coprod.inr_desc ..)

lemma ext {f g : X.sum Y ⟶ Z} (hl : inl ≫ f = inl ≫ g) (hr : inr ≫ f = inr ≫ g) :
    f = g := by
  apply arrow_ext
  apply coprod.hom_ext
  · simpa using congrArg Arrow.scm hl
  · simpa using congrArg Arrow.scm hr

lemma op_inl (X Y : Land) : Op (inl : X ⟶ X.sum Y) := by rw [Op,inl_scm]; infer_instance

lemma op_inr (X Y : Land) : Op (inr : Y ⟶ X.sum Y) := by rw [Op,inr_scm]; infer_instance

lemma either (z : (X.sum Y).Pt) :
    z ∈ Set.range (inl : X ⟶ X.sum Y) ∨ z ∈ Set.range (inr : Y ⟶ X.sum Y) := by
  rw [(op_inl X Y).ft.mem_range,(op_inr X Y).ft.mem_range,inl_scm,inr_scm]
  obtain ⟨(x|y),h⟩ := (coprodMk X.scm Y.scm).surjective z.top
  · exact .inl ⟨x,(coprodMk_inl ..).symm.trans h⟩
  · exact .inr ⟨y,(coprodMk_inr ..).symm.trans h⟩

lemma ne (x : X.Pt) (y : Y.Pt) :
    (inl : X ⟶ X.sum Y) x ≠ (inr : Y ⟶ X.sum Y) y := by
  intro h
  have e := congrArg Pt.top h
  rw [apply_top, apply_top, inl_scm, inr_scm] at e
  exact inl_ne_inr X.scm Y.scm x.top y.top e

variable {f : X ⟶ Z} {g : Y ⟶ Z}

lemma finMap_desc (hf : FinMap f) (hg : FinMap g) : FinMap (desc f g) := by
  rw [FinMap,desc_scm]
  exact inferInstanceAs (IsFinite (coprod.desc f.scm g.scm))

lemma sepMap_desc (hf : SepMap f) (hg : SepMap g) : SepMap (desc f g) := by
  rw [SepMap,desc_scm]
  have hm := IsZariskiLocalAtTarget.coprodMap (P := @IsSeparated) _ _ hf hg
  have h : IsSeparated (coprod.map f.scm g.scm ≫ coprod.desc (𝟙 _) (𝟙 _)) := by infer_instance
  rwa [coprod.map_desc,Category.comp_id,Category.comp_id] at h

lemma et_desc (hf : Et f) (hg : Et g) : Et (desc f g) := by
  rw [Et,desc_scm]
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{_,0} _ _) ?_
  rintro (_ | _)
  · change Etale (coprod.inl ≫ coprod.desc f.scm g.scm)
    rwa [coprod.inl_desc]
  · change Etale (coprod.inr ≫ coprod.desc f.scm g.scm)
    rwa [coprod.inr_desc]

end sum
end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
