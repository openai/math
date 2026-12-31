module

public import OAI.NumberTheory.Langlands.DG.DGCat.Rotate
public import OAI.NumberTheory.Langlands.DG.DGCat.TRProofShift
public import OAI.NumberTheory.Langlands.DG.Linear

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

open scoped ZeroObject

namespace Tri

attribute [local instance] shiftF_equivalence

variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

theorem iso₂ (t : C.Tri f g) (z : IsZero X) : IsIso g := by
  obtain ⟨r,l⟩ := t.weak_cokernel (𝟙 _) (z.eq_of_src _ _)
  obtain ⟨h,t⟩ := t.full
  obtain ⟨a,w⟩ := t.factor (r ≫ g - 𝟙 _) (by
    rw [Preadditive.comp_sub,← Category.assoc,l,Category.id_comp,
      Category.comp_id,sub_self])
  refine ⟨r,l,sub_eq_zero.mp ?_⟩
  rw [← w,show h = 0 from (C.S.map_isZero z).eq_of_tgt _ _,zero_comp]

theorem iso₁ (t : C.Tri f g) (z : IsZero T) : IsIso f := by
  obtain ⟨_,t⟩ := t.full
  have := t.rotate'.rotate'.tri.iso₂ z
  have : IsIso (C.S.map f) := by
    let d : C.S.obj X ≅ C.S.obj Y := asIso (- C.S.map f)
    rw [show C.S.map f = - d.hom from (neg_neg _).symm]
    exact ⟨- d.inv,by simp,by simp⟩
  exact isIso_of_reflects_iso f C.S

theorem suspension (e : C.S.obj X ≅ T) : C.Tri (0 : X ⟶ 0) (0 : 0 ⟶ T) := by
  obtain ⟨_,g,t⟩ := cone_exists (0 : X ⟶ 0)
  obtain ⟨h,t⟩ := t.full
  have := t.rotate'.tri.iso₂ (isZero_zero _)
  exact via_iso (.refl _) (.refl _) (asIso h ≪≫ e) t.tri (by simp) (Subsingleton.elim ..)

theorem susp {k : T ⟶ T'} (t : C.Tri f g) (t' : C.Tri g k) :
    C.Tri (0 : X ⟶ 0) (0 : 0 ⟶ T') := by
  obtain ⟨_,t⟩ := t.full
  obtain ⟨e,_⟩ := t.rotate'.tri.compare t'
  exact suspension e

theorem fiber_exists (g : Y ⟶ T) : ∃ X, ∃ f : X ⟶ Y, C.Tri f g := by
  let a := C.S.objObjPreimageIso Y
  let b := C.S.objObjPreimageIso T
  let d := C.S.preimage (- (a.hom ≫ g ≫ b.inv))
  obtain ⟨_,_,t⟩ := cone_exists d
  obtain ⟨h,t⟩ := t.full
  refine ⟨_,h ≫ a.hom,via_iso (.refl _) a b t.rotate'.rotate'.tri (by simp) ?_⟩
  simp [d]

theorem split (Y T : C.Obj) :
    ∃ (U : C.Obj) (g : Y ⟶ U) (h : U ⟶ T) (r : U ⟶ Y) (s : T ⟶ U),
      C.Tri g h ∧ g ≫ r = 𝟙 Y ∧ s ≫ h = 𝟙 T := by
  let e := C.S.objObjPreimageIso T
  obtain ⟨U,g,t⟩ := cone_exists (0 : C.S.objPreimage T ⟶ Y)
  obtain ⟨r,l⟩ := t.weak_cokernel (𝟙 _) (by simp)
  obtain ⟨h,t⟩ := t.full
  obtain ⟨s,w⟩ := t.factor (𝟙 _ - r ≫ g) (by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,l,Category.id_comp,sub_self])
  have p := t.rotate'
  obtain ⟨a,k⟩ := p.factor (s ≫ h - 𝟙 _) (by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,w,
      Preadditive.sub_comp,Category.assoc,p.tri.comp_zero]
    simp)
  have : s ≫ h = 𝟙 _ := sub_eq_zero.mp (by rw [← k]; simp)
  exact ⟨_,g,h ≫ e.hom,r,e.inv ≫ s,
    via_iso (.refl _) (.refl _) e p.tri (by simp) (by simp),l,
    by rw [Category.assoc,← Category.assoc s,this,Category.id_comp,e.inv_hom_id]⟩

theorem shift (t : C.Tri f g) : C.Tri (C.S.map f) (C.S.map g) := by
  obtain ⟨_,t⟩ := t.full
  let d : C.S.obj Y ≅ C.S.obj Y := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  exact via_iso (.refl _) d (.refl _) t.rotate'.rotate'.rotate'.tri
    (by simp [d]) (by simp [d])

theorem reflect_shift (t : C.Tri (C.S.map f) (C.S.map g)) : C.Tri f g := by
  obtain ⟨_,g',t'⟩ := cone_exists f
  obtain ⟨d,w⟩ := t'.shift.compare t
  exact via_iso (.refl _) (.refl _) (C.S.preimageIso d) t' (by simp)
    (C.S.map_injective (by simpa using w))

end Tri

end DGCat
end OAI.NumberTheory.Langlands.DG
