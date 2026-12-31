module

public import OAI.NumberTheory.Langlands.DG.DGCat.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

namespace FullTri

theorem completeIso (t : C.FullTri f g h) (t' : C.FullTri f' g' h')
    (a : X ≅ X') (b : Y ≅ Y') (w : f ≫ b.hom = a.hom ≫ f') :
    ∃ d : T ≅ T', g ≫ d.hom = b.hom ≫ g' ∧ h ≫ C.S.map a.hom = d.hom ≫ h' := by
  obtain ⟨d,l,r⟩ := t.complete' t' a.hom b.hom w
  have := t.two_iso t' a b d w l r
  exact ⟨asIso d,l,r⟩

theorem of_iso' (t : C.FullTri f g h)
    (a : X ≅ X') (b : Y ≅ Y') (c : T ≅ T')
    (w₁ : f ≫ b.hom = a.hom ≫ f')
    (w₂ : g ≫ c.hom = b.hom ≫ g')
    (w₃ : h ≫ C.S.map a.hom = c.hom ≫ h') :
    C.FullTri f' g' h' := by
  obtain ⟨f',rfl⟩ := C.π_surjective f'
  let p := C.cone f'
  obtain ⟨d,l,r⟩ := t.completeIso p.fullTri a b w₁
  refine ⟨f',p,d.symm ≪≫ c,rfl,?_,?_⟩
  · change C.π p.i ≫ d.inv ≫ c.hom = g'
    rw [← cancel_epi b.hom,← Category.assoc,← l,Category.assoc,d.hom_inv_id_assoc,w₂]
  · change (d.inv ≫ c.hom) ≫ _ = _
    rw [Category.assoc,← w₃,r,d.inv_hom_id_assoc]

theorem compare {g' : Y ⟶ T'} {h' : T' ⟶ C.S.obj X}
    (t : C.FullTri f g h) (t' : C.FullTri f g' h') :
    ∃ d : T ≅ T', g ≫ d.hom = g' ∧ d.hom ≫ h' = h := by
  obtain ⟨d,l,r⟩ := t.completeIso t' (.refl _) (.refl _) (by simp)
  exact ⟨d,by simpa using l,by simpa using r.symm⟩

end FullTri

namespace Tri

theorem via_iso (a : X ≅ X') (b : Y ≅ Y') (c : T ≅ T')
    (t : C.Tri f g)
    (w₁ : f ≫ b.hom = a.hom ≫ f')
    (w₂ : g ≫ c.hom = b.hom ≫ g') : C.Tri f' g' := by
  obtain ⟨h,t⟩ := t.full
  exact (t.of_iso' (h' := c.inv ≫ h ≫ C.S.map a.hom)
    a b c w₁ w₂ (by rw [c.hom_inv_id_assoc])).tri

theorem compare {g' : Y ⟶ T'} (t : C.Tri f g) (t' : C.Tri f g') :
    ∃ d : T ≅ T', g ≫ d.hom = g' := by
  obtain ⟨_,t⟩ := t.full
  obtain ⟨_,t'⟩ := t'.full
  obtain ⟨d,l,_⟩ := t.compare t'
  exact ⟨d,l⟩

theorem cone_exists (f : X ⟶ Y) : ∃ T, ∃ g : Y ⟶ T, C.Tri f g := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  exact ⟨_,_,(C.cone f).tri⟩

omit [Stable C] in
theorem comp_zero (t : C.Tri f g) : f ≫ g = 0 := by
  obtain ⟨f,c,e,rfl,rfl⟩ := t
  suffices C.π f ≫ C.π c.i = 0 by rw [← Category.assoc,this,zero_comp]
  rw [← C.π_zcomp,← map_zero C.π,C.π_eq_iff]
  exact ⟨c.j,c.j_deg,by simpa [zcomp] using c.d_j⟩

omit [Stable C] in
theorem weak_cokernel (t : C.Tri f g) (x : Y ⟶ T') (w : f ≫ x = 0) :
    ∃ y, g ≫ y = x := by
  obtain ⟨f,c,e,rfl,rfl⟩ := t
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rw [← C.π_zcomp,← map_zero C.π,C.π_eq_iff] at w
  obtain ⟨r,hr,w⟩ := w
  change _ = C.comp x.1 f.1 - 0 at w
  rw [sub_zero] at w
  exact ⟨e.inv ≫ C.π (c.outZ x r hr w), by
    rw [Category.assoc,e.hom_inv_id_assoc,c.π_outZ]⟩

end Tri

end DGCat
end OAI.NumberTheory.Langlands.DG
