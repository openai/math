module

public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Out

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

section

variable [Stable C] {X X' : C.Obj}

/-- Transport along chosen shifts, with no sign at degree 0. -/
theorem shiftF_zmap (n : ℤ) (a : C.Z X X') :
    ((C.shiftF n).zmap a).1 =
      C.comp (C.shift X' n).to_ (C.comp a.1 (C.shift X n).from_) := by
  change (C.shift X n).moveLin (C.shift X' n) a.1 = _
  rw [Shift.moveLin_formula _ _ a.2.1,mul_zero,sign_zero,one_smul]

end

namespace Cone

variable {X Y X' Y' : C.Obj} {f : C.Z X Y} {f' : C.Z X' Y'}
  (c : C.Cone f) (c' : C.Cone f')
  (a : C.Z X X') (b : C.Z Y Y') (r : C.hom X Y') (hr : Deg (-1) r)
  (w : (C.hom _ _).d r = C.comp b.1 f.1 - C.comp f'.1 a.1)

/-- Map of cones associated to a homotopy square. -/
def squareZ (hr : Deg (-1) r)
    (w : (C.hom _ _).d r = C.comp b.1 f.1 - C.comp f'.1 a.1) :
    C.Z c.obj c'.obj :=
  c.outZ (C.zcomp c'.i b) (C.comp c'.i.1 r + C.comp c'.j a.1)
    (Deg.add (C.comp_deg c'.i.2.1 hr) (C.comp_deg c'.j_deg a.2.1)) (by
      rw [map_add,C.d_comp _ c'.i.2.1,C.d_comp _ c'.j_deg,c'.i.2.2,c'.d_j,a.2.2,w]
      simp [zcomp,C.assoc])

theorem squareZ_i : C.comp (c.squareZ c' a b r hr w).1 c.i.1 = C.comp c'.i.1 b.1 :=
  c.outZ_i ..

theorem squareZ_j : C.comp (c.squareZ c' a b r hr w).1 c.j = C.comp c'.i.1 r + C.comp c'.j a.1 :=
  c.outZ_j ..

theorem squareZ_q : C.comp c'.q (c.squareZ c' a b r hr w).1 = C.comp a.1 c.q := by
  apply c.ext_out
  · rw [C.assoc,C.assoc,c.qi,squareZ_i,← C.assoc,c'.qi]
    simp
  · rw [C.assoc,C.assoc,c.qj,squareZ_j,map_add,← C.assoc,c'.qi,← C.assoc,c'.qj]
    simp

theorem boundary_nat [Stable C] (d : C.Z c.obj c'.obj)
    (h : C.comp c'.q d.1 = C.comp a.1 c.q) :
    c.boundary ≫ C.S.map (C.π a) = C.π d ≫ c'.boundary := by
  rw [boundary,boundary,Strict.h_map_π,← C.π_zcomp,← C.π_zcomp]
  apply congrArg C.π
  apply Subtype.ext
  dsimp only [zcomp,boundaryZ]
  rw [shiftF_zmap,C.assoc,C.assoc,← C.assoc (C.shift X 1).from_,Shift.left_inv,
    C.id_comp,C.assoc,h]

end Cone

namespace FullTri

variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

theorem complete' (t : C.FullTri f g h) (t' : C.FullTri f' g' h')
    (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    ∃ d, g ≫ d = b ≫ g' ∧ h ≫ C.S.map a = d ≫ h' := by
  obtain ⟨f,c,e,rfl,rfl,p⟩ := t
  obtain ⟨f',c',e',rfl,rfl,p'⟩ := t'
  obtain ⟨a,rfl⟩ := C.π_surjective a
  obtain ⟨b,rfl⟩ := C.π_surjective b
  rw [← C.π_zcomp,← C.π_zcomp,C.π_eq_iff] at w
  obtain ⟨r,hr,w⟩ := w
  let d := c.squareZ c' a b r hr w
  refine ⟨e.inv ≫ C.π d ≫ e'.hom, ?_, ?_⟩
  · have z : C.π c.i ≫ C.π d = C.π b ≫ C.π c'.i :=
      c.π_outZ ..
    rw [Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,z,Category.assoc]
  · rw [Category.assoc,Category.assoc,p',← cancel_epi e.hom,Iso.hom_inv_id_assoc,
      ← Category.assoc,p]
    exact c.boundary_nat c' a d (c.squareZ_q ..)

theorem factor (t : C.FullTri f g h) {U} (x : T ⟶ U) (w : g ≫ x = 0) :
    ∃ y, h ≫ y = x := by
  obtain ⟨f,c,e,rfl,rfl,p⟩ := t
  rw [Category.assoc] at w
  obtain ⟨y,l⟩ := c.factor _ w
  exact ⟨y,by rw [← cancel_epi e.hom,← Category.assoc,p,l]⟩

omit [Stable C] in
theorem iso_unipotent (x : T ⟶ T) (l : g ≫ x = g)
    (r : ∀ d : T ⟶ T, g ≫ d = 0 → x ≫ d = d) : IsIso x := by
  let d := 𝟙 T - x
  have w := r d (by rw [Preadditive.comp_sub,l,Category.comp_id,sub_self])
  have v : d ≫ x = x ≫ d := by
    rw [Preadditive.comp_sub,Preadditive.sub_comp,Category.id_comp,Category.comp_id]
  exact ⟨𝟙 T + d,
    by rw [Preadditive.comp_add,w,Category.comp_id,add_sub_cancel],
    by rw [Preadditive.add_comp,v,w,Category.id_comp,add_sub_cancel]⟩

theorem unipotent (t : C.FullTri f g h)
    (x : T ⟶ T) (l : g ≫ x = g) (r : x ≫ h = h) : IsIso x := by
  refine iso_unipotent x l (fun d hd => ?_)
  obtain ⟨y,rfl⟩ := t.factor d hd
  rw [← Category.assoc,r]

omit [Stable C] in
theorem two_prod (x : T ⟶ T') (y : T' ⟶ T)
    (h₁ : IsIso (x ≫ y)) (h₂ : IsIso (y ≫ x)) : IsIso x := by
  refine ⟨y ≫ inv (x ≫ y), by rw [← Category.assoc,IsIso.hom_inv_id],?_⟩
  rw [← cancel_epi (y ≫ x)]
  simp
  rw [← Category.assoc x,IsIso.hom_inv_id_assoc]

theorem two_iso (t : C.FullTri f g h) (t' : C.FullTri f' g' h')
    (a : X ≅ X') (b : Y ≅ Y') (d : T ⟶ T')
    (w : f ≫ b.hom = a.hom ≫ f') (l : g ≫ d = b.hom ≫ g')
    (r : h ≫ C.S.map a.hom = d ≫ h') : IsIso d := by
  obtain ⟨e,k,p⟩ := t'.complete' t a.inv b.inv (by
    rw [← cancel_mono b.hom,Category.assoc,b.inv_hom_id,Category.comp_id,
      Category.assoc,w,a.inv_hom_id_assoc])
  refine two_prod d e (t.unipotent _ ?_ ?_) (t'.unipotent _ ?_ ?_)
  · rw [← Category.assoc,l,Category.assoc,k,b.hom_inv_id_assoc]
  · rw [Category.assoc,← p,← Category.assoc,← r,Category.assoc,← Functor.map_comp,
      a.hom_inv_id,C.S.map_id,Category.comp_id]
  · rw [← Category.assoc,k,Category.assoc,l,b.inv_hom_id_assoc]
  · rw [Category.assoc,← r,← Category.assoc,← p,Category.assoc,← Functor.map_comp,
      a.inv_hom_id,C.S.map_id,Category.comp_id]

end FullTri

end DGCat
end OAI.NumberTheory.Langlands.DG
