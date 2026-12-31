module

public import OAI.NumberTheory.Langlands.DG.DGCat.Compare

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

namespace Cone

variable [Stable C] {X Y} {f : C.Z X Y} (c : C.Cone f) (p : C.Cone c.i)

private def proj : C.Z p.obj (C.shift X 1).obj :=
  p.outZ (c.boundaryZ (C.shift X 1)) 0 (Deg.zero _ _) (by
    rw [map_zero,boundaryZ]
    change 0 = C.comp (C.comp _ _) _
    rw [C.assoc,c.qi,map_zero])

private def sect : C.Z (C.shift X 1).obj p.obj :=
  ⟨C.comp (C.comp p.i.1 c.j - C.comp p.j f.1) (C.shift X 1).from_, by
    have hd : Deg (-1) (C.comp p.i.1 c.j - C.comp p.j f.1) :=
      Deg.sub (C.comp_deg p.i.2.1 c.j_deg) (C.comp_deg p.j_deg f.2.1)
    refine ⟨C.comp_deg hd (C.shift X 1).from_deg,?_⟩
    show (C.hom _ _).d _ = 0
    rw [C.d_comp _ hd,Shift.d_from,map_sub,C.d_comp _ p.i.2.1,C.d_comp _ p.j_deg,
      p.i.2.2,c.d_j,p.d_j,f.2.2,C.assoc]
    simp⟩

private theorem right_inv : C.π (sect c p) ≫ C.π (proj c p) = 𝟙 _ := by
  rw [← C.π_zcomp,← C.π_zid]
  apply congrArg C.π
  apply Subtype.ext
  dsimp only [sect,zcomp,zid,proj]
  rw [← C.assoc,map_sub,← C.assoc,outZ_i,← C.assoc _ p.j,outZ_j]
  dsimp only [boundaryZ]
  rw [C.assoc,c.qj,C.comp_id,map_zero,LinearMap.zero_apply,sub_zero,Shift.right_inv]

private theorem left_inv : C.π (proj c p) ≫ C.π (sect c p) = 𝟙 _ := by
  symm
  rw [← C.π_zcomp,← C.π_zid,C.π_eq_iff]
  refine ⟨C.comp p.j (C.comp c.p p.p), C.comp_deg p.j_deg (C.comp_deg c.p_deg p.p_deg),?_⟩
  rw [C.d_comp _ p.j_deg,C.d_comp _ c.p_deg,p.d_j,c.d_p,p.d_p]
  dsimp only [zid,zcomp,proj,sect,outZ,boundaryZ]
  simp only [map_zero,LinearMap.zero_apply,add_zero]
  rw [C.assoc _ (C.shift X 1).from_,C.assoc (C.shift X 1).to_,
    ← C.assoc (C.shift X 1).from_,Shift.left_inv,C.id_comp]
  rw [map_neg _ (C.comp c.i.1 p.q),← C.assoc c.p,c.pi,C.id_comp]
  rw [← p.total]
  have : p.p = C.comp (C.comp c.i.1 c.p + C.comp c.j c.q) p.p := by
    rw [c.total,C.id_comp]
  conv_rhs =>
    lhs; lhs; rhs; rw [this]
  simp [C.assoc]
  abel

private theorem sect_boundary :
    C.π (sect c p) ≫ p.boundary = - C.S.map (C.π f) := by
  rw [boundary,← C.π_zcomp,Strict.h_map_π,← map_neg]
  apply congrArg C.π
  apply Subtype.ext
  dsimp only [zcomp,boundaryZ,sect]
  change _ = -((C.shiftF 1).zmap f).1
  rw [shiftF_zmap,C.assoc,← C.assoc p.q,map_sub,← C.assoc p.q,p.qi,← C.assoc p.q,p.qj]
  simp

theorem rotate : C.FullTri (C.π c.i) c.boundary (- C.S.map (C.π f)) := by
  let p := C.cone c.i
  refine ⟨_,p,⟨_,_,left_inv c p,right_inv c p⟩,rfl,π_outZ ..,?_⟩
  change C.π (proj c p) ≫ _ = _
  rw [← sect_boundary c p,← Category.assoc,left_inv,Category.id_comp]

end Cone

variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

theorem FullTri.rotate' (t : C.FullTri f g h) : C.FullTri g h (- C.S.map f) := by
  obtain ⟨f,c,e,rfl,rfl,p⟩ := t
  apply c.rotate.of_iso' (.refl _) e (.refl _)
  · simp
  · rw [p]
    simp
  · simp

end DGCat
end OAI.NumberTheory.Langlands.DG
