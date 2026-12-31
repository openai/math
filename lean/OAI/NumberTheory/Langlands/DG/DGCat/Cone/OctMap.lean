module

public import OAI.NumberTheory.Langlands.DG.DGCat.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

namespace Cone

variable {X Y V} {f : C.Z X Y} {g : C.Z Y V}
  (c : C.Cone f) (d : C.Cone (C.zcomp g f)) (e : C.Cone g)

/-!
Maps of the octahedron, for cones c, d, e on f, gf, g.
-/

def octA : C.Z c.obj d.obj :=
  c.squareZ d (C.zid X) g 0 (Deg.zero ..) (by simp [zid,zcomp])

def octB : C.Z d.obj e.obj :=
  d.squareZ e f (C.zid V) 0 (Deg.zero ..) (by simp [zid,zcomp])

theorem octA_i : C.comp (c.octA d).1 c.i.1 = C.comp d.i.1 g.1 := c.squareZ_i ..

theorem octA_j : C.comp (c.octA d).1 c.j = d.j := by
  rw [octA,squareZ_j]; simp [zid]

theorem octA_q : C.comp d.q (c.octA d).1 = c.q := by
  rw [octA,squareZ_q]; exact C.id_comp _

theorem octB_i : C.comp (d.octB e).1 d.i.1 = e.i.1 := by
  rw [octB,squareZ_i]; exact C.comp_id _

theorem octB_j : C.comp (d.octB e).1 d.j = C.comp e.j f.1 := by
  rw [octB,squareZ_j]; simp

section

variable (p : C.Cone (c.octA d))

private def collapse : C.Z p.obj e.obj :=
  p.outZ (d.octB e) (C.comp e.j c.p) (C.comp_deg e.j_deg c.p_deg) (by
    rw [C.d_comp _ e.j_deg,e.d_j,c.d_p]
    simp
    apply c.ext_out
    · rw [C.assoc (d.octB e).1,octA_i,← C.assoc _ d.i.1,octB_i]
      simp [C.assoc]
      rw [c.pi,c.qi]
      simp
    · rw [C.assoc (d.octB e).1,octA_j,octB_j]
      simp [C.assoc]
      rw [c.pj,c.qj]
      simp)

private def face : C.Z e.obj p.obj :=
  e.outZ (C.zcomp p.i d.i) (C.comp p.j c.i.1) (C.comp_deg p.j_deg c.i.2.1) (by
    rw [C.d_comp _ p.j_deg,p.d_j,c.i.2.2,C.assoc,octA_i]
    simp [zcomp,C.assoc])

private theorem face_collapse :
    C.π (face c d e p) ≫ C.π (collapse c d e p) = 𝟙 _ := by
  rw [← C.π_zcomp,← C.π_zid]
  apply congrArg C.π
  apply Subtype.ext
  dsimp only [zcomp,zid,face,collapse]
  apply e.ext_out
  · erw [C.assoc,outZ_i]
    dsimp only [zcomp]
    rw [← C.assoc,outZ_i,octB_i,C.id_comp]
  · erw [C.assoc,outZ_j,← C.assoc,outZ_j,C.assoc,c.pi,C.comp_id,C.id_comp]

private def null : C.hom d.obj p.obj := C.comp p.j (C.comp c.j d.q)

private theorem null_deg : Deg (-1) (null c d p) :=
  C.comp_deg p.j_deg (C.comp_deg c.j_deg d.q_deg)

private theorem d_null : (C.hom _ _).d (null c d p) =
    p.i.1 - C.comp (face c d e p).1 (d.octB e).1 := by
  rw [null,C.d_comp _ p.j_deg,C.d_comp _ c.j_deg,p.d_j,c.d_j,d.d_q,C.assoc,
    ← C.assoc _ c.j,octA_j]
  simp
  apply d.ext_out
  · rw [map_sub,LinearMap.sub_apply,C.assoc (face ..).1,octB_i,face,outZ_i]
    simp [C.assoc,d.qi,zcomp]
  · rw [map_sub,LinearMap.sub_apply,C.assoc (face ..).1,octB_j,
      ← C.assoc _ e.j,face,outZ_j]
    simp [C.assoc,d.qj,sub_eq_add_neg]

private theorem null_octA : C.comp (null c d p) (c.octA d).1 =
    p.j - C.comp (face c d e p).1 (C.comp e.j c.p) := by
  rw [null,C.assoc,C.assoc,octA_q,← C.assoc _ e.j,face,outZ_j,C.assoc,
    eq_sub_iff_add_eq,← map_add,add_comm,c.total,C.comp_id]

private theorem collapse_face :
    C.π (collapse c d e p) ≫ C.π (face c d e p) = 𝟙 _ := by
  symm
  rw [← C.π_zcomp,← C.π_zid,C.π_eq_iff]
  refine ⟨C.comp (null c d p) p.p,C.comp_deg (null_deg ..) p.p_deg,?_⟩
  rw [C.d_comp _ (null_deg ..),d_null c d e,p.d_p,map_neg,← C.assoc (null ..),null_octA c d e]
  dsimp only [zcomp,zid,collapse,outZ]
  rw [← p.total]
  simp [C.assoc]
  abel

end


theorem octTri [Stable C] :
    C.FullTri (C.π (c.octA d)) (C.π (d.octB e)) (e.boundary ≫ C.S.map (C.π c.i)) := by
  let p := C.cone (c.octA d)
  refine ⟨_,p,⟨_,_,collapse_face c d e p,face_collapse c d e p⟩,rfl,π_outZ ..,?_⟩
  change C.π (collapse c d e p) ≫ _ = _
  rw [e.boundary_nat p c.i (face c d e p),← Category.assoc,collapse_face,Category.id_comp]
  unfold face
  apply e.ext_out
  · rw [C.assoc,outZ_i,C.assoc,e.qi]
    dsimp only [zcomp]
    rw [← C.assoc,p.qi]
    simp
  · rw [C.assoc,outZ_j,C.assoc c.i.1,e.qj,← C.assoc,p.qj,C.id_comp,C.comp_id]

end Cone

end DGCat
end OAI.NumberTheory.Langlands.DG
