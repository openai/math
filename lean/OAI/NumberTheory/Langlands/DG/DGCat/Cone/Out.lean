module

public import OAI.NumberTheory.Langlands.DG.DGCat.FullTri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

namespace Cone

variable {X Y T} {f : C.Z X Y} (c : C.Cone f)

theorem d_p : (C.hom _ _).d c.p = -C.comp f.1 c.q := by
  apply c.ext_out
  · have e := C.d_comp c.i.1 c.p_deg
    rw [c.pi,C.d_id,c.i.2.2,map_zero,smul_zero,add_zero] at e
    rw [← e,map_neg,LinearMap.neg_apply,C.assoc,c.qi,map_zero,neg_zero]
  · have e := C.d_comp c.j c.p_deg
    rw [c.pj,map_zero,c.d_j,sign_zero,one_smul,← C.assoc,c.pi,C.id_comp] at e
    rw [map_neg,LinearMap.neg_apply,C.assoc,c.qj,C.comp_id]
    exact eq_neg_of_add_eq_zero_left e.symm

/-- A map out of a cone is closed iff its restriction and defining homotopy are. -/
def outZ (a : C.Z Y T) (b : C.hom X T) (hb : Deg (-1) b)
    (h : (C.hom _ _).d b = C.comp a.1 f.1) : C.Z c.obj T :=
  ⟨C.comp a.1 c.p + C.comp b c.q,
    Deg.add (show Deg 0 _ from C.comp_deg a.2.1 c.p_deg) (C.comp_deg hb c.q_deg), by
      show (C.hom _ _).d _ = 0
      rw [map_add,C.d_comp _ a.2.1,C.d_comp _ hb,h,a.2.2,c.d_p,c.d_q,C.assoc]
      simp⟩

section
variable (a : C.Z Y T) (b : C.hom X T) (hb : Deg (-1) b)
  (h : (C.hom _ _).d b = C.comp a.1 f.1)

theorem outZ_i : C.comp (c.outZ a b hb h).1 c.i.1 = a.1 := by
  simp [outZ,C.assoc,c.pi,c.qi]

theorem outZ_j : C.comp (c.outZ a b hb h).1 c.j = b := by
  simp [outZ,C.assoc,c.pj,c.qj]

theorem π_outZ : C.π c.i ≫ C.π (c.outZ a b hb h) = C.π a := by
  rw [← C.π_zcomp]
  exact congrArg C.π (Subtype.ext (c.outZ_i ..))

end

theorem factor_q (x : c.obj ⟶ T) (h : C.π c.i ≫ x = 0) :
    ∃ a : (C.hom X T).cycles (-1), ∃ b : C.Z c.obj T,
      b.1 = C.comp a.1 c.q ∧ x = C.π b := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rw [← C.π_zcomp, ← map_zero C.π] at h
  obtain ⟨t,ht,e⟩ := C.π_eq_iff.mp h
  change _ = C.comp x.1 c.i.1 - 0 at e
  rw [sub_zero] at e
  let a := C.comp x.1 c.j - C.comp t f.1
  have ha : Deg (-1) a := Deg.sub (C.comp_deg x.2.1 c.j_deg) (C.comp_deg ht f.2.1)
  have za : (C.hom _ _).d a = 0 := by
    rw [map_sub,C.d_comp _ x.2.1,C.d_comp _ ht,x.2.2,c.d_j,e,f.2.2,C.assoc]
    simp
  let b : C.Z c.obj T := ⟨C.comp a c.q,C.comp_deg ha c.q_deg, by
    show (C.hom _ _).d _ = 0
    rw [C.d_comp _ ha,za,c.d_q]; simp⟩
  refine ⟨⟨a,ha,za⟩,b,rfl,C.π_eq_iff.mpr ⟨C.comp t c.p,C.comp_deg ht c.p_deg,?_⟩⟩
  rw [C.d_comp _ ht,e,c.d_p]
  change _ = x.1 - C.comp a c.q
  dsimp only [a]
  rw [map_sub,LinearMap.sub_apply,C.assoc,C.assoc,C.assoc]
  have e' : C.comp x.1 (C.comp c.i.1 c.p) = x.1 - C.comp x.1 (C.comp c.j c.q) :=
    eq_sub_iff_add_eq.mpr (by rw [← map_add,c.total,C.comp_id])
  rw [e']
  simp [sub_eq_add_neg,add_assoc]
  exact add_comm _ _

theorem factor [Stable C] (x : c.obj ⟶ T) (h : C.π c.i ≫ x = 0) :
    ∃ y, c.boundary ≫ y = x := by
  obtain ⟨⟨a,ha,za⟩,b,w,rfl⟩ := c.factor_q x h
  let s := C.shift X 1
  let y : C.Z s.obj T := ⟨C.comp a s.from_,C.comp_deg ha s.from_deg, by
    show (C.hom _ _).d _ = 0
    rw [C.d_comp _ ha,za,s.d_from]; simp⟩
  refine ⟨C.π y,?_⟩
  rw [boundary,← C.π_zcomp]
  apply congrArg C.π
  apply Subtype.ext
  rw [w]
  change C.comp (C.comp a s.from_) (C.comp s.to_ c.q) = C.comp a c.q
  rw [C.assoc,← C.assoc s.from_,s.left_inv,C.id_comp]

end Cone

end DGCat
end OAI.NumberTheory.Langlands.DG
