module

public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Out

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat.Cone

/-!
Perturbing f to F and twisting by α and β. Perturb the cone by
`i β p + (i (F-f) - j α) q`.
-/

variable {C : DGCat} {X Y} {f : C.Z X Y} (c : C.Cone f)
  (α : C.hom X X) (β : C.hom Y Y) (F : C.hom X Y)

def perturb : C.hom c.obj c.obj :=
  C.comp (C.comp c.i.1 β) c.p +
    C.comp (C.comp c.i.1 (F - f.1) - C.comp c.j α) c.q

theorem perturb_deg (dα : Deg 1 α) (dβ : Deg 1 β) (dF : Deg 0 F) :
    Deg 1 (c.perturb α β F) := by
  have d : Deg 0 (C.comp c.i.1 (F - f.1) - C.comp c.j α) :=
    Deg.sub (C.comp_deg c.i.2.1 (dF.sub f.2.1)) (C.comp_deg c.j_deg dα)
  exact Deg.add (C.comp_deg (C.comp_deg c.i.2.1 dβ) c.p_deg) (C.comp_deg d c.q_deg)

theorem perturb_i : C.comp (c.perturb α β F) c.i.1 = C.comp c.i.1 β := by
  simp [perturb,C.assoc,c.pi,c.qi]

theorem perturb_j :
    C.comp (c.perturb α β F) c.j = C.comp c.i.1 (F - f.1) - C.comp c.j α := by
  simp [perturb,C.assoc,c.pj,c.qj]

theorem perturb_MC (dα : Deg 1 α) (dβ : Deg 1 β) (dF : Deg 0 F)
    (mα : (C.hom _ _).d α + C.comp α α = 0)
    (mβ : (C.hom _ _).d β + C.comp β β = 0)
    (mF : (C.hom _ _).d F + C.comp β F - C.comp F α = 0) :
    (C.hom _ _).d (c.perturb α β F) +
      C.comp (c.perturb α β F) (c.perturb α β F) = 0 := by
  rw [sub_eq_zero,← eq_sub_iff_add_eq] at mF
  have dt := c.perturb_deg α β F dα dβ dF
  apply c.ext_out
  · have e := C.d_comp c.i.1 dt
    rw [perturb_i,C.d_comp _ c.i.2.1,c.i.2.2] at e
    simp at e
    rw [map_add,LinearMap.add_apply,← e,C.assoc,perturb_i,← C.assoc,
      perturb_i,C.assoc,← map_add,mβ]
    simp
  · rw [map_add,LinearMap.add_apply,
      eq_sub_iff_add_eq.mpr (C.d_comp c.j dt).symm,C.assoc,
      perturb_j,c.d_j,map_sub,C.d_comp _ c.i.2.1,C.d_comp _ c.j_deg,c.i.2.2,c.d_j,
      map_sub (C.hom X Y).d,mF,f.2.2,eq_neg_of_add_eq_zero_left mα]
    simp only [map_sub, ← C.assoc,perturb_i,perturb_j]
    simp [C.assoc]
    abel

end DGCat.Cone

namespace DGCat.Cone

variable {C : DGCat} (X Y : C.Twist) (F : C.twist.Z X Y)
    {f : C.Z X.obj Y.obj} (c : C.Cone f)

@[instance_reducible]
def pertObj : C.Twist where
  obj := c.obj
  tau := c.perturb X.tau Y.tau F.1
  deg := c.perturb_deg _ _ _ X.deg Y.deg F.2.1
  eqn := c.perturb_MC _ _ _ X.deg Y.deg F.2.1 X.eqn Y.eqn (by
    let u : C.hom _ _ := F.1
    have du : Deg 0 u := F.2.1
    have e : twistD X Y u = 0 := F.2.2
    rwa [twistD_apply _ _ du,sign_zero,one_smul] at e)

@[instance_reducible]
def pertCone : C.twist.Cone F where
  obj := c.pertObj X Y F
  i := ⟨c.i.1,c.i.2.1,by
    change twistD Y (c.pertObj X Y F) c.i.1 = 0
    rw [twistD_apply _ _ (show Deg 0 c.i.1 from c.i.2.1)]
    dsimp only [pertObj]
    erw [c.i.2.2,perturb_i,zero_add,sign_zero,one_smul,sub_self]⟩
  p := c.p
  j := c.j
  q := c.q
  p_deg := c.p_deg
  j_deg := c.j_deg
  q_deg := c.q_deg
  d_j := by
    change twistD X (c.pertObj X Y F) c.j = C.comp c.i.1 F.1
    rw [twistD_apply _ _ c.j_deg]
    dsimp only [pertObj]
    erw [c.d_j,perturb_j,sign_neg,sign_one,neg_smul,one_smul,map_sub]
    abel
  pi := c.pi
  qj := c.qj
  pj := c.pj
  qi := c.qi
  total := c.total

end DGCat.Cone
end OAI.NumberTheory.Langlands.DG
