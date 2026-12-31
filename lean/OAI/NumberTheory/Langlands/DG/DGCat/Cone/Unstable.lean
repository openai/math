module

public import OAI.NumberTheory.Langlands.DG.DGCat.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat.Cone

open CategoryTheory

variable {C : DGCat} {X Y} {f : C.Z X Y} (c : C.Cone f)

theorem iso_unipotent (d : C.Z c.obj c.obj) (l : C.π c.i ≫ C.π d = C.π c.i)
    (a : C.Z X X) (e : C.π a = 𝟙 _)
    (r : C.comp c.q d.1 = C.comp a.1 c.q) : IsIso (C.π d) := by
  refine FullTri.iso_unipotent _ l (fun x hx => ?_)
  obtain ⟨u,v,w,rfl⟩ := c.factor_q x hx
  obtain ⟨t,ht,p⟩ := C.π_eq_iff.mp (show C.π a = C.π (C.zid X) from e)
  rw [← C.π_zcomp,C.π_eq_iff]
  refine ⟨- C.comp u.1 (C.comp t c.q), (C.comp_deg u.2.1 (C.comp_deg ht c.q_deg)).neg,?_⟩
  change _ = C.comp v.1 d.1 - v.1
  rw [map_neg,C.d_comp _ u.2.1,C.d_comp _ ht,u.2.2,p,c.d_q,w,C.assoc,r]
  simp [zid]

variable {X' Y'} {f' : C.Z X' Y'} (c' : C.Cone f')

/-- Cone comparison without shifts. -/
theorem iso_square (d : C.Z c.obj c'.obj)
    (a : C.Z X X') (b : Y ≅ Y') (ha : IsIso (C.π a))
    (w : C.π f ≫ b.hom = C.π a ≫ C.π f')
    (l : C.π c.i ≫ C.π d = b.hom ≫ C.π c'.i)
    (r : C.comp c'.q d.1 = C.comp a.1 c.q) : IsIso (C.π d) := by

  obtain ⟨a',pa⟩ := C.π_surjective (inv (C.π a))
  obtain ⟨b',pb⟩ := C.π_surjective b.inv
  obtain ⟨t,ht,p⟩ := C.π_eq_iff.mp (show C.π (C.zcomp b' f') = C.π (C.zcomp f a') by
    rw [C.π_zcomp,C.π_zcomp,pa,pb,← cancel_epi (C.π a),IsIso.hom_inv_id_assoc,
      ← Category.assoc,← w,Category.assoc,b.hom_inv_id,Category.comp_id])
  let e := c'.squareZ c a' b' t ht p
  have l' : C.π c'.i ≫ C.π e = b.inv ≫ C.π c.i := by
    rw [← pb]
    exact π_outZ ..
  have r' : C.comp c.q e.1 = C.comp a'.1 c'.q := squareZ_q ..
  refine FullTri.two_prod _ (C.π e)
    (c.iso_unipotent (C.zcomp e d) ?_ (C.zcomp a' a) ?_ ?_)
    (c'.iso_unipotent (C.zcomp d e) ?_ (C.zcomp a a') ?_ ?_)
  · rw [C.π_zcomp,← Category.assoc,l,Category.assoc,l',b.hom_inv_id_assoc]
  · rw [C.π_zcomp,pa,IsIso.hom_inv_id]
  · dsimp only [zcomp]
    rw [← C.assoc,r',C.assoc,r,C.assoc]
  · rw [C.π_zcomp,← Category.assoc,l',Category.assoc,l,b.inv_hom_id_assoc]
  · rw [C.π_zcomp,pa,IsIso.inv_hom_id]
  · dsimp only [zcomp]
    rw [← C.assoc,r,C.assoc,r',C.assoc]

end DGCat.Cone
end OAI.NumberTheory.Langlands.DG
