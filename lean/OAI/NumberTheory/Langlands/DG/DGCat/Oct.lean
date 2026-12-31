module

public import OAI.NumberTheory.Langlands.DG.DGCat.Tri.Small
public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.OctMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

variable [Stable C] {X Y Z U V W : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z}

section Oct

variable {i : Y ⟶ U} {j : Z ⟶ V} {k : Z ⟶ W}
  {p : U ⟶ C.S.obj X} {q : V ⟶ C.S.obj X} {r : W ⟶ C.S.obj Y}

/-- The octahedral axiom. -/
theorem FullTri.octahedral (tu : C.FullTri f i p) (tw : C.FullTri g k r)
    (tv : C.FullTri (f ≫ g) j q) :
    ∃ (a : U ⟶ V) (b : V ⟶ W), C.FullTri a b (r ≫ C.S.map i) ∧
      g ≫ j = i ≫ a ∧ a ≫ q = p ∧ j ≫ b = k ∧ q ≫ C.S.map f = b ≫ r := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  obtain ⟨g,rfl⟩ := C.π_surjective g
  rw [← C.π_zcomp] at tv
  let c := C.cone f
  let d := C.cone (C.zcomp g f)
  let e := C.cone g
  obtain ⟨u,rfl,hu⟩ := c.fullTri.compare tu
  obtain ⟨v,rfl,hv⟩ := d.fullTri.compare tv
  obtain ⟨w,rfl,hw⟩ := e.fullTri.compare tw
  refine ⟨u.inv ≫ C.π (c.octA d) ≫ v.hom, v.inv ≫ C.π (d.octB e) ≫ w.hom,
    (c.octTri d e).of_iso' u v w (by simp) (by simp) ?_, ?_, ?_, ?_, ?_⟩

  · rw [← hw,C.S.map_comp]
    simp only [Category.assoc]
  · rw [Category.assoc (C.π c.i),u.hom_inv_id_assoc,← Category.assoc,
      ← Category.assoc,← C.π_zcomp,← C.π_zcomp]
    exact congrArg (fun x => C.π x ≫ v.hom) (Subtype.ext (c.octA_i d).symm)
  · rw [Category.assoc,Category.assoc,hv,
      ← c.boundary_nat d (C.zid X) (c.octA d) (c.squareZ_q ..),
      C.π_zid,C.S.map_id,Category.comp_id,← hu,u.inv_hom_id_assoc]
  · rw [Category.assoc,v.hom_inv_id_assoc,← Category.assoc,← C.π_zcomp]
    exact congrArg (fun x => C.π x ≫ w.hom) (Subtype.ext (d.octB_i e))
  · rw [Category.assoc,Category.assoc,hw,
      ← d.boundary_nat e f (d.octB e) (d.squareZ_q ..),← hv,Category.assoc,v.inv_hom_id_assoc]

theorem Tri.oct (tu : C.Tri f i) (tw : C.Tri g k) (tv : C.Tri (f ≫ g) j) :
    ∃ (a : U ⟶ V) (b : V ⟶ W), C.Tri a b ∧ g ≫ j = i ≫ a ∧ j ≫ b = k := by
  obtain ⟨_,tu⟩ := tu.full
  obtain ⟨_,tw⟩ := tw.full
  obtain ⟨_,tv⟩ := tv.full
  obtain ⟨a,b,t,h,_,k,_⟩ := tu.octahedral tw tv
  exact ⟨a,b,t.tri,h,k⟩

end Oct

attribute [local instance] shiftF_equivalence

theorem Tri.coct {i : U ⟶ X} {j : V ⟶ X} {k : W ⟶ Y}
    (tu : C.Tri i f) (tw : C.Tri k g) (tv : C.Tri j (f ≫ g)) :
    ∃ (a : U ⟶ V) (b : V ⟶ W), C.Tri a b ∧ a ≫ j = i ∧ j ≫ f = b ≫ k := by
  obtain ⟨_,tu⟩ := tu.full
  obtain ⟨_,tw⟩ := tw.full
  obtain ⟨_,tv⟩ := tv.full
  obtain ⟨a,b,t,_,h,_,l⟩ := tu.rotate'.octahedral tw.rotate' tv.rotate'
  obtain ⟨a,rfl⟩ := C.S.map_surjective a
  obtain ⟨b,rfl⟩ := C.S.map_surjective b
  exact ⟨a,b,t.tri.reflect_shift,C.S.map_injective (by simpa using h),
    C.S.map_injective (by simpa using l)⟩

end DGCat
end OAI.NumberTheory.Langlands.DG
