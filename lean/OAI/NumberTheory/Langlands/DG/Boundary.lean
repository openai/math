module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.DegInd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Degree-free homotopy relation, to simplify calculations on cycles.
-/

variable {A B : Ch} {C : DGCat}

theorem Ch.d_project (A : Ch) (n) (x) :
    A.d (A.project n x) = A.project (n+1) (A.d x) := by
  induction x using Gr.induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | pure m _ hx =>
    by_cases h : n = m
    · subst m
      rw [Gr.project_eq hx,Gr.project_eq hx.d]
    · rw [Gr.project_zero hx h,map_zero,Gr.project_zero hx.d (by omega)]

/-- Equal modulo boundaries. -/
def Homotopic (x y : A) : Prop := ∃ t, A.d t = x - y

theorem Ch.π_eq_homotopic (A : Ch) (n) {x y} :
    A.π n x = A.π n y ↔ Homotopic x.1 y.1 := by
  refine (Submodule.Quotient.eq (A.boundaries n)).trans ?_
  rw [mem_boundaries]
  constructor
  · rintro ⟨t,-,e⟩
    exact ⟨t,e⟩
  · rintro ⟨t,e⟩
    exact ⟨_,Gr.project_deg _ t,by
      rw [d_project,e,sub_add_cancel,Gr.project_eq (Deg.sub x.2.1 y.2.1)]
      rfl⟩

theorem DGCat.π_eq_homotopic (C : DGCat) {X Y} {x y : C.Z X Y} :
    C.π x = C.π y ↔ Homotopic x.1 y.1 :=
  Ch.π_eq_homotopic _ _

theorem DGCat.d_comp_closed (C : DGCat) {X Y Z}
    (y : C.hom Y Z) {x : C.hom X Y} (dx : (C.hom _ _).d x = 0) :
    (C.hom _ _).d (C.comp y x) = C.comp ((C.hom _ _).d y) x := by
  induction y using Gr.induction with
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | pure _ _ hy => rw [d_comp _ _ hy,dx,map_zero,smul_zero,add_zero]

namespace Homotopic

variable {x y z : A}

@[refl] theorem refl (x : A) : Homotopic x x := ⟨0,by simp⟩

@[symm] theorem symm (h : Homotopic x y) : Homotopic y x := by
  obtain ⟨t,e⟩ := h
  exact ⟨-t,by rw [map_neg,e,neg_sub]⟩

@[trans] theorem trans (h : Homotopic x y) (k : Homotopic y z) : Homotopic x z := by
  obtain ⟨t,e⟩ := h
  obtain ⟨u,f⟩ := k
  exact ⟨t+u,by rw [map_add,e,f,sub_add_sub_cancel]⟩

theorem map (h : Homotopic x y) (f : Chain A B) : Homotopic (f x) (f y) := by
  obtain ⟨t,e⟩ := h
  exact ⟨f t,by rw [f.d,e,map_sub]⟩

variable {X Y Z : C.Obj} {a a' : C.hom X Y} {b b' : C.hom Y Z}

theorem pre (h : Homotopic b b') (da : (C.hom _ _).d a = 0) :
    Homotopic (C.comp b a) (C.comp b' a) := by
  obtain ⟨t,e⟩ := h
  exact ⟨C.comp t a,by rw [C.d_comp_closed t da,e,map_sub,LinearMap.sub_apply]⟩

theorem post (h : Homotopic a a') {n} (hb : Deg n b) (db : (C.hom _ _).d b = 0) :
    Homotopic (C.comp b a) (C.comp b a') := by
  obtain ⟨t,e⟩ := h
  exact ⟨sign n • C.comp b t,by
    rw [map_smul,C.d_comp _ hb,db,map_zero,LinearMap.zero_apply,
      zero_add,smul_smul,sign_sq,one_smul,e,map_sub]⟩

end Homotopic
end OAI.NumberTheory.Langlands.DG
