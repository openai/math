module

public import OAI.NumberTheory.Langlands.DG.Diag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Shape Diag

variable {K : Shape} {D : DGCat}

namespace Diag

variable {f g : Diag K D}

theorem eval_eq (x : (K ⤇ D).hom f g) {i j} (a : K.edge i j) :
    eval x a = val (co x) a := rfl

@[simp] theorem eval_d_point (x : (K ⤇ D).hom f g) (i) :
    eval (((K ⤇ D).hom f g).d x) (K.point i) =
      (D.hom _ _).d (eval x (K.point i)) := by
  induction x using Gr.induction with
  | add _ _ h k => simp [h, k]
  | pure n x hx =>
    rw [eval_d hx,K.d_point,K.delta_point,cross_join,cross_join,
      Gr.signs_apply _ (K.deg_point i),mul_zero,sign_zero,one_smul,
      f.point,g.point]
    simp

end Diag

/-- Vertex evaluation. -/
@[instance_reducible]
def vert (D : DGCat) (i : K.Obj) : Strict (K ⤇ D) D where
  obj f := f.ob i
  map := {
    val := eval.flip (K.point i)
    deg := fun hx => by simpa using deg_eval hx (K.deg_point i)
    d := fun x => (eval_d_point x i).symm }
  map_id f := by
    change eval ((K ⤇ D).id f) (K.point i) = _
    rw [eval_eq,co_id,unit_pt]
  map_comp y x := by
    change eval ((K ⤇ D).comp y x) (K.point i) =
      D.comp (eval y (K.point i)) (eval x (K.point i))
    rw [eval_eq,eval_eq,eval_eq,co_comp,conv_point]

theorem vert_map {f g : Diag K D} (x : (K ⤇ D).hom f g) (i) :
    (vert D i).map x = eval x (K.point i) := rfl

namespace DGCat.Obj

variable (f : Diag K D) {i j : K.Obj} {a : K.edge i j}

def armZ (h : K.Arrow a) : D.Z (f.ob i) (f.ob j) :=
  ⟨f.on a, f.deg_on h.deg, by
    have e := f.on_d a
    rw [h.d,h.delta,map_add,cross_join,cross_join,Gr.signs_apply _ (K.deg_point j),
      mul_zero,sign_zero,one_smul,f.point,f.point] at e
    simpa using e⟩

def arm (h : K.Arrow a) : f.ob i ⟶ f.ob j := D.π (f.armZ h)

theorem arm_isIso (h : K.marked a) : IsIso (f.arm (K.arrow h)) := by
  obtain ⟨x,xe,hx⟩ := f.mark a h
  have : x = f.armZ (K.arrow h) := Subtype.ext xe
  subst x
  exact hx

end DGCat.Obj

namespace Diag

variable {f g : Diag K D} {i j : K.Obj} {a : K.edge i j}

theorem eval_d_arrow {n} {x : (K ⤇ D).hom f g} (hx : Deg n x) (h : K.Arrow a) :
    eval (((K ⤇ D).hom f g).d x) a =
      (D.hom _ _).d (eval x a) +
        sign n • D.comp (g.on a) ((vert D i).map x) -
        sign n • D.comp ((vert D j).map x) (f.on a) := by
  rw [eval_d hx,h.d,h.delta,map_add,map_add,cross_join,cross_join,cross_join,cross_join,
    Gr.signs_apply _ (K.deg_point j),Gr.signs_apply _ (K.deg_point j),Gr.signs_apply _ h.deg]
  simp [f.point,g.point]
  rfl

@[reassoc] theorem arm_naturality (η : f ⟶ g) (h : K.Arrow a) :
    f.arm h ≫ (vert D j).h.map η = (vert D i).h.map η ≫ g.arm h := by
  obtain ⟨x,rfl⟩ := (K ⤇ D).π_surjective η
  rw [Strict.h_map_π,Strict.h_map_π,DGCat.Obj.arm,DGCat.Obj.arm,← D.π_zcomp,← D.π_zcomp]
  apply D.π_eq_iff.mpr
  refine ⟨eval x.1 a, deg_eval x.2.1 h.deg, ?_⟩
  have e := eval_d_arrow x.2.1 h
  rw [x.2.2,map_zero,LinearMap.zero_apply,sign_zero,one_smul,one_smul] at e
  exact eq_sub_of_add_eq (sub_eq_zero.mp e.symm)

/-- Natural transformation of vertex functors. -/
def armNat (D : DGCat) (h : K.Arrow a) : (vert D i).h ⟶ (vert D j).h where
  app f := f.arm h
  naturality _ _ η := (arm_naturality η h).symm

end Diag
end OAI.NumberTheory.Langlands.DG
