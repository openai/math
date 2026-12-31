module

public import OAI.NumberTheory.Langlands.DG.Cell.Curve

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

variable {C : DGCat} {x y : K.Obj → C.Obj}
  {p : K.Co C x x} {q : K.Co C y y} {i j : K.Obj} {a : K.edge i j}

theorem arrow_curve (h : K.Arrow a) (d : Deg 1 p) (r : Reduced p) :
    val (curve p) a = (C.hom _ _).d (val p a) := by
  rw [curve,map_add,LinearMap.add_apply,val_d d,h.d,val_conv _ d,h.delta,map_add,
    cross_join,cross_join,Gr.signs_apply _ (K.deg_point j),mul_zero,sign_zero,one_smul,
    r _,r _]
  simp

theorem arrow_twist (h : K.Arrow a) (dp : Deg 1 p) (rp : Reduced p)
    (rq : Reduced q) {l : K.Co C x y} (d : Deg 0 l) :
    val (twist p q 0 l) a = (C.hom _ _).d (val l a) +
      (C.comp (val q a) (val l (K.point i)) - C.comp (val l (K.point j)) (val p a)) := by
  rw [twist,sign_zero,one_smul,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
      val_d d,h.d,val_conv _ d,val_conv _ dp,h.delta,map_add,map_add]
  repeat rw [cross_join]
  rw [Gr.signs_apply _ (K.deg_point j),Gr.signs_apply _ (K.deg_point j),
    Gr.signs_apply _ h.deg,zero_mul,sign_zero,one_smul,zero_mul,sign_zero,one_smul,
    mul_zero,sign_zero,one_smul,rq _,rp _]
  simp only [map_zero,one_smul,LinearMap.zero_apply]
  abel


theorem arrow_square (h : K.Arrow a) (dp : Deg 1 p) (rp : Reduced p)
    (rq : Reduced q) {l : K.Co C x y} (d : Deg 0 l) (e : twist p q 0 l = 0)
    (v : ∀ i, C.Z (x i) (y i)) (pt : ∀ i, val l (K.point i) = (v i).1)
    {f : C.Z (x i) (x j)} (ef : val p a = f.1)
    {g : C.Z (y i) (y j)} (eg : val q a = g.1) :
    C.π f ≫ C.π (v j) = C.π (v i) ≫ C.π g := by
  have s := arrow_twist h dp rp rq d
  rw [e,map_zero,LinearMap.zero_apply,pt,pt,ef,eg] at s
  rw [← C.π_zcomp,← C.π_zcomp,C.π_eq_iff]
  refine ⟨val l a,d.val h.deg,?_⟩
  exact (eq_neg_of_add_eq_zero_left s.symm).trans (neg_sub ..)

end Cell
end OAI.NumberTheory.Langlands.DG
