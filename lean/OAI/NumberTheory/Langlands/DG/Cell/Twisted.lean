module

public import OAI.NumberTheory.Langlands.DG.Cell.Limit
public import OAI.NumberTheory.Langlands.DG.Diagram

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {i j : K.Obj → C.Obj}

def twist (x : K.Co C i i) (y : K.Co C j j) (n : ℤ) (p : K.Co C i j) :
    K.Co C i j :=
  (K.Co C i j).d p + conv y p - sign n • conv p x

variable {x : K.Co C i i} {y : K.Co C j j} {p : K.Co C i j} {n : ℤ}

theorem Arrives.twisted {xs ys ps}
    (hx : Arrives 1 xs x) (hy : Arrives 1 ys y)
    (hp : Arrives n ps p) :
    Arrives (n+1) (fun k => twist (xs k) (ys k) n (ps k)) (twist x y n p) := by
  have h := hy.prod hp
  rw [add_comm] at h
  exact (hp.diff.add h).sub ((hp.prod hx).smul _)

theorem deg_twist (hx : Deg 1 x) (hy : Deg 1 y) (hp : Deg n p) :
    Deg (n+1) (twist x y n p) :=
  (Arrives.twisted (.const hx) (.const hy) (.const hp)).deg

theorem twist_point (hx : Reduced x) (hy : Reduced y) (hp : Deg n p) (b) :
    val (twist x y n p) (K.point b) = (C.hom _ _).d (val p (K.point b)) := by
  unfold twist
  rw [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      val_d hp,conv_point,conv_point,hx _,hy _,K.d_point]
  simp


theorem Ready.twisted {S : Zone K} {l k} {a : K.edge l k} {t} (H : Ready S t a)
    (hx : Deg 1 x) (rx : Reduced x) (ry : Reduced y) (hp : Deg n p) (np : Null S p) :
    val (twist x y n p) a = (C.hom _ _).d (val p a) := by
  unfold twist
  rw [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      H.diff hp np,H.left_zero hx np rx,H.right_zero hp np ry,smul_zero,add_zero,sub_zero]

end Cell
end OAI.NumberTheory.Langlands.DG
