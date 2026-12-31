module

public import OAI.NumberTheory.Langlands.DG.Cell.Advance
public import OAI.NumberTheory.Langlands.DG.Shape.ConvUnit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {x y z : K.Obj → C.Obj}

def Null (S : Zone K) (p : K.Co C x y) : Prop :=
  ∀ ⦃i j⦄ ⦃a : K.edge i j⦄, a ∈ S i j → val p a = 0

def Van (p : K.Co C x y) : Zone K :=
  fun _ _ => LinearMap.ker (val p)

def Reduced (p : K.Co C x y) : Prop := ∀ i, val p (K.point i) = 0

theorem van_null (p : K.Co C x y) : Null (Van p) p := fun _ _ _ h => h

namespace Ready
variable {S : Zone K} {i j : K.Obj} {a : K.edge i j} {t} (H : Ready S t a)
  {p : K.Co C x y} {q : K.Co C y z} {n : ℤ}
include H

theorem diff (hp : Deg n p) (np : Null S p) :
    val ((K.Co C x y).d p) a = (C.hom _ _).d (val p a) := by
  rw [val_d hp, np H.low,smul_zero,sub_zero]

theorem left (hp : Deg n p) (nq : Null S q) :
    val (conv q p) a = sign (n*t) • C.comp (val q a) (val p (K.point i)) := by
  rw [val_conv q hp,PreShape.mod_reduced H.red,cross_join,cross_join,
      Gr.signs_apply _ (K.deg_point j),mul_zero,sign_zero,one_smul,nq (H.pt _),
      map_zero,LinearMap.zero_apply,zero_add,Gr.signs_apply _ H.deg,map_smul,map_smul]
  · rfl
  intro _ _ _ _ _ h _ s _ _ _
  rw [cross_join,Gr.signs_apply _ h,map_smul,nq s,smul_zero,map_zero]
  rfl


theorem right (q : K.Co C y z) (hp : Deg n p) (np : Null S p) :
    val (conv q p) a = C.comp (val q (K.point j)) (val p a) := by
  rw [val_conv q hp,PreShape.mod_reduced H.red,cross_join,cross_join,np (H.pt _),
      map_zero,add_zero,Gr.signs_apply _ (K.deg_point j),mul_zero,sign_zero,one_smul]
  intro _ _ _ _ _ _ _ _ _ _ s
  rw [cross_join,np s,map_zero]

theorem left_zero (hp : Deg n p) (nq : Null S q) (rp : Reduced p) :
    val (conv q p) a = 0 := by rw [H.left hp nq,rp _,map_zero,smul_zero]

theorem right_zero (hp : Deg n p) (np : Null S p) (rq : Reduced q) :
    val (conv q p) a = 0 := by rw [H.right q hp np,rq _,map_zero,LinearMap.zero_apply]

theorem reduced (np : Null S p) : Reduced p := fun _ => np (H.pt _)

end Ready

end Cell
end OAI.NumberTheory.Langlands.DG
