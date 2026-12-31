module

public import OAI.NumberTheory.Langlands.DG.Cell.Twisted

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {x y : K.Obj → C.Obj}

/-- Curvature/error of the MC equation. -/
def curve (p : K.Co C x x) : K.Co C x x :=
  (K.Co C x x).d p + conv p p

variable {p : K.Co C x x} {q : K.Co C y y} {r : K.Co C x y}

theorem Arrives.curved {ps} (h : Arrives 1 ps p) :
    Arrives 2 (fun i => curve (ps i)) (curve p) :=
  h.diff.add (h.prod h)

theorem deg_curve (h : Deg 1 p) : Deg 2 (curve p) := (Arrives.const h).curved.deg

theorem reduced_curve (hp : Deg 1 p) (e : Reduced p) : Reduced (curve p) :=
  fun i => by
    rw [curve,map_add,LinearMap.add_apply,val_d hp,K.d_point,conv_point,e _]
    simp

theorem bianchi (h : Deg 1 p) : twist p p 2 (curve p) = 0 := by
  have s : sign 2 = 1 := (sign_add 1 1).trans (by simp)
  rw [twist,s,one_smul,curve,map_add,d_conv _ h,Ch.dd,sign_one,neg_smul,one_smul,
      map_add,map_add,LinearMap.add_apply,conv_assoc]
  abel

theorem square (hr : Deg 0 r) (hq : Deg 1 q) (p) :
    twist p q 1 (twist p q 0 r) = conv (curve q) r - conv r (curve p) := by
  rw [twist,twist,sign_zero,sign_one,neg_smul,one_smul,one_smul,map_sub,map_add,
      d_conv _ hq,d_conv _ hr,curve,curve,Ch.dd]
  simp only [sign_zero,sign_one,neg_smul,one_smul,map_add,map_sub,
    LinearMap.sub_apply,LinearMap.add_apply]

  repeat rw [conv_assoc]
  abel

theorem twist_variation (p p' : K.Co C x x) (q q' : K.Co C y y)
    (r v : K.Co C x y) :
    twist p q 0 r - twist p' q' 0 (r-v) =
    conv (q-q') r - conv r (p-p') + twist p' q' 0 v := by
  simp only [twist,sign_zero,one_smul,map_sub,LinearMap.sub_apply]
  abel

theorem curve_variation (p u : K.Co C x x) :
    curve p - curve (p-u) = twist (p-u) p 1 u := by
  simp only [curve,twist,sign_one,neg_smul,one_smul,map_sub,LinearMap.sub_apply]
  abel

namespace Ready

variable {S : Zone K} {i j} {a : K.edge i j} {t} (H : Ready S t a)
include H

theorem curve_cycle (hp : Deg 1 p) (rp : Reduced p) (np : Null S (curve p)) :
    (C.hom _ _).d (val (curve p) a) = 0 := by
  rw [← H.twisted hp rp rp (deg_curve hp) np,bianchi hp,map_zero,LinearMap.zero_apply]

theorem curve_sub (hp : Deg 1 p) (rp : Reduced p)
    {u} (hu : Deg 1 u) (nu : Null S u) :
    val (curve p) a - val (curve (p-u)) a = (C.hom _ _).d (val u a) := by
  rw [← LinearMap.sub_apply,← map_sub,curve_variation,H.twisted (hp.sub hu) _ rp hu nu]
  intro k
  rw [map_sub,LinearMap.sub_apply,rp _,H.reduced nu _,sub_zero]

end Ready

end Cell
end OAI.NumberTheory.Langlands.DG
