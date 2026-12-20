module
public import OAI.NumberTheory.EllipticRank.Rebase.Mount

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.HX.Obj

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z W : C.Obj}

theorem dim_image_leak (f : X ⟶ₕ Y) (U : X.Sub) : (f.image U).dim = U.leak f.ker := by
  rw [Sub.leak,eq_sub_iff_add_eq',f.dim_inf_ker_add_image]

variable [C.Rolls]
variable {S : X.Sub} {T : Y.Sub} {p : S.obj ⟶ₕ Z} {q : T.obj ⟶ₕ W}
variable {f : X ⟶ₕ Y} {g : Z ⟶ₕ W} {B : G.R}

theorem Mounts.dim_drip (h : Mounts f g p q) (w : Wrap q B) (U : X.Sub) :
    (g.image (drip p U)).dim = (f.image (S ⊓ U)).leak (T.roll B) := by
  have e : T.inc.comp (f.subMap S T h.moves) = f.comp S.inc := by ext; simp
  rw [drip, ← Hom.image_comp, ← h.choose_spec, Hom.image_comp,dim_image_leak,
    w.ker, ← T.inc_injective.leak_image, ← Hom.image_comp, e,Hom.image_comp,
    Hom.image_preimage,Sub.inc_range,Hom.image_rollIm,Sub.inc_range]

theorem dim_crop {A m n k}
    (h : Mounts f g p q) (w : Wrap q B)
    (hx : X.Free (2*B) k) (hy : Y.Free (2*B) n)
    (a₀ : 0 ≤ A) (ab : A ≤ B)
    (s : S = X.rollIm A) (t : T = Y.rollIm A)
    {U : X.Sub} (u : U.Free (2*B) m) :
    (g.image (drip p U)).dim = ((f.image U).roll B).dim := by
  have d : T.roll B = Y.rollKer (B-A) := by
    rw [hy.ker,show 2*B-(B-A)=A+B by ring,t]
    exact Sub.roll_roll _ a₀ (a₀.trans ab)
  rw [h.dim_drip w, d,s,inf_comm,u.inf_rollIm hx,Hom.image_roll,Sub.leak,
    ← Sub.dim_roll, Sub.roll_roll _ a₀ (sub_nonneg.mpr ab),add_sub_cancel]

end OAI.NumberTheory.RankCircuits.Square
