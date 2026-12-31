module

public import OAI.NumberTheory.Langlands.DG.Curry.Flat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


theorem val_co (start stop : Diag L D) (x : (L ⤇ D).hom start stop) {j l} (y : L.edge j l) :
    val (co x) y = eval x y := rfl

variable (q : Two g h) (p : Two f g) {n : ℤ}

local notation "ladd" => LinearMap.map_add
local notation "lsmul" => LinearMap.map_smul
local notation "lzero" => LinearMap.map_zero

theorem cross_inner (n : ℤ) {i s k} {a : K.edge s k} {b : K.edge i s}
    {r t} (ha : Deg r a) (hb : Deg t b) {j l} (z : L.duo j l) :
    sign (n*r) • cross (n+t) (co (val q a)) (co (val p b)) j l z =
    cross n (flat q) (flat p) (i,j) (k,l) (shuffle K L (K.join a b) z) := by
  induction z using Gr.duo_induction with
  | zero => rw [lzero,smul_zero,lzero,lzero]
  | add _ _ h k => rw [ladd,smul_add,h,k,ladd,ladd]
  | join _ u x hx _ y _ =>
    rw [cross_join,Gr.signs_apply _ hx, lsmul,lsmul,LinearMap.smul_apply,
      val_co,val_co,shuffle_join hb hx,lsmul,cross_join,Gr.signs_apply _ (ha.pair hx),
      lsmul,lsmul,LinearMap.smul_apply,flat_pair,flat_pair,
      smul_smul,smul_smul,← sign_add,← sign_add,
      show n*r+(n+t)*u = t*u+n*(r+u) by ring]


theorem cross_outer (hp : Deg n p) {i k} (z : K.duo i k) {j l} (x : L.edge j l) :
    eval (cross n q p i k z) x =
    cross n (flat q) (flat p) (i,j) (k,l) (shuffle K L z (L.delta x)) := by
  induction z using Gr.duo_induction with
  | zero => rw [lzero,lzero,LinearMap.zero_apply,lzero,LinearMap.zero_apply,lzero]
  | add _ _ h k =>
    rw [ladd,ladd,LinearMap.add_apply,h,k,ladd,LinearMap.add_apply,ladd]
  | join _ r a ha t b hb =>
    rw [cross_join,Gr.signs_apply _ ha,lsmul,lsmul,LinearMap.smul_apply,
      lsmul,LinearMap.smul_apply,eval_comp _ (hp.val hb),cross_inner _ _ _ ha hb]

theorem flat_conv :
    flat (conv q p) = conv (flat q) (flat p) := by
  induction p using Gr.induction with
  | add _ _ h k => rw [ladd,map_add,h,k,map_add,ladd]
  | pure n p hp =>
    refine pair_ext fun a x => ?_
    rw [flat_pair,val_conv _ hp,cross_outer _ _ hp,val_conv _ (deg_flat.mpr hp),delta_pair]

theorem flat_unit (f : K.Obj → Diag L D) :
    flat (K.unitCo _ f) = (K.tensor L).unitCo D (vertices f) := by
  obtain ⟨p,h⟩ := (flat (f := f) (g := f)).surjective ((K.tensor L).unitCo D _)
  have e := flat_conv (K.unitCo _ _) p
  rw [unit_conv,h,conv_unit] at e
  exact e.symm

end Curry
end OAI.NumberTheory.Langlands.DG
