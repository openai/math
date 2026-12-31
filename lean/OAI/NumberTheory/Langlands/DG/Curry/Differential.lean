module

public import OAI.NumberTheory.Langlands.DG.Curry.Comp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


def shiftElem (s : Diag L D) : (L ⤇ D).hom s s :=
  co.symm s.tau

theorem co_shiftElem (s : Diag L D) : co (shiftElem s) = s.tau :=
  co.apply_symm_apply _

theorem deg_shiftElem (s : Diag L D) : Deg 1 (shiftElem s) := by
  apply deg_co_iff.mp
  rw [co_shiftElem]
  exact s.deg

theorem d_shiftElem (s : Diag L D) :
    ((L ⤇ D).hom _ _).d (shiftElem s) = (L ⤇ D).comp (shiftElem s) (shiftElem s) := by
  apply co.injective
  rw [co_d (deg_shiftElem s),co_comp,co_shiftElem,s.eqn,sign_one,neg_smul,one_smul,
      sub_neg_eq_add,zero_add]

variable (f) in
def offset : Two f f :=
  K.vertexCo _ _ _ (fun i => shiftElem (f i)) 1 (fun _ => deg_shiftElem _)

theorem offset_deg : Deg 1 (offset f) := K.vertexCo_deg ..

variable (f) in
theorem offset_pt (i) : val (offset f) (K.point i) = shiftElem (f i) :=
  K.vertexCo_pt ..

variable (f) in
theorem offset_ker {i k} {a : K.edge i k} (ha : K.eps a = 0) :
    val (offset f) a = 0 :=
  K.vertexCo_ker _ _ _ _ ha

variable (f) in
theorem offset_left (p : Two g f) {i k} (a : K.edge i k) :
    val (conv (offset f) p) a = (L ⤇ D).comp (shiftElem (f k)) (val p a) :=
  val_vertex_conv ..

variable (f) in
theorem offset_right (p : Two f g) {i k} (a : K.edge i k) :
    val (conv p (offset f)) a =
      (L ⤇ D).comp (val p ((K.edge _ _).signs 1 a)) (shiftElem (f i)) :=
  val_conv_vertex ..

variable (f) in
theorem d_offset : (Two f f).d (offset f) = conv (offset f) (offset f) := by
  apply ext_co
  intro i k a
  induction a using K.edge_induction with
  | add _ _ _ _ h k => rw [map_add,h,k,map_add]
  | point i q =>
    rw [map_smul,map_smul,val_d offset_deg,offset_left,offset_pt,
      offset_ker _ (K.eps_d _),smul_zero,sub_zero,d_shiftElem]
  | ker _ _ _ _ _ ha =>
    rw [val_d offset_deg,offset_left,offset_ker _ ha,
      offset_ker _ (K.eps_d _),map_zero,smul_zero,sub_zero,map_zero]

def bareD (n : ℤ) (p : Two f g) : Two f g :=
  (Two f g).d p - conv (offset g) p + sign n • conv p (offset f)

theorem co_bare {n} {p : Two f g} (hp : Deg n p)
    {i k} {a : K.edge i k} {r} (ha : Deg r a) :
    co (val (bareD n p) a) =
      (L.Co D _ _).d (co (val p a)) - sign n • co (val p ((K.edge _ _).d a)) := by
  unfold bareD
  rw [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    val_d hp,offset_left,offset_right,Gr.signs_apply _ ha,one_mul,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,← sign_add]

  rw [map_add,map_sub,map_sub,map_smul,map_smul,co_comp,co_comp,co_shiftElem,co_shiftElem,
    co_d (hp.val ha)]
  abel

theorem d_flat {n} {p : Two f g} (hp : Deg n p) :
    (One f g).d (flat p) = flat (bareD n p) := by
  refine pair_ext ?_
  intro i k j l a x
  induction a using Gr.induction with
  | add _ _ h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add]
  | pure r a ha =>
    rw [val_d (deg_flat.mpr hp),flat_pair,d_pair x ha,map_add,map_smul,flat_pair,flat_pair,
      flat_pair,← val_co _ _ (val (bareD n p) a),co_bare hp ha,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,val_d (deg_co_iff.mpr (hp.val ha)),
      val_co,val_co,val_co,smul_add,smul_smul,sign_add]
    abel


def total (p : Two f f) : One f f := flat (offset f + p)

theorem total_deg {p : Two f f} : Deg 1 (total p) ↔ Deg 1 p := by
  rw [total,deg_flat]
  exact ⟨fun h => by simpa using h.sub offset_deg, offset_deg.add⟩

theorem total_equation {p : Two f f} (hp : Deg 1 p) :
    Equation (total p) ↔ Equation p := by
  have e : bareD 1 (offset f + p) + conv (offset f + p) (offset f + p) =
      (Two f f).d p + conv p p := by
    rw [bareD,map_add,d_offset]
    simp only [map_add,LinearMap.add_apply,sign_one,neg_smul,one_smul]
    abel
  unfold Equation total
  rw [d_flat (offset_deg.add hp), ← flat_conv,← map_add,e]
  exact (map_eq_zero_iff _ flat.injective)

theorem flat_twist (x : Two f f) (y : Two g g) {n} {p : Two f g} (hp : Deg n p) :
    (One f g).d (flat p) + conv (total y) (flat p) - sign n • conv (flat p) (total x) =
    flat ((Two f g).d p + conv y p - sign n • conv p x) := by
  unfold total
  rw [d_flat hp, ← flat_conv,← flat_conv,← map_smul,← map_add,← map_sub]
  apply congrArg
  rw [bareD,map_add,LinearMap.add_apply,map_add,smul_add]
  abel

end Curry
end OAI.NumberTheory.Langlands.DG
