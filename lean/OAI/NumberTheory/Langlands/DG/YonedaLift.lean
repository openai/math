module

public import OAI.NumberTheory.Langlands.DG.DGCat.Yoneda
public import OAI.NumberTheory.Langlands.DG.DGCat.SnocD
public import OAI.NumberTheory.Langlands.DG.Gr.SignInv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace YonedaLift

open Shape Diag Vec

variable {C : DGCat.{0}} (T : Enh C vec) {i j k : C.Obj}
  (x : (T.ob i).cycles 0)

def r : C.bar.edge i j →ₗ[ℚ] T.ob j := act.flip x.1 ∘ₗ T.on

theorem r_deg : OfDeg 1 (r T (j := j) x) := by
  intro n a ha
  have h := act_deg.mp (T.deg_on ha) x.2.1
  rw [add_zero] at h
  exact h

theorem d_r (a : C.bar.edge i j) :
    (T.ob j).d (r T x a) =
      -r T x ((C.bar.edge _ _).d a) -
      act (cross 1 T.tau T.tau i j (C.bar.delta a)) x.1 := by
  have key (f : vec.hom (T.ob i) (T.ob j)) :
      act ((vec.hom _ _).d f) x.1 = (T.ob j).d (act f x.1) := by
    induction f using Gr.induction with
    | add _ _ h h' =>
      rw [map_add,map_add,LinearMap.add_apply,h,h',map_add,LinearMap.add_apply,map_add]
    | pure _ _ h => rw [act_d h, x.2.2, map_zero, smul_zero, sub_zero]
  have h := congrArg (fun z => act z x.1) (T.on_d a)
  dsimp only at h
  rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,key,map_zero,
    LinearMap.zero_apply] at h
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_right_comm]
  exact h

def valLin : C.bar.edge j k →ₗ[ℚ] C.hom i j →ₗ[ℚ] T.ob k :=
  (LinearMap.llcomp ℚ _ _ _ (r T x)) ∘ₗ C.snoc ∘ₗ (C.bar.edge _ _).signs 1

theorem valLin_deg (n) (a : C.bar.edge j k) (ha : Deg n a) :
    OfDeg (0+n) (valLin T x a) := by
  intro m v hv
  have d : Deg n ((C.bar.edge _ _).signs 1 a) := by
    rw [Gr.signs_apply _ ha]; exact ha.smul _
  rw [show 0+n+m = 1+(n+(m-1)) by omega]
  exact r_deg T x (C.snoc_deg d hv)

def valVec : C.bar.edge j k →ₗ[ℚ] vec.hom (C.hom i j) (T.ob k) :=
  Gr.curry (valLin T x) 0 (valLin_deg T x)

theorem valVec_deg : OfDeg 0 (valVec T (j := j) (k := k) x) :=
  fun _ _ h => act_deg.mpr (valLin_deg T x _ _ h)

def lift : (C ⇉ vec).hom (C.y.obj i.op) T :=
  co.symm (mkCo (valVec T x) 0 (fun _ _ => valVec_deg T x))

theorem lift_deg : Deg 0 (lift T x) := by
  apply deg_co_iff.mp
  exact deg_co.mpr (fun {_ _} => valVec_deg T x)

theorem act_lift (a : C.bar.edge j k) (v : C.hom i j) :
    act (eval (lift T x) a) v =
      r T x (C.snoc ((C.bar.edge _ _).signs 1 a) v) := rfl

theorem cross_target (z : C.bar.duo j k) (v : C.hom i j) :
    act (cross 0 T.tau (co (lift T x)) j k z) v =
      act (cross 1 T.tau T.tau i k (C.snocDuo v ((C.bar.duo _ _).signs 1 z))) x.1 := by
  induction z using C.bar.join_induction with
  | add _ _ h h' =>
    rw [map_add,map_add,LinearMap.add_apply,h,h',map_add,map_add,map_add,map_add,
      LinearMap.add_apply]
  | join _ _ a _ _ b _ =>
    rw [cross_join,act_comp,Gr.signs_zero,C.bar.signs_join,C.snocDuo_join,cross_join,
      Gr.signs_signs,act_comp]
    exact congrArg _ (act_lift T x b v)

theorem cross_source (z : C.bar.duo j k) (v : C.hom i j) :
    act (cross 1 (co (lift T x)) (C.y.obj i.op).tau j k z) v = r T x (C.endMerge v z) := by
  induction z using C.bar.join_induction with
  | add _ _ h h' =>
    rw [map_add,map_add,LinearMap.add_apply,h,h',map_add,map_add]
  | join _ _ a _ _ b _ =>
    rw [cross_join,act_comp,C.endMerge_join]
    change act (eval (lift T x) ((C.bar.edge _ _).signs 1 a))
      (act ((C.y.obj i.op).on b) v) = _
    rw [C.y_on,act_lift,Gr.signs_signs]

theorem d_snoc_signs {n} {a : C.bar.edge j k} (ha : Deg n a) (v : C.hom i j) :
    (C.bar.edge _ _).d (C.snoc ((C.bar.edge _ _).signs 1 a) v) =
      - C.snoc ((C.bar.edge _ _).signs 1 ((C.bar.edge _ _).d a)) v -
        (sign n • C.snoc ((C.bar.edge _ _).signs 1 a) ((C.hom _ _).d v) +
          C.endMerge v (C.bar.delta a)) := by
  rw [Gr.signs_apply _ ha, one_mul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, C.d_snoc ha, smul_sub, smul_smul, sign_sq, one_smul,
    Gr.signs_apply _ ha.d, one_mul, sign_add, sign_one, mul_neg_one, map_smul,
    LinearMap.smul_apply, neg_smul, neg_neg, smul_smul, sign_sq, one_smul]

theorem cross_delta (a : C.bar.edge j k) (v : C.hom i j) :
    act (cross 1 T.tau T.tau i k (C.bar.delta (C.snoc ((C.bar.edge _ _).signs 1 a) v))) x.1 =
      act (cross 0 T.tau (co (lift T x)) j k (C.bar.delta a)) v := by
  rw [C.delta_snoc, map_add, cross_join,
    show val T.tau (C.bar.point i) = 0 from T.on_point i, map_zero, add_zero,
    C.bar.delta.map_signs, cross_target]

theorem d_lift : ((C ⇉ vec).hom _ _).d (lift T x) = 0 := by
  apply hom_ext
  intro j k a
  induction a using Gr.induction with
  | add _ _ h h' => rw [map_add,h,h',map_add]
  | pure n a ha =>
    rw [eval_d (lift_deg T x),sign_zero,one_smul,one_smul,map_zero,LinearMap.zero_apply]
    apply Vec.ext
    intro v
    rw [map_sub,map_add,map_sub,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.sub_apply,map_zero,LinearMap.zero_apply,act_d (deg_eval (lift_deg T x) ha),
      zero_add, cross_source, act_lift, d_r, cross_delta, d_snoc_signs ha,
      map_sub,map_neg,map_add,map_smul,act_lift,act_lift]
    rw [show ((C.y.obj i.op).ob j).d v = (C.hom i j).d v from rfl]
    abel

def cycle : (C ⇉ vec).Z (C.y.obj i.op) T := ⟨lift T x, lift_deg T x, d_lift T x⟩

theorem act_cycle (j : C.bar.Obj) (v : C.hom i j) :
    act ((vert vec j).map (cycle T x).1) v = act (T.on (C.single v)) x.1 := by
  change act (eval (lift T x) (C.bar.point j)) _ = _
  rw [act_lift, Gr.signs_apply _ (C.bar.deg_point j), mul_zero, sign_zero, one_smul, C.snoc_point]
  rfl

end YonedaLift
end OAI.NumberTheory.Langlands.DG
