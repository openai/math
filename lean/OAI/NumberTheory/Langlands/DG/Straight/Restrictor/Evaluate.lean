module

public import OAI.NumberTheory.Langlands.DG.Straight.Restrictor.Key
public import OAI.NumberTheory.Langlands.DG.Sign

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Straight

open DGCat Diag Shape Vec

variable {C : DGCat.{0}}


namespace Restrictor

variable (X : Enh C vec) (i j : C.Obj)

def feed (m : ℤ) :
    (C ⇉ vec).hom (C.y.obj i.op) X →ₗ[ℚ] C.bar.edge i j →ₗ[ℚ] X.ob j :=
  let app : vec.hom ((C.y.obj i.op).ob i) (X.ob j) →ₗ[ℚ] X.ob j :=
    act.flip (C.id i)
  LinearMap.compRight ℚ app ∘ₗ eval.compl₂ ((C.bar.edge i j).signs m)

def tap :
    C.bar.edge i j →ₗ[ℚ] (C ⇉ vec).hom (C.y.obj i.op) X →ₗ[ℚ] X.ob j :=
  (Gr.lift (fun m => feed X i j m ∘ₗ (((C ⇉ vec).hom _ _).piece m).subtype)).flip

theorem tap_apply {p : (C ⇉ vec).hom (C.y.obj i.op) X} {m} (d : Deg m p)
    (a : C.bar.edge i j) :
    tap X i j a p = act (eval p ((C.bar.edge i j).signs m a)) (C.id i) := by
  rw [tap,LinearMap.flip_apply,Gr.lift_apply _ d]
  rfl

theorem tap_deg (n a) (d : Deg n a) : OfDeg (0+n) (tap X i j a) := by
  intro m p h
  rw [tap_apply X i j h, zero_add,add_comm n, ← add_zero (m + n)]
  refine act_deg.mp (deg_eval h ?_) (C.id_deg i)
  rw [Gr.signs_apply _ d]
  exact d.smul _

variable {X i j} (R : Restrictor C.y)

def read (X : Enh C vec) : (C ⇉ vec).hom (R.t.out.obj X) X :=
  co.symm (mkCo (fun {i j} => Gr.curry (tap X i j) 0 (tap_deg X i j)) 0
    (fun i j _ _ h => act_deg.mpr (tap_deg X i j _ _ h)))

theorem read_deg (X : Enh C vec) : Deg 0 (R.read X) :=
  deg_co_iff.mp (deg_co.mpr (fun {i j _ _} h => act_deg.mpr (tap_deg X i j _ _ h)))

theorem read_eval (a : C.bar.edge i j)
    {p : (C ⇉ vec).hom (C.y.obj i.op) X} {m} (d : Deg m p) :
    act (eval (R.read X) a) p = act (eval p ((C.bar.edge i j).signs m a)) (C.id i) :=
  tap_apply X i j d a

theorem y_app_id (x : C.op.hom j.op i.op) :
    act ((vert vec (K := C.bar) j).map (C.y.map x)) (C.id j) = x := by
  rw [C.y_map]
  exact C.op.comp_id x

theorem read_key {p : (C ⇉ vec).hom (C.y.obj i.op) X} {m} (d : Deg m p) :
    (C ⇉ vec).comp (R.read X) (R.key p) = p := by
  apply hom_ext
  intro j k a
  rw [(R.key_thin d).eval _ (R.key_deg d)]
  apply Vec.ext
  intro x
  induction x using Gr.induction with
  | add _ _ h g => rw [map_add,map_add,h,g]
  | pure n x h =>
    have v : Deg n (C.y.map (X := (j : C.Obj).op) (Y := i.op) x) := C.y.map.deg h
    rw [act_comp,R.key_app p (j := j) x,R.read_eval _ ((C ⇉ vec).comp_deg d v),
      Thin.eval (C.y_vertical (X := (j : C.Obj).op) (Y := i.op) x) p v,act_comp,y_app_id,
      add_comm m n, Gr.signs_add, Gr.signs_signs, Gr.signs_signs]

theorem read_d (X : Enh C vec) : ((C ⇉ vec).hom _ _).d (R.read X) = 0 := by
  apply R.detect
  intro i p m d
  rw [map_zero,LinearMap.zero_apply]
  have h := (C ⇉ vec).d_comp (R.key p) (R.read_deg X)
  rw [R.read_key d,R.key_d d,R.read_key d.d,sign_zero,one_smul] at h
  exact (add_eq_right.mp h.symm)

theorem read_nat {Y} (p : (C ⇉ vec).hom X Y) :
    (C ⇉ vec).comp (R.read Y) (R.t.out.map p) =
      (C ⇉ vec).comp p (R.read X) := by
  induction p using Gr.induction with
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,LinearMap.add_apply]
  | pure _ _ d =>
    apply R.detect
    intro _ _ _ v
    rw [assoc, ← R.key_comp,R.read_key ((C ⇉ vec).comp_deg d v),assoc,R.read_key v]

end Restrictor

end Straight
end OAI.NumberTheory.Langlands.DG
