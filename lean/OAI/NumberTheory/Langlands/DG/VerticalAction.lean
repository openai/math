module

public import OAI.NumberTheory.Langlands.DG.Vertical

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Strict functors to diagram categories with maps vertical.
-/

variable {K : Shape} {C D : DGCat}

namespace Diag

open Shape

variable {f g : Diag K D} {x : (K ⤇ D).hom f g}

/-- Differential of a vertical map is vertical if natural up to grading. -/
theorem vertical_d {n} (dx : Deg n x) (vx : Vertical (co x))
    (nat : ∀ {i j} {k} {a : K.edge i j}, Deg k a →
      D.comp ((vert D j).map x) (f.on a) =
        sign (n * (1+k)) • D.comp (g.on a) ((vert D i).map x)) :
    Vertical (co (((K ⤇ D).hom _ _).d x)) := by
  rw [co_d dx]
  convert vx.d (deg_co_iff.mpr dx) using 1
  rw [add_sub_assoc, add_eq_left, sub_eq_zero]
  apply ext_co
  intro i j a
  induction a using Gr.induction with
  | add _ _ p q => rw [map_add,map_add,p,q]
  | pure _ a ha =>
    rw [vx.eq_vertexCo (deg_co_iff.mpr dx), map_smul, LinearMap.smul_apply,
      val_conv_vertex,val_vertex_conv,
      Gr.signs_apply _ ha,map_smul,map_smul,LinearMap.smul_apply]
    change sign _ • D.comp (g.on a) ((vert D i).map x) =
      sign n • D.comp ((vert D j).map x) (f.on a)
    rw [nat ha,mul_add,mul_one,sign_add,smul_smul,← mul_assoc,sign_sq,one_mul]

theorem vertical_ext {y : (K ⤇ D).hom f g} (vx : Vertical (co x)) (vy : Vertical (co y))
    (e : ∀ i, (vert D i).map x = (vert D i).map y) :
    x = y :=
  co.injective (vx.ext vy e)

end Diag


structure VerticalAction (C : DGCat) (K : Shape) (D : DGCat) where
  obj : C.Obj → Diag K D
  map : ∀ (i) {X Y : C.Obj}, Chain (C.hom X Y) (D.hom ((obj X).ob i) ((obj Y).ob i))
  nat {X Y n} {f : C.hom X Y} (df : Deg n f)
    {i j k} {a : K.edge i j} (da : Deg k a) :
      D.comp (map j f) ((obj X).on a) =
        sign (n * (1+k)) • D.comp ((obj Y).on a) (map i f)
  map_id (i X) : map i (C.id X) = D.id _
  map_comp (i) {X Y Z} (g : C.hom Y Z) (f : C.hom X Y) :
    map i (C.comp g f) = D.comp (map i g) (map i f)

namespace VerticalAction

open Diag Shape

variable (A : VerticalAction C K D) {X Y : C.Obj}

def Ok (f : C.hom X Y) (x : (K ⤇ D).hom (A.obj X) (A.obj Y)) : Prop :=
  Vertical (co x) ∧ ∀ i, (vert D i).map x = A.map i f

variable {A}

theorem Ok.unique {f : C.hom X Y} {x y} (hx : A.Ok f x) (hy : A.Ok f y) :
    x = y :=
  vertical_ext hx.1 hy.1 fun i => (hx.2 i).trans (hy.2 i).symm

theorem Ok.add {f g : C.hom X Y} {x y} (hx : A.Ok f x) (hy : A.Ok g y) :
    A.Ok (f+g) (x+y) :=
  ⟨by rw [map_add]; exact hx.1.add hy.1, fun i => by rw [map_add,hx.2,hy.2,map_add]⟩


theorem Ok.smul {f : C.hom X Y} {x} (hx : A.Ok f x) (r : ℚ) :
    A.Ok (r • f) (r • x) :=
  ⟨by rw [map_smul]; exact hx.1.smul r, fun i => by rw [map_smul,hx.2,map_smul]⟩

variable (A)

theorem exists_ok_deg {f : C.hom X Y} {n} (df : Deg n f) :
    ∃ x, A.Ok f x ∧ Deg n x :=
  ⟨vertex _ _ (fun i => A.map i f) n (fun i => (A.map i).deg df),
    ⟨by rw [co_vertex]; exact vertical_vertexCo _, vert_vertex _ _ _⟩, deg_vertex ..⟩

theorem exists_ok (f : C.hom X Y) : ∃ x, A.Ok f x := by
  induction f using Gr.induction with
  | pure _ _ h => obtain ⟨x,h,_⟩ := A.exists_ok_deg h; exact ⟨x,h⟩
  | add _ _ p q => exact ⟨_,p.choose_spec.add q.choose_spec⟩

def act : C.hom X Y →ₗ[ℚ] (K ⤇ D).hom (A.obj X) (A.obj Y) where
  toFun f := (A.exists_ok f).choose
  map_add' f g := (A.exists_ok _).choose_spec.unique
    ((A.exists_ok f).choose_spec.add (A.exists_ok g).choose_spec)
  map_smul' r f := (A.exists_ok _).choose_spec.unique ((A.exists_ok f).choose_spec.smul r)

theorem ok (f : C.hom X Y) : A.Ok f (A.act f) :=
  (A.exists_ok f).choose_spec

theorem deg_act {f : C.hom X Y} {n} (df : Deg n f) : Deg n (A.act f) := by
  obtain ⟨x,h,d⟩ := A.exists_ok_deg df
  rwa [(A.ok f).unique h]


theorem d_act (f : C.hom X Y) :
    ((K ⤇ D).hom _ _).d (A.act f) = A.act ((C.hom _ _).d f) := by
  induction f using Gr.induction with
  | add _ _ p q => rw [map_add,map_add,map_add,map_add,p,q]
  | pure _ f df =>
    symm
    apply (A.ok _).unique
    refine ⟨vertical_d (A.deg_act df) (A.ok f).1 ?_, fun i => ?_⟩
    · intro i j k a da
      rw [(A.ok f).2,(A.ok f).2,A.nat df da]
    · rw [← Chain.d,(A.ok f).2,Chain.d]

theorem act_id (X) : A.act (C.id X) = (K ⤇ D).id _ := by
  apply (A.ok _).unique
  exact ⟨by rw [co_id]; exact vertical_unit, fun i => by rw [Strict.map_id,A.map_id]; rfl⟩

theorem act_comp {Z} (g : C.hom Y Z) (f : C.hom X Y) :
    A.act (C.comp g f) = (K ⤇ D).comp (A.act g) (A.act f) := by
  induction g using Gr.induction with
  | add _ _ p q =>
    rw [map_add,LinearMap.add_apply,map_add,p,q,map_add,map_add,LinearMap.add_apply]
  | pure _ g dg =>
    apply (A.ok _).unique
    constructor
    · rw [co_comp]
      exact (A.ok g).1.conv (A.ok f).1 (deg_co_iff.mpr (A.deg_act dg))
    · intro i
      rw [Strict.map_comp,(A.ok g).2,(A.ok f).2,A.map_comp]


@[instance_reducible]
def strict : Strict C (K ⤇ D) where
  obj := A.obj
  map := { val := A.act, deg := A.deg_act, d := A.d_act }
  map_id := A.act_id
  map_comp := A.act_comp

theorem vertical_map (f : C.hom X Y) : Vertical (co (A.strict.map f)) :=
  (A.ok f).1

theorem vert_map (f : C.hom X Y) (i) :
    (vert D i).map (A.strict.map f) = A.map i f :=
  (A.ok f).2 i

end VerticalAction
end OAI.NumberTheory.Langlands.DG
