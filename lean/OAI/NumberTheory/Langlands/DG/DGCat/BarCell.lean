module

public import OAI.NumberTheory.Langlands.DG.Bar
public import OAI.NumberTheory.Langlands.DG.Primitive
public import OAI.NumberTheory.Langlands.DG.Shape.Counit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory
variable (C : DGCat.{0}) {X Y Z : C.Obj}

theorem eps_cons (f : C.hom Y Z) (a : C.bar.edge X Y) :
    C.bar.eps (C.cons f a) = 0 := C.bar_laws.eps_cons ..

theorem eta_cons (f : C.hom Y Z) (a : C.bar.edge X Y) (h : C.bar.eps a = 0) :
    C.eta.on (C.cons f a) = 0 := C.bar_laws.eta_cons _ _ h

def consDuo (f : C.hom Y Z) : C.bar.duo X Y →ₗ[ℚ] C.bar.duo X Z :=
  C.barData.consDuo f

theorem consDuo_join (f : C.hom Y Z) {W} (a : C.bar.edge W Y) (b : C.bar.edge X W) :
    C.consDuo f (C.bar.join a b) = C.bar.join (C.cons f a) b := by
  unfold consDuo Bar.Raw.consDuo PreShape.join Ch.joinDuo
  rw [Gr.fold_joinDuo]
  rfl

theorem delta_cons (f : C.hom Y Z) (a : C.bar.edge X Y) :
    C.bar.delta (C.cons f a) =
      C.bar.join (C.bar.point Z) (C.cons f a) + C.consDuo f (C.bar.delta a) :=
  C.bar_laws.delta_cons ..

theorem cons_deg {i j} {f : C.hom Y Z} {a : C.bar.edge X Y} (hf : Deg i f) (ha : Deg j a) :
    Deg (i-1+j) (C.cons f a) := C.bar_laws.cons_deg hf ha

theorem cons_point (f : C.hom X Y) : C.cons f (C.bar.point X) = C.single f := rfl

theorem deg_single {i} {f : C.hom X Y} (hf : Deg i f) :
    Deg (i-1) (C.single f) := by
  have h := C.cons_deg hf (C.bar.deg_point X)
  rw [add_zero,cons_point] at h
  exact h

theorem d_single (f : C.hom X Y) :
    (C.bar.edge X Y).d (C.single f) = -C.single ((C.hom X Y).d f) :=
  C.bar_laws.d_single f

theorem eta_single (f : C.hom X Y) : C.eta.on (C.single f) = f :=
  C.bar_laws.eta_single f

theorem prim_single (f : C.hom X Y) : C.bar.Prim (C.single f) where
  eps := C.eps_cons ..
  delta := by rw [← C.cons_point,delta_cons,C.bar.delta_point,consDuo_join]

theorem arrow_single (f : C.Z X Y) : C.bar.Arrow (C.single f.1) where
  deg := C.deg_single f.2.1
  d := by rw [C.d_single,f.2.2,map_zero,neg_zero]
  eps := (C.prim_single _).eps
  delta := (C.prim_single _).delta

theorem eta_arm_single (f : C.Z X Y) : C.eta.arm (C.arrow_single f) = C.π f :=
  congrArg C.π (Subtype.ext (C.eta_single f.1))

theorem marked_single (f : C.Z X Y) (h : IsIso (C.π f)) : C.bar.marked (C.single f.1) :=
  C.bar_laws.marked_of _ (C.arrow_single f) (show IsIso (C.eta.arm _) from by
    rw [eta_arm_single]
    exact h)

theorem mark_single_id (X : C.Obj) : C.bar.marked (C.single (C.id X)) :=
  C.marked_single (C.zid X) (by rw [π_zid]; infer_instance)

/-- Recover an edge by re-consing after projecting the head edge to a morphism. -/
def recover : C.bar.duo X Z →ₗ[ℚ] C.bar.edge X Z :=
  Gr.foldDuo (fun _ => C.cons ∘ₗ C.eta.on)

theorem recover_join (a : C.bar.edge Y Z) (b : C.bar.edge X Y) :
    C.recover (C.bar.join a b) = C.cons (C.eta.on a) b := by
  unfold recover PreShape.join Ch.joinDuo
  rw [Gr.fold_joinDuo]
  rfl

theorem recover_cons (f : C.hom Y Z) (a : C.bar.edge X Y) :
    C.recover (C.bar.delta (C.cons f a)) = C.cons f a := by
  rw [delta_cons,map_add,recover_join,C.eta.on_point,map_zero,LinearMap.zero_apply,zero_add]
  have e := C.bar.eval_delta_left (C.recover ∘ₗ C.consDuo f) (by
    intro W x y hx
    rw [LinearMap.comp_apply,consDuo_join,recover_join,C.eta_cons _ _ hx,map_zero]
    rfl) a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,consDuo_join,recover_join,cons_point,
    eta_single] at e
  exact e

@[elab_as_elim] theorem bar_ind (P : ∀ X Y, C.bar.edge X Y → Prop)
    (point : ∀ X (q : ℚ), P X X (q • C.bar.point X))
    (add : ∀ X Y a b, P X Y a → P X Y b → P X Y (a+b))
    (cons : ∀ X Y Z i (f : C.hom Y Z) (a : C.bar.edge X Y),
      Deg i f → P X Y a → P X Z (C.cons f a))
    {X Y} (a) : P X Y a :=
  C.bar_laws.ind P point add cons _ _ _

theorem recover_delta (a : C.bar.edge X Y) :
    C.recover (C.bar.delta a) = C.bar.redProj a := by
  induction a using C.bar_ind with
  | point =>
    rw [map_smul,C.bar.delta_point,map_smul,recover_join,C.eta.on_point,map_zero,
      LinearMap.zero_apply,map_smul,C.bar.redProj_point]
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,map_add]
  | cons => rw [recover_cons,C.bar.redProj_ker _ (C.eps_cons ..)]

theorem single_eta (a : C.bar.edge X Y) (h : C.bar.Prim a) :
    C.single (C.eta.on a) = a := by
  have e := C.recover_delta a
  rw [h.delta,map_add,recover_join,recover_join,C.eta.on_point,map_zero,
    LinearMap.zero_apply,zero_add,cons_point,C.bar.redProj_ker _ h.eps] at e
  exact e

theorem d_cons {W i} {f : C.hom Y Z} (hf : Deg i f) (g : C.hom X Y) (a : C.bar.edge W X) :
    (C.bar.edge W Z).d (C.cons f (C.cons g a)) =
      -C.cons ((C.hom _ _).d f) (C.cons g a) -
        sign i • C.cons f ((C.bar.edge _ _).d (C.cons g a)) +
        sign i • C.cons (C.comp f g) a :=
  C.bar_laws.d_cons hf g a

end DGCat
end OAI.NumberTheory.Langlands.DG
