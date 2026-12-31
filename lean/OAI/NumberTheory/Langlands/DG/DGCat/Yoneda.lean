module

public import OAI.NumberTheory.Langlands.DG.VerticalAction
public import OAI.NumberTheory.Langlands.DG.Vec.Action
public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.Op
public import OAI.NumberTheory.Langlands.DG.Enh

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Vec

namespace DGCat

variable (C : DGCat)

def repLin (X : C.Obj) {Y Z} :
    C.hom Y Z →ₗ[ℚ] vec.hom (C.hom X Y) (C.hom X Z) :=
  Gr.curry C.comp 0 fun _ _ h => by rw [zero_add]; exact fun _ _ g => C.comp_deg h g

theorem repLin_deg (X : C.Obj) {Y Z} {n} {f : C.hom Y Z} (h : Deg n f) :
    Deg n (C.repLin X f) :=
  act_deg.mpr fun _ _ g => C.comp_deg h g

def repChain (X : C.Obj) {Y Z} :
    Chain (C.hom Y Z) (vec.hom (C.hom X Y) (C.hom X Z)) where
  val := C.repLin X
  deg := C.repLin_deg X
  d f := by
    induction f using Gr.induction with
    | add _ _ h h' => simp [h,h']
    | pure n f hf =>
      apply Vec.ext
      intro x
      rw [act_d (C.repLin_deg X hf)]
      change (C.hom _ _).d (C.comp f x) - sign n • C.comp f ((C.hom _ _).d x) = _
      rw [C.d_comp _ hf, add_sub_cancel_right]
      rfl

/-- Strict dg-functor represented by `X`. -/
@[instance_reducible]
def represented (X : C.Obj) : Strict C vec where
  obj Y := C.hom X Y
  map := C.repChain X
  map_id _ := Vec.ext fun _ => C.id_comp _
  map_comp g f := Vec.ext fun _ => C.assoc g f _

theorem act_represented (X : C.Obj) {Y Z} (f : C.hom Y Z) (x) :
    act ((C.represented X).map f) x = C.comp f x := rfl

theorem interchange {X Y Z W} {f : C.hom X Y} {g : C.hom Z W} {n k}
    (hf : Deg n f) (hg : Deg k g) (x) :
    C.opComp f (C.comp g x) = sign (n*k) • C.comp g (C.opComp f x) := by
  induction x using Gr.induction with
  | add _ _ h h' => simp [h,h',smul_add]
  | pure m x hx =>
    rw [C.opComp_eq hf (C.comp_deg hg hx), C.opComp_eq hf hx,
      map_smul, smul_smul, C.assoc, mul_add, sign_add]

variable {C} {K : Shape}

/-- Contravariance of represented functors restricted to a diagram. -/
@[instance_reducible]
def yonedaAction (s : Diag K C) : VerticalAction C.op K vec where
  obj X := ((C.represented X.unop).post K).obj s
  map i := (C.op.represented (s.ob i).op).map
  map_id i X := (C.op.represented (s.ob i).op).map_id X
  map_comp i {_ _ _} g f := (C.op.represented (s.ob i).op).map_comp g f
  nat {X Y n f} df {i j k a} da := by
    apply Vec.ext
    intro x
    rw [map_smul, LinearMap.smul_apply]
    exact C.interchange (X := Y.unop) (Y := X.unop) df (s.deg_on da) x

variable (C : DGCat.{0})

/-- Contravariant Yoneda embedding in left modules. -/
@[instance_reducible]
def y : Strict C.op (C ⇉ vec) := (yonedaAction C.eta).strict

theorem y_obj (X : C.Obj) : C.y.obj X.op = (C.represented X).enh := rfl

theorem y_on (X : C.Obj) {i j} (a : C.bar.edge i j) (f) :
    act ((C.y.obj X.op).on a) f = C.comp (C.eta.on a) f := rfl

theorem y_map {X Y} (f : C.op.hom X Y) (i : C.bar.Obj) (x) :
    act ((vert vec i).map (C.y.map f)) x =
      C.op.comp (X := (i : C.Obj).op) f x := by
  unfold y
  rw [VerticalAction.vert_map]
  rfl

theorem y_vertical {X Y} (f : C.op.hom X Y) :
    Shape.Vertical (Diag.co (C.y.map f)) :=
  (yonedaAction C.eta).vertical_map f

/-- Covariant Yoneda embedding. -/
@[instance_reducible]
def J : Strict C (C.op ⇉ vec) := C.op.y.comp C.opop

theorem J_map {X Y} (f : C.hom X Y) (i : C.op.bar.Obj) (x) :
    act ((vert vec i).map (C.J.map f)) x =
      C.comp (X := (i : C.op.Obj).unop) f x := by
  change act ((vert vec i).map (C.op.y.map (C.opop.map f))) _ = _
  rw [y_map]
  exact (C.opop.map_comp (X := (i : C.op.Obj).unop) f x).symm

theorem J_vertical {X Y} (f : C.hom X Y) :
    Shape.Vertical (Diag.co (C.J.map f)) :=
  C.op.y_vertical (C.opop.map f)

end DGCat
end OAI.NumberTheory.Langlands.DG
