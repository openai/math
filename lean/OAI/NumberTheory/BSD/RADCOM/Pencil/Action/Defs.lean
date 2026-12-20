module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Defs

/-!
# Products along right actions

Parallel to `Pen.Joint`, `Pen.Product`, `Pen.prod`, but for a strict right action
of a tensor category. See `OAI.NumberTheory.BSD.RADCOM.Cat.Action.Defs`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower}
variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]

/-- Product agreement on split widths. -/
structure JointAct (H F : Pen T R) (G : Pen T N) (a : R.Action N) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v} : u ∈ F.dom → v ∈ G.dom → u + v ∈ H.dom
  obj {u v} : u ∈ F.dom → v ∈ G.dom → H.obj (u + v) = F.obj u ⋆[a] G.obj v
  map {u u' v v' s t} : u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u' - u) → t ∈ T.H (v' - v) →
    H.map (u + v) (u' + v') (s * t) = F.map u u' s ⋆[a] G.map v v' t

/-- External product on the upper closure of the grid. -/
structure ProductAct (H F : Pen T R) (G : Pen T N) (a : R.Action N) : Prop
    extends H.JointAct F G a where
  dom : H.dom = hull (F.supp ∪ G.supp) (boxDom F.dom G.dom)

variable (F : Pen T R) (G : Pen T N) (a : R.Action N)

/-- Acting by a fixed right object. -/
def actR (Y : N.Ob) : Pen T R where
  supp := F.supp
  dom := F.dom
  obj u := F.obj u ⋆[a] Y
  map u v s := F.map u v s ⋆[a] Y.id
  map_on u v s := ⟨by rw [a.src_star, src_map]; rfl, by rw [a.tgt_star, tgt_map]; rfl⟩

/-- Acting on a fixed left object. -/
def actL (X : R.Ob) : Pen T R where
  supp := G.supp
  dom := G.dom
  obj v := X ⋆[a] G.obj v
  map u v s := X.id ⋆[a] G.map u v s
  map_on u v s := ⟨by rw [a.src_star, src_map]; rfl, by rw [a.tgt_star, tgt_map]; rfl⟩

/-- External product via action on split widths. -/
def boxAct : Pen T R :=
  knit F.supp G.supp F.dom G.dom (fun v => F.actR a (G.obj v)) (fun u => G.actL a (F.obj u))

/-- External product. -/
def prodAct : Pen T R :=
  (F.boxAct G a).up

@[simp] theorem boxAct_supp : (F.boxAct G a).supp = F.supp ∪ G.supp := rfl
@[simp] theorem boxAct_dom : (F.boxAct G a).dom = boxDom F.dom G.dom := rfl
@[simp] theorem prodAct_supp : (F.prodAct G a).supp = F.supp ∪ G.supp := rfl
@[simp] theorem prodAct_dom :
    (F.prodAct G a).dom = hull (F.supp ∪ G.supp) (boxDom F.dom G.dom) := rfl

variable {H F : Pen T R} {G : Pen T N} {a : R.Action N}
variable {C : Sheet} [C.Tensor]

theorem JointAct.push (h : H.JointAct F G a) (P : R.Map C) (Q : N.Map C)
    (ob : ∀ X Y, P.ob (X ⋆[a] Y) = P.ob X * Q.ob Y)
    (arr : ∀ f g, P.arr (f ⋆[a] g) = P.arr f * Q.arr g) :
    (H.push P).Joint (F.push P) (G.push Q) where
  supp := h.supp
  disjoint := h.disjoint
  mem := fun hu hv => h.mem hu hv
  obj hu hv := (congrArg P.ob (h.obj hu hv)).trans (ob _ _)
  map hu hu' hv hv' hs ht :=
    (congrArg P.arr (h.map hu hu' hv hv' hs ht)).trans (arr _ _)

theorem ProductAct.push (h : H.ProductAct F G a) (P : R.Map C) (Q : N.Map C)
    (ob : ∀ X Y, P.ob (X ⋆[a] Y) = P.ob X * Q.ob Y)
    (arr : ∀ f g, P.arr (f ⋆[a] g) = P.arr f * Q.arr g) :
    (H.push P).Product (F.push P) (G.push Q) :=
  ⟨h.toJointAct.push P Q ob arr, h.dom⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
