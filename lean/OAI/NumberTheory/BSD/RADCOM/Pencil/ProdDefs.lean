module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core

/-!
# Binary products of pencil modules: definitions

* `boxDom`: grid.
* `H.HomBox K a D E`, `H.extendBox K a D E`: extending maps from
  grids. Naturality tests separately in the two variables.
* `knit`: construct a pen on a grid from slices (two families of
  pens, matching).
* `F.box G`, `F.prod G`: external product, on grid resp. upward closure.
* `H.Joint F G`: H realizes exterior product on split grid.
* `H.Product F G`: as above, with domain the upward closure of the grid.

API proofs in later files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet}

/-- Closure property for values of pencil modules.
Given such closure, one can test valuedness on a cofinal set
(for a lex module). -/
structure KClosed (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P (X ⊞ Y)
  kernel {f g : C.Arr} : f.Mono → Exact f g → P g.src → P g.tgt → P f.src

/-- Split grid of widths: sums of widths. -/
def boxDom (D E : Set (HMat ℕ)) : Set (HMat ℕ) :=
  {w | ∃ u ∈ D, ∃ v ∈ E, w = u+v}

theorem mem_boxDom {u v : HMat ℕ} {D E} (hu : u ∈ D) (hv : v ∈ E) :
    u+v ∈ boxDom D E := ⟨_, hu, _, hv, rfl⟩

section Box

/-- Feed the two components of a split width into a binary function. -/
def uncurryBox {α : Sort*} (D E : Set (HMat ℕ)) (a : HMat ℕ → HMat ℕ → α) (w : HMat ℕ) : α :=
  let h := Classical.epsilon (fun p : HMat ℕ × HMat ℕ => p.1 ∈ D ∧ p.2 ∈ E ∧ p.1+p.2 = w)
  a h.1 h.2

variable (H K : Pen T C) (a : HMat ℕ → HMat ℕ → C.Arr) (D E : Set (HMat ℕ))

/-- Natural transformation on split widths. Naturality tested separately. -/
structure HomBox : Prop where
  on {u v} : u ∈ D → v ∈ E → a u v :ₒ H.obj (u+v) ⟶ K.obj (u+v)
  natural_left {u u' v s} : u ∈ D → u' ∈ D → v ∈ E → s ∈ T.H (u'-u) →
    K.map (u+v) (u'+v) s ⊚ a u v = a u' v ⊚ H.map (u+v) (u'+v) s
  natural_right {u v v' s} : u ∈ D → v ∈ E → v' ∈ E → s ∈ T.H (v'-v) →
    K.map (u+v) (u+v') s ⊚ a u v = a u v' ⊚ H.map (u+v) (u+v') s

structure IsoBox : Prop extends H.HomBox K a D E where
  isIso {u v} : u ∈ D → v ∈ E → (a u v).Iso

/-- Extend a family on the split grid to a natural transformation. -/
def extendBox : HMat ℕ → C.Arr :=
  H.extend K (uncurryBox D E a) (boxDom D E)

end Box

section Knit

variable (H : Pen T C) (S U : Finset ℕ) (D E : Set (HMat ℕ)) (X Y : HMat ℕ → Pen T C)

/-- Matching data for two families of slices on a box.
On the split width u+v, the value is `(X v).obj u` and `(Y u).obj v`. -/
structure Match : Prop where
  disjoint : Disjoint S U
  supp_left {v} : v ∈ E → (X v).supp = S
  supp_right {u} : u ∈ D → (Y u).supp = U
  dom_left {v} : v ∈ E → (X v).dom = D
  dom_right {u} : u ∈ D → (Y u).dom = E
  obj {u v} : u ∈ D → v ∈ E → (X v).obj u = (Y u).obj v
  square {u u' v v' s t} : u ∈ D → u' ∈ D → v ∈ E → v' ∈ E →
    s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
    (Y u').map v v' t ⊚ (X v).map u u' s = (X v').map u u' s ⊚ (Y u).map v v' t

/-- H agrees with prescribed slices on the box. -/
structure Slices : Prop where
  mem {u v} : u ∈ D → v ∈ E → u+v ∈ H.dom
  obj_left {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (X v).obj u
  obj_right {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (Y u).obj v
  map_left {u u' v s} : u ∈ D → u' ∈ D → v ∈ E → s ∈ T.H (u'-u) →
    H.map (u+v) (u'+v) s = (X v).map u u' s
  map_right {u v v' s} : u ∈ D → v ∈ E → v' ∈ E → s ∈ T.H (v'-v) →
    H.map (u+v) (u+v') s = (Y u).map v v' s

/-- If X and Y are matching slice families with linear actions, produce
a pen on the split grid. Use API. -/
def knit : Pen T C :=
  let h := Classical.epsilon fun K : Pen T C =>
    K.supp = S ∪ U ∧ K.dom = boxDom D E ∧ K.Act ∧ K.Slices D E X Y
  { h with supp := S ∪ U, dom := boxDom D E }

@[simp] theorem knit_supp : (knit S U D E X Y).supp = S ∪ U := rfl
@[simp] theorem knit_dom : (knit S U D E X Y).dom = boxDom D E := rfl

end Knit

variable (F G H : Pen T C) (X : C.Ob)

/-- Module without marks on the value X (empty set of axes; unique
width 0). -/
def constant (T : Tower) [C.Linear KB] (X : C.Ob) : Pen T C where
  supp := ∅
  dom := {0}
  obj _ := X
  map _ _ s := X.sca (Classical.epsilon fun a => algebraMap KB T.A a = s)
  map_on _ _ _ := (Linear.scalar _).on _

variable [C.Tensor]

/-- Tensor F on the right by object X. -/
def tensR : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := F.obj u * X
  map u v s := F.map u v s * X.id
  map_on u v s := ⟨by rw [Tensor.src_mul, src_map]; rfl, by rw [Tensor.tgt_mul, tgt_map]; rfl⟩

/-- Tensor F on the left, i.e. by X ⊗ -. -/
def tensL : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := X * F.obj u
  map u v s := X.id * F.map u v s
  map_on u v s := ⟨by rw [Tensor.src_mul, src_map]; rfl, by rw [Tensor.tgt_mul, tgt_map]; rfl⟩

/-- Product agreement on split widths. -/
structure Joint (H F G : Pen T C) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v} : u ∈ F.dom → v ∈ G.dom → u+v ∈ H.dom
  obj {u v} : u ∈ F.dom → v ∈ G.dom → H.obj (u+v) = F.obj u * G.obj v
  map {u u' v v' s t} : u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
    H.map (u+v) (u'+v') (s*t) = F.map u u' s * G.map v v' t

/-- External product on upper closure. -/
structure Product (H F G : Pen T C) : Prop extends H.Joint F G where
  dom : H.dom = hull (F.supp ∪ G.supp) (boxDom F.dom G.dom)

/-- External product on split widths. -/
def box : Pen T C :=
  knit F.supp G.supp F.dom G.dom (fun v => F.tensR (G.obj v)) (fun u => G.tensL (F.obj u))

/-- External product. -/
def prod : Pen T C := (F.box G).up

@[simp] theorem box_supp : (F.box G).supp = F.supp ∪ G.supp := rfl
@[simp] theorem box_dom : (F.box G).dom = boxDom F.dom G.dom := rfl
@[simp] theorem prod_supp : (F.prod G).supp = F.supp ∪ G.supp := rfl
@[simp] theorem prod_dom :
    (F.prod G).dom = hull (F.supp ∪ G.supp) (boxDom F.dom G.dom) := rfl

/-- Tensoring F with values of G preserves its lex (and ex if ex) property. -/
def Fits : Prop :=
  G.All fun X => (F.tensR X).Lex ∧ (F.Ex → (F.tensR X).Ex)

/-- Usual hypotheses for taking product. -/
structure Ready [C.Linear KB] : Prop where
  disjoint : Disjoint F.supp G.supp
  left : F.Lex
  right : G.Lex
  linear_left : F.Linear
  linear_right : G.Linear
  fits_left : F.Fits G
  fits_right : G.Fits F

/-- Unit module test. -/
structure IsOne [C.Linear KB] : Prop extends F.Ex, F.Linear where
  supp : F.supp = ∅
  dom : F.dom = {0}
  obj : F.obj 0 = 1

end OAI.NumberTheory.BSD.RADCOM.Pen
