module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Face
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs

/-!
# Grid diagrams

Raw syntax. The interesting domains include:
* s.all: all faces with rational thickness
* s.dom: just point and curve faces (nodes) among these

A diagram has objects on faces and widths in the domain, actions for walls and marker
sections, and restriction arrows between comparable faces (allowing simultaneous
adjoining of walls and shrinking existing walls).

Raw `Grid`s have the data of these objects and arrows at **all** indices (with completely
arbitrary data outside the domain). This simplifies constructions: e.g., restricting
the domain is a no-op. Laws and conditions on the data are imposed by separate predicates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

/-- Raw grid diagram. -/
structure Grid (T : Tower) (C : Sheet) where
  wall : Face → WallRep C ℤ
  mark : Face → HMat ℕ → HMat ℕ → T.A → C.Arr
  res : Face → Face → HMat ℕ → C.Arr

/-- Domain for a grid. -/
structure GridDom extends WallDom where
  Allows : HMat ℕ → Prop
  Node : Face → Prop

/-- Assumptions about a domain. We don't require anything of the node set, e.g.
that it consists of valid faces. -/
structure GridDom.Closed (D : GridDom) : Prop where
  wall : D.toWallDom.Closed
  zero : D.Allows 0
  add {H K} : D.Allows H → D.Allows K → D.Allows (H + K)
  valid_add {A H} : D.Valid A → D.Allows H → D.Valid (A + H)

variable {T : Tower} {C : Sheet}

namespace Grid

variable (W : Grid T C) (D : GridDom)

abbrev X (F : Face) (A : HMat ℕ) : C.Ob := (W.wall F).X A

abbrev d (F : Face) (p : Wall ℤ) (A : HMat ℕ) : C.Arr := (W.wall F).d p A

/-- Left exact cutting sequence when adding one wall (without shrinking). -/
def Cuts : Prop :=
  ∀ ⦃F A⦄ ⦃p : Wall ℤ⦄,
    D.Node F → D.Node (insert p F) → D.Valid A → D.Step p → p ∉ F →
    (W.d F p (A - p.wt)).Mono ∧
    Sheet.Exact (W.d F p (A - p.wt)) (W.res F (insert p F) A)

/-! ## Morphisms and quiver viewpoint -/

/-- Arrow indices. -/
inductive Edge (T : Tower)
  | wall (F : Face) (p : Wall ℤ) (A : HMat ℕ)
  | mark (F : Face) (H A : HMat ℕ) (t : T.A)
  | res (F G : Face) (A : HMat ℕ)

def Edge.srcF : Edge T → Face
  | .wall F _ _ | .mark F .. | .res F .. => F

def Edge.srcA : Edge T → HMat ℕ
  | .wall _ _ A | .mark _ _ A _ | .res _ _ A => A

def Edge.tgtF : Edge T → Face
  | .wall F _ _ | .mark F .. | .res _ F _ => F

def Edge.tgtA : Edge T → HMat ℕ
  | .wall _ p A => A + p.wt
  | .mark _ H A _ => A + H
  | .res _ _ A => A

def arrow : Edge T → C.Arr
  | .wall F p A => W.d F p A
  | .mark F H A t => W.mark F H A t
  | .res F G A => W.res F G A

@[simp] theorem srcF_wall (F p A) :
    Edge.srcF (.wall (T := T) F p A) = F := rfl

@[simp] theorem srcA_wall (F p A) :
    Edge.srcA (.wall (T := T) F p A) = A := rfl

@[simp] theorem tgtF_wall (F p A) :
    Edge.tgtF (.wall (T := T) F p A) = F := rfl

@[simp] theorem tgtA_wall (F p A) :
    Edge.tgtA (.wall (T := T) F p A) = A + p.wt := rfl

@[simp] theorem arrow_wall (F p A) :
    W.arrow (.wall (T := T) F p A) = W.d F p A := rfl

@[simp] theorem srcF_mark (F H A t) :
    Edge.srcF (.mark (T := T) F H A t) = F := rfl

@[simp] theorem srcA_mark (F H A t) :
    Edge.srcA (.mark (T := T) F H A t) = A := rfl

@[simp] theorem tgtF_mark (F H A t) :
    Edge.tgtF (.mark (T := T) F H A t) = F := rfl

@[simp] theorem tgtA_mark (F H A t) :
    Edge.tgtA (.mark (T := T) F H A t) = A + H := rfl

@[simp] theorem arrow_mark (F H A t) :
    W.arrow (.mark (T := T) F H A t) = W.mark F H A t := rfl

@[simp] theorem srcF_res (F G A) :
    Edge.srcF (.res (T := T) F G A) = F := rfl

@[simp] theorem srcA_res (F G A) :
    Edge.srcA (.res (T := T) F G A) = A := rfl

@[simp] theorem tgtF_res (F G A) :
    Edge.tgtF (.res (T := T) F G A) = G := rfl

@[simp] theorem tgtA_res (F G A) :
    Edge.tgtA (.res (T := T) F G A) = A := rfl

@[simp] theorem arrow_res (F G A) :
    W.arrow (.res (T := T) F G A) = W.res F G A := rfl

end Grid

/-- Arrow indices in the domain. -/
inductive GridDom.Active (D : GridDom) : Grid.Edge T → Prop
  | wall {F} {p : Wall ℤ} {A} : D.Node F → D.Valid A → D.Step p → D.Active (.wall F p A)
  | mark {F H A t} :
      D.Node F → D.Valid A → D.Allows H → t ∈ T.H H → D.Active (.mark F H A t)
  | res {F G A} :
      D.Node F → D.Node G → G.Refines F → D.Valid A → D.Active (.res F G A)

namespace Grid

variable (W : Grid T C) (D : GridDom)

def Typed : Prop :=
  ∀ ⦃e⦄, D.Active e → (W.arrow e :ₒ W.X e.srcF e.srcA ⟶ W.X e.tgtF e.tgtA)

/-- Morphism of grid diagrams. No condition anywhere outside the domain. -/
structure Hom (Z : Grid T C) (f : Face → HMat ℕ → C.Arr) : Prop where
  on {F A} : D.Node F → D.Valid A → (f F A :ₒ W.X F A ⟶ Z.X F A)
  comm {e} : D.Active e → f e.tgtF e.tgtA ⊚ W.arrow e = Z.arrow e ⊚ f e.srcF e.srcA

structure Iso (Z : Grid T C) (f : Face → HMat ℕ → C.Arr) : Prop extends W.Hom D Z f where
  iso {F A} : D.Node F → D.Valid A → (f F A).Iso

/-- A stable family of cuts. -/
structure Stable (U : Face → HMat ℕ → C.Cut) : Prop where
  le {F A} : D.Node F → D.Valid A → U F A ≤ (W.X F A).full
  map {e} : D.Active e → (W.arrow e).map (U e.srcF e.srcA) ≤ U e.tgtF e.tgtA

/-! ## Assembling and reindexing -/

/-- Grid with given objects and arrows indexed by edges. -/
def make (X : Face → HMat ℕ → C.Ob) (a : Edge T → C.Arr) : Grid T C where
  wall F := { X := X F, d := fun p A => a (.wall F p A) }
  mark F H A t := a (.mark F H A t)
  res F G A := a (.res F G A)

theorem make_X (X : Face → HMat ℕ → C.Ob) (a : Edge T → C.Arr) :
    (make X a).X = X := rfl

theorem make_arrow (X : Face → HMat ℕ → C.Ob) (a : Edge T → C.Arr) :
    (make X a).arrow = a := funext fun e => by cases e <;> rfl

theorem make_eta : make W.X W.arrow = W := rfl

/-- Precompose the face and width indices. -/
def reindex (f : Face → Face) (g : HMat ℕ → HMat ℕ) : Grid T C where
  wall F := { X := fun A => W.X (f F) (g A), d := fun p A => W.d (f F) p (g A) }
  mark F H A := W.mark (f F) H (g A)
  res F G A := W.res (f F) (f G) (g A)

/-- Shift widths by `B`. -/
def shift (B : HMat ℕ) : Grid T C := W.reindex id (B + ·)

/-- Freeze by adjoining fixed face and adding fixed width, on the left. -/
def freeze (G : Face) (B : HMat ℕ) : Grid T C := W.reindex (G ∪ ·) (B + ·)

def Edge.reindex (e : Edge T) (f : Face → Face) (g : HMat ℕ → HMat ℕ) : Edge T :=
  match e with
  | .wall F p A => .wall (f F) p (g A)
  | .mark F H A t => .mark (f F) H (g A) t
  | .res F G A => .res (f F) (f G) (g A)

def Edge.shift (e : Edge T) (B : HMat ℕ) : Edge T := e.reindex id (B + ·)

def Edge.freeze (e : Edge T) (G : Face) (B : HMat ℕ) : Edge T :=
  e.reindex (G ∪ ·) (B + ·)

end Grid

/-- Raw grids with padding operations. Index sets are padding levels, subsets of an
allowed padding set in applications. The `mul` arrow goes from a tensor product:
the grid value at level `s`, times a trailing grid value at level `t`, to the grid
value at level `s ∪ t`. -/
structure PadGrid (T : Tower) (C : Sheet) where
  grid : Finset ℕ → Grid T C
  mul : Finset ℕ → Finset ℕ → Face → Face → HMat ℕ → HMat ℕ → C.Arr

end OAI.NumberTheory.BSD.RADCOM.C05
