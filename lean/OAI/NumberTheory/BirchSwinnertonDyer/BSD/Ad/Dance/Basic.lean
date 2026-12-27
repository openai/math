module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slots

/-!
# Dancing tensors

A lightweight interface to tensor coherence as it occurs in Ad.
`Board` describes labels and permutations; `System` a type of points for
each label object, with tensor and relabel and their laws. `Chart` registers
a point type for the tactic `dance`. For example,
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Cloud/Cloud.lean`
registers cloud points.

Concrete boards: `letters` (finite nonempty alphabets with ×),
`axes` (finite wire sets with ⊕), `registers` (live slots with *).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance

universe u v w

/-- Primitive relabelings. In applications a symmetric monoidal groupoid,
but almost none of the equations are required here. -/
structure Board where
  Obj : Type u
  one : Obj
  pair : Obj → Obj → Obj
  Hom : Obj → Obj → Type v
  id (a) : Hom a a
  trans {a b c} : Hom a b → Hom b c → Hom a c
  symm {a b} : Hom a b → Hom b a
  cancel {a b} (e : Hom a b) : trans e (symm e) = id _
  both {a b c d} : Hom a b → Hom c d → Hom (pair a c) (pair b d)
  assoc (a b c) : Hom (pair (pair a b) c) (pair a (pair b c))
  swap (a b) : Hom (pair a b) (pair b a)
  left (a) : Hom (pair one a) a

/-- Points, tensor, relabel. -/
structure System (B : Board.{u,v}) where
  Pt : B.Obj → Type w
  unit : Pt B.one
  ten {a b} : Pt a → Pt b → Pt (B.pair a b)
  put {a b} : B.Hom a b → Pt a → Pt b
  put_id {a} (x : Pt a) : put (B.id _) x = x
  put_put {a b c} (e : B.Hom a b) (f : B.Hom b c) (x : Pt a) :
    put f (put e x) = put (B.trans e f) x
  natural {a b c d} (e : B.Hom a b) (f : B.Hom c d) (x : Pt a) (y : Pt c) :
    put (B.both e f) (ten x y) = ten (put e x) (put f y)
  assoc {a b c} (x : Pt a) (y : Pt b) (z : Pt c) :
    put (B.assoc _ _ _) (ten (ten x y) z) = ten x (ten y z)
  swap {a b} (x : Pt a) (y : Pt b) :
    put (B.swap _ _) (ten x y) = ten y x
  left {a} (x : Pt a) :
    put (B.left _) (ten unit x) = x

/-- Tells the tactic how to match syntax for tensor operations on a type.
Use only with `X` definitionally equal to `S.Pt a`. -/
class Chart (X : Type w) {B : outParam Board.{u,v}}
    (S : outParam (System.{u,v,w} B)) (a : outParam B.Obj) : Prop where
  check : X = S.Pt a

/-- Finite nonempty alphabets. -/
structure Letters where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
attribute [instance] Letters.finite Letters.nonempty

abbrev letters : Board.{1,0} where
  Obj := Letters
  one := ⟨Unit⟩
  pair a b := ⟨a.X × b.X⟩
  Hom a b := a.X ≃ b.X
  id _ := Equiv.refl _
  trans := Equiv.trans
  symm := Equiv.symm
  cancel := Equiv.self_trans_symm
  both := Equiv.prodCongr
  assoc _ _ _ := Equiv.prodAssoc ..
  swap _ _ := Equiv.prodComm ..
  left _ := Equiv.punitProd _

/-- Finite axes. -/
structure Axes where
  X : Type
  [finite : Finite X]
attribute [instance] Axes.finite

abbrev axes : Board.{1,0} where
  Obj := Axes
  one := ⟨Empty⟩
  pair a b := ⟨a.X ⊕ b.X⟩
  Hom a b := a.X ≃ b.X
  id _ := Equiv.refl _
  trans := Equiv.trans
  symm := Equiv.symm
  cancel := Equiv.self_trans_symm
  both := Equiv.sumCongr
  assoc _ _ _ := Equiv.sumAssoc ..
  swap _ _ := Equiv.sumComm ..
  left _ := Equiv.emptySum ..

open BSD.H.Row

/-- Nonempty registers. -/
structure Register where
  X : Slot
  [live : Live X]
attribute [instance] Register.live

abbrev registers : Board.{1,0} where
  Obj := Register
  one := ⟨1⟩
  pair a b := ⟨a.X * b.X⟩
  Hom a b := Reindex a.X b.X
  id _ := .refl _
  trans := Reindex.trans
  symm := Reindex.symm
  cancel _ := funext fun _ => Equiv.self_trans_symm _
  both := Reindex.mul
  assoc _ _ _ := Reindex.assoc _ _ _
  swap _ _ := Reindex.swap _ _
  left _ := Reindex.unitL _

/-! ## Proof nodes for the tactic -/

namespace System

variable {B : Board.{u,v}} (S : System.{u,v,w} B)

/-- An arrow with its correctness proof. -/
structure Link {a b} (x : S.Pt a) (y : S.Pt b) where
  map : B.Hom a b
  spec : S.put map x = y

end System

namespace System.Link

variable {B : Board.{u,v}} {S : System.{u,v,w} B}
variable {a b c d : B.Obj} (x : S.Pt a) (y : S.Pt b) (z : S.Pt c) (t : S.Pt d)

def refl : S.Link x x := ⟨_, S.put_id x⟩

def move (e : B.Hom a b) : S.Link x (S.put e x) := ⟨e,rfl⟩

variable {x y z t} in
def trans (f : S.Link x y) (g : S.Link y z) : S.Link x z :=
  ⟨B.trans f.map g.map, by rw [← S.put_put, f.spec, g.spec]⟩

variable {x y} in
def symm (f : S.Link x y) : S.Link y x :=
  ⟨B.symm f.map, (congrArg (S.put _) f.spec.symm).trans (by rw [S.put_put, B.cancel, S.put_id])⟩

variable {x y z t} in
def pair (f : S.Link x y) (g : S.Link z t) : S.Link (S.ten x z) (S.ten y t) :=
  ⟨B.both f.map g.map, by rw [S.natural, f.spec, g.spec]⟩

def assoc : S.Link (S.ten (S.ten x y) z) (S.ten x (S.ten y z)) :=
  ⟨_, S.assoc ..⟩

def swap : S.Link (S.ten x y) (S.ten y x) :=
  ⟨_, S.swap ..⟩

def left : S.Link (S.ten S.unit x) x :=
  ⟨_, S.left ..⟩

def withLeft : S.Link x (S.ten S.unit x) :=
  (left x).symm

def withRight : S.Link x (S.ten x S.unit) :=
  (withLeft x).trans (swap ..)

/-!
The cut operation partitions an expression on the right into left/right
subtrees according to designated leaves. When combining two cuts, each
outcome is left-only L, right-only R or mixed M, and for most cases
a rebracketing arrow is needed. LM uses `assoc`; RL uses `swap`.
-/

def cutMR : S.Link (S.ten x (S.ten y z)) (S.ten (S.ten x y) z) :=
  (assoc ..).symm

def cutRM : S.Link (S.ten y (S.ten x z)) (S.ten x (S.ten y z)) :=
  (cutMR ..).trans ((pair (swap ..) (refl _)).trans (assoc ..))

def cutML : S.Link (S.ten (S.ten x z) y) (S.ten (S.ten x y) z) :=
  (assoc ..).trans ((pair (refl _) (swap ..)).trans (cutMR ..))

def cutMM : S.Link (S.ten (S.ten x z) (S.ten y t)) (S.ten (S.ten x y) (S.ten z t)) :=
  (assoc ..).trans ((pair (refl _) (cutRM ..)).trans (cutMR ..))

variable {x y} in
theorem finish {y' : S.Pt b} (f : S.Link x y) (g : S.Link x y') (e : f.map = g.map) :
    y = y' :=
  f.spec.symm.trans ((congrArg (fun i => S.put i x) e).trans g.spec)

end System.Link

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance
