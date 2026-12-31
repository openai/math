module

public import OAI.Geometry.PlaneColoring.Band.PruningInvariants

/-!
# Local checks for the context tree

The context dictionary should describe a binary tree of questions per
signature type. A yes answer to a question is existential evidence of
one or two angles whose pipes lie in a set (the question's mask). Every
context has a group K of frame changes; this can only shrink on descent.
Whenever the edge into a context represents a yes answer, K should fix
the question (in the sense of preserving its mask).

We only ask for local checks (e.g. children with interval bounds exactly
partitioning the proper subtree in preorder, and a left inverse for
preorder indices). We can then prove the global ancestor relation used
in other checks corresponds to actual descent. For group and mask checks,
we use hints supporting sparse joins, to avoid a combinatorial product
of e.g. number of contexts × frame changes × pipes.

The invariants are proved in `Band.Tree.Invariants` and used to choose a
frame in `Band.Tree.FrameChoice`.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band

open Book Pipes SIMD

namespace Tree

namespace Checks

structure Hints where
  /-- Left inverse for preorder index -/
  inv : Table Ctx
  /-- Representative for mask checks (same type/group/mask) -/
  rep : Table Ctx
  /-- Bound on group table indices -/
  kSize : BitVec 21
  /-- Bound on mask table indices -/
  mSize : BitVec 34

def Hints.repr (a : Hints) (i : Ctx) : Ctx := a.rep.row i.toNat

variable (d : Tree)

def atRoot (t : Ty) : Prop :=
  let i := d.root t
  let e := d.get i
  d.valid i ∧ d.ty i = t ∧ d.birth i = 0 ∧
  e.parent = i ∧ e.keep = i ∧ ¬e.active

def onEdge (i : Ctx) (b : Bool) : Prop :=
  let j := d.child i b
  let e := d.get j
  (d.valid j ∧ i < j ∧ e.parent = i) ∧
  (d.ty i = d.ty j ∧ d.birth j = (d.get i).split) ∧
  (e.active = b ∧ e.keep = if b then j else (d.get i).keep)

def partitions (i : Ctx) : Prop :=
  let l := d.get (d.child i false)
  let r := d.get (d.child i true)
  l.tin.toNat = (d.get i).tin.toNat + 1 ∧
  r.tin.toNat = l.last.toNat + 1 ∧
  r.last = (d.get i).last

def children (i : Ctx) : Prop :=
  d.valid i → ¬d.leaf i →
    let x := d.child i false
    let y := d.child i true
    (onEdge d i false ∧ onEdge d i true) ∧ partitions d i ∧
    ((d.get x).mask = (d.get y).mask ∧ d.twice x = d.twice y)

def rootK (t : Ty) (g : GI) : Prop :=
  g.stab t → d.K (d.root t) g

abbrev Grp := BitVec 10

def member (k : Grp) (g : GI) : Bool := d.groups.row (k ++ g).toNat

variable (a : Hints)

def maskRep (i : Ctx) : Prop :=
  d.valid i ∧ (d.get i).active ∧ a.repr i = i

def sameMask (i j : Ctx) : Prop :=
  d.ty i = d.ty j ∧ (d.get i).grp = (d.get j).grp ∧
  (d.get i).mask = (d.get j).mask

def atNode (i : Ctx) : Prop :=
  d.valid i →
    let e := d.get i
    (e.tin ≤ e.last ∧ a.inv.row e.tin.toNat = i) ∧
    (d.birth i ≤ e.split ∧ d.anc (d.root (d.ty i)) i) ∧
    (d.K i 0 ∧ (e.grp ++ 2047#11) < a.kSize ∧
      (e.mask ++ 1023#10) < a.mSize) ∧
    (e.active → maskRep d a (a.repr i) ∧ sameMask d i (a.repr i))

def closureK (k : Grp) (g h : GI) : Prop :=
  (k ++ g) < a.kSize → member d k g →
  (k ++ h) < a.kSize → member d k h →
    member d k (g.comp h) ∧ member d k g.inv

def upK (i : Ctx) (g : GI) : Prop :=
  d.valid i →
  ((d.get i).grp ++ g) < a.kSize → d.K i g →
    g.stab (d.ty i) ∧ d.K (d.get i).parent g

def masks (i : Ctx) (g : GI) (p : Q) : Prop :=
  maskRep d a i →
  ((d.get i).grp ++ g) < a.kSize → d.K i g →
  ((d.get i).mask ++ p.idx) < a.mSize → d.hit i p →
  p.ty = d.ty i →
    d.hit i (g.q p)

end Checks

/-- The tree dictionary passes local checks. -/
structure Cert (d : Tree) where
  hints : Checks.Hints
  root : ∀ t, Checks.atRoot d t
  children : ∀ i, Checks.children d i
  rootK : ∀ t g, Checks.rootK d t g
  node : ∀ i, Checks.atNode d hints i
  closureK : ∀ k g h, Checks.closureK d hints k g h
  upK : ∀ i g, Checks.upK d hints i g
  masks : ∀ i g p, Checks.masks d hints i g p

end Tree
end OAI.Geometry.PlaneColoring.Band
