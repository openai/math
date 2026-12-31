module

public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node
public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# Payoff goals for Band

The only Band certification goals needed by Knots are refutations
of `FailNode`, `FailPipe`, `FailSpacing`, `FailLink`
below in a concrete finite environment.

`Biases` selects a wide diagonal for each D context. We need it to
work on leaves. By the mark rule we get hits for each outside color.
`FailLink` compares the choices at two ends of a D-D edge.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Payoff
open Pipes Book SIMD

structure Bias where
  flip : Bool
  demand4 : Mark
  demand5 : Mark
deriving Inhabited, Codec

-- Sparse whitelist of surviving D contexts. Index only needs to
-- be correct on the actual leaves.
abbrev Slot := BitVec 12

structure BiasRow where
  live : Bool
  ctx : Ctx
  data : Bias
deriving Inhabited, Codec

structure Biases where
  rows : Table BiasRow
  index : Table Slot

def slot (t : Biases) (i : Ctx) : Slot := t.index.row i.toNat

def bias (t : Biases) (i : Ctx) : Bias :=
  (t.rows.row (slot t i).toNat).data

def Live (t : Biases) (i : Ctx) (z : Slot) : Prop :=
  slot t i = z ∧ (t.rows.row z.toNat).live ∧ i = (t.rows.row z.toNat).ctx

def Bias.wide (b : Bias) : Mask := if b.flip then 10 else 5
def Bias.nar (b : Bias) : Mask := 15 &&& ~~~b.wide

def wanted (b : Bias) (x : Bool) : Mark := if x then b.demand5 else b.demand4
def outer (x : Bool) : Mask := if x then 32 else 16
def sub (a b : Mask) : Prop := (a &&& b) = a

def toD (q : Q) : Prop := q.on ∧ q.back.ty = 0

def tip (q : Q) (n : Mask) : Prop :=
  (q.l = n ∨ q.r = n) ∧ q.l ≠ q.r

def Hit (b : Bias) (q : Q) (x : Bool) : Prop :=
  q.on ∧
  (15 &&& q.pal) = b.wide ∧
  sub (outer x) q.pal ∧
  (maskCount ((b.wide ||| outer x) &&& q.g.color q.back.ty.mark)).ult 2

def PipeGoal (d : Tree) (b : Bias) (q : Q) (x : Bool) : Prop :=
  (q.on → sub b.nar q.pal → q.back.ty = 0) ∧
  (d.hit (wanted b x) q → Hit b q x)

def SideN (b : Bias) (q : Q) : Prop := toD q ∧ tip q b.nar

-- End summary for a D-D edge. All masks in spine coordinates.
structure Tips where
  wide : Mask
  nar : Mask
  pal : Mask
  tips : Prop
  warm : Prop

def narrow (x y : Tips) : Prop :=
  x.tips ∧ y.tips ∧
  sub x.nar y.pal ∧ sub y.nar x.pal ∧ maskCount (x.nar &&& y.nar) = 1

def wide (x y : Tips) : Prop :=
  ¬x.tips ∧ ¬y.tips ∧
  sub x.wide y.pal ∧ sub y.wide x.pal ∧ maskCount (x.wide &&& y.wide) = 1 ∧
  maskCount (x.pal &&& y.pal) = 3

def shaft (x y : Tips) : Prop :=
  ¬x.tips ∧ ¬y.tips ∧
  x.nar = y.wide ∧ ~~~x.pal = y.nar ∧ x.wide = ~~~y.pal ∧
  x.warm ∧ ¬y.warm

def EdgeGoal (x y : Tips) : Prop :=
  narrow x y ∨ wide x y ∨ shaft x y ∨ shaft y x

def endOf (b : Bias) (sp : Spine) (r : Bool) (g : GI) : Tips :=
  let q := g.q (sp.pivot r)
  let h := (sp.g r).comp g.inv
  { wide := h.color b.wide
    nar := h.color b.nar
    pal := h.color 15
    tips := tip q b.nar
    warm := q.heat false ∨ q.heat true }

def NodeGoal (d : Tree) (t : Biases) (i : Ctx) (x : Bool) : Prop :=
  d.ty i ≠ 1 ∧ (d.ty i = 0 → Live t i (slot t i) ∧ d.mark i (wanted (bias t i) x))

variable {H : Cover} {s : Score H} {d : Tree} [d.Good]
variable (p : PreferredFrames d s) (t : Biases)

structure FailNode : Prop where
  out : ∃ (i : Ctx) (x : Bool),
    d.valid i ∧ d.leaf i ∧ ¬NodeGoal d t i x ∧
    p.node.Has i

structure FailPipe : Prop where
  out : ∃ (z : Slot) (i : Ctx) (q : Q) (x : Bool),
    Live t i z ∧
    q.ty = 0 ∧
    ¬PipeGoal d (bias t i) q x ∧
    p.node.Sym i q

structure FailSpacing : Prop where
  out : ∃ (z : Slot) (i : Ctx) (q r : Q) (g : GapI),
    Live t i z ∧
    q.ty = 0 ∧ r.ty = 0 ∧
    SideN (bias t i) q ∧ toD r ∧ (g = 2 ∨ g = 10) ∧
    p.node.Sym i q ∧ p.node.Sym i r ∧
    p.node.Pair i q g r

variable (A : Atlas) (w : RayId → Wants)
  [Sound] [Census s] [A.Correct] [A.Good s]

structure FailLink : Prop where
  out : ∃ (z z' : Slot) (i j : Ctx) (sp : Spine) (g h : GI),
    Live t i z ∧
    Live t j z' ∧
    sp.valid ∧ sp.ty false = 0 ∧ sp.ty true = 0 ∧
    g.stab 0 ∧ h.stab 0 ∧
    ¬EdgeGoal (endOf (bias t i) sp false g) (endOf (bias t j) sp true h) ∧
    p.node.Sym i (g.q (sp.pivot false)) ∧ p.node.Sym j (h.q (sp.pivot true)) ∧
    (edgeSetup A p w).Has ⟨sp,⟨i,g⟩,⟨j,h⟩,.any⟩

end OAI.Geometry.PlaneColoring.Band.Payoff
