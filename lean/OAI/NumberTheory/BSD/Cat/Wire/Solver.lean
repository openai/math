module

public import OAI.NumberTheory.BSD.Cat.Wire.Runs
public meta import Lean.Expr
public meta import Std.Data.HashMap.Basic

/-!
# String diagram solver

Pure proof-term generator shared by the category-specific front ends.
-/

public meta section

namespace OAI.NumberTheory.BSD.Cat.Wire.Solver
open Lean

structure Ambient where
  /-- Hom universe, object universe. -/
  levels : List Level
  /-- Category type, Category instance, MonoidalCategory instance, SymmetricCategory instance. -/
  args : Array Expr
  unit : Expr
  pair : Expr → Expr → Expr

inductive Wires (α : Type)
  | unit
  | atom (a : α)
  | pair (l r : Wires α)
  deriving BEq

inductive Structural
  | id
  | braid (inv : Bool)
  | assoc (inv : Bool)
  | left (inv : Bool)
  | right (inv : Bool)

structure Box where
  hom : Expr
  /-- Inverse arrow and proof that `hom ≫ inverse = 𝟙 _`. -/
  undo : Option (Expr × Expr) := none

/--
Input from a front end. Types laid out as `Wires Expr`; domain given
separately. Each node includes a `hom` expression; proof arguments
relate it to its children. Structural nodes must definitionally
realize their indicated arrows.
-/
inductive Diagram
  | box (b : Box) (output : Wires Expr)
  | wire (s : Structural) (hom : Expr)
  | seq (f g : Diagram) (hom proof : Expr) -- hom = f ≫ g
  | par (f g : Diagram) (hom proof : Expr) -- hom = f ⊗ₘ g
  | via (f : Diagram) (hom proof : Expr) -- hom = f

def Diagram.hom : Diagram → Expr
  | .box b _ => b.hom
  | .wire _ h | .seq _ _ h _ | .par _ _ h _ | .via _ h _ => h

/-! ## Skeleton computation

Trace the two circuits. Assign unique wire keys internally and find
a common coloring. Also record cancellation steps.
-/

private def mismatch := "internal wire mismatch"

private abbrev Thread := Nat × Expr
private abbrev Bus := Wires Thread

private structure Node where
  input : Bus
  output : Bus
  box? : Option Box
  live : Bool := true

-- Node zero is a boundary marker, tying the output back to the
-- input for matching purposes. Other nodes are in chronological order.
private abbrev Circuit := Array Node

private structure SimState where
  fresh : Nat
  gates : Array Node := #[]

private abbrev SimM := StateT SimState (Except String)

private def spawn : Wires Expr → SimM Bus
  | .unit => return .unit
  | .atom x => do
    let i := (← get).fresh
    modify fun s => {s with fresh := i+1}
    return .atom (i, x)
  | .pair l r => return .pair (← spawn l) (← spawn r)

private def simWire : Structural → Bus → SimM Bus
  | .id, x => return x
  | .braid _, .pair l r => return .pair r l
  | .assoc false, .pair (.pair x y) z => return .pair x (.pair y z)
  | .assoc true, .pair x (.pair y z) => return .pair (.pair x y) z
  | .left false, .pair .unit x => return x
  | .left true, x => return .pair .unit x
  | .right false, .pair x .unit => return x
  | .right true, x => return .pair x .unit
  | _, _ => throw mismatch

private def sim : Diagram → Bus → SimM Bus
  | .wire s _, x => simWire s x
  | .box b o, x => do
    let y ← spawn o
    modify fun s => {s with gates := s.gates.push ⟨x, y, b, true⟩}
    return y
  | .seq f g _ _, x => do sim g (← sim f x)
  | .par f g _ _, input => do
    let .pair x y := input | throw mismatch
    return .pair (← sim f x) (← sim g y)
  | .via f _ _, x => sim f x

private def simulate (fresh : Nat) (input : Wires Expr) (d : Diagram) :
    Except String (Circuit × Nat) := do
  let (x, s) ← (spawn input).run {fresh}
  let (y, s) ← (sim d x).run s
  return (#[⟨y, x, none, true⟩] ++ s.gates, s.fresh)

private def wires (x : Bus) : List Thread :=
  go x []
where
  go : Bus → List Thread → List Thread
    | .unit, xs => xs
    | .atom a, xs => a :: xs
    | .pair l r, xs => go l (go r xs)

private def like : Bus → Bus → Bool
  | .unit, .unit => true
  | .atom a, .atom b => a.2 == b.2
  | .pair l r, .pair s t => like l s && like r t
  | _, _ => false

private abbrev Map := Std.HashMap Nat Nat

private def dye (ρ : Map) : Bus → Bus
  | .unit => .unit
  | .atom (i,x) => .atom (ρ.getD i i, x)
  | .pair l r => .pair (dye ρ l) (dye ρ r)

private def rename (c : Circuit) (ρ : Map) : Circuit :=
  c.map fun n => {n with input := dye ρ n.input, output := dye ρ n.output}

private structure Plan where
  circuit : Circuit
  deletes : Array (Nat × Nat) := #[]

/--
Cancel nodes i then j, provided they're connected inverses.
Dye every wire in the original circuit by a final key by composing
bypass identifications. To see these final keys are still valid at
every step, think of reversing deletions:
the intervening gates don't touch the bypass wires; by induction
their colors are distinct from the colors touched by those gates.
Replace those bypass wires across the interval by fresh middle wires,
putting back the two inverse gates.
-/
private def tryDelete (p : Plan) (i j : Nat) (allowEmpty : Bool) : Option Plan := do
  let f ← p.circuit[i]?
  guard f.live
  let (g', _) ← (← f.box?).undo
  let g ← p.circuit[j]?
  guard g.live
  guard (g' == (← g.box?).hom)
  guard (f.output == g.input && like f.input g.output)
  unless allowEmpty do guard (!(wires f.output).isEmpty)
  let mut ρ : Map := {}
  for x in wires f.input, y in wires g.output do
    ρ := ρ.insert y.1 x.1
  let c := (p.circuit.modify i (fun n => {n with live := false})).modify j
    (fun n => {n with live := false})
  return ⟨rename c ρ, p.deletes.push (i,j)⟩

private def reduce (plan : Plan) (allowEmpty : Bool) : Plan := Id.run do
  let mut p := plan
  for j in [2:p.circuit.size] do
    for d in [1:j] do
      if let some q := tryDelete p (j-d) j allowEmpty then
        p := q
        break
  return p

private structure Graph where
  nodes : Circuit
  live : Array Nat := #[]
  source : Map := {}
  sink : Map := {}

private def graph (nodes : Circuit) : Graph := Id.run do
  let mut live := #[]
  let mut source : Map := {}
  let mut sink : Map := {}
  for n in nodes, i in [:nodes.size] do
    if n.live then
      live := live.push i
      for (w,_) in wires n.output do source := source.insert w i
      for (w,_) in wires n.input do sink := sink.insert w i
  return {nodes, live, source, sink}

private structure Matching where
  node : Map := {}
  back : Map := {}
  color : Map := {}

/-- Force a node match and propagate through its connected component. -/
private def anchor (g h : Graph) (m : Matching) (i j : Nat) : Option Matching := do
  let mut node := m.node
  let mut back := m.back
  let mut color := m.color
  let mut todo := [(i,j)]
  for _ in [:2 * g.source.size + 1] do
    let (a,b) :: rest := todo | break
    todo := rest
    if let some b' := node[a]? then
      guard (b == b')
      continue
    guard (!(back.contains b))
    node := node.insert a b
    back := back.insert b a
    let x ← g.nodes[a]?
    let y ← h.nodes[b]?
    guard (x.box?.map Box.hom == y.box?.map Box.hom)
    guard (like x.input y.input && like x.output y.output)
    for (w,_) in wires x.input, (v,_) in wires y.input do
      guard (color.getD w v == v)
      color := color.insert w v
      todo := ((← g.source[w]?), (← h.source[v]?)) :: todo
    for (w,_) in wires x.output, (v,_) in wires y.output do
      guard (color.getD w v == v)
      color := color.insert w v
      todo := ((← g.sink[w]?), (← h.sink[v]?)) :: todo
  guard todo.isEmpty
  return ⟨node, back, color⟩

private def findMatch (g h : Graph) : Option Matching := do
  guard (g.live.size == h.live.size && g.source.size == h.source.size)
  let mut m ← anchor g h {} 0 0
  for i in g.live do
    unless m.node.contains i do
      m ← h.live.findSome? (anchor g h m i)
  return m

private def align (p q : Plan) : Option (Plan × Plan × Map) := do
  let m ← findMatch (graph p.circuit) (graph q.circuit)
  return ({p with circuit := rename p.circuit m.color}, q, m.node)

private def plan (x y : Circuit) : Except String (Plan × Plan × Map) := do
  let p : Plan := {circuit := x}
  let q : Plan := {circuit := y}
  if let some r := align p q then return r
  let p := reduce p false
  let q := reduce q false
  if let some r := align p q then return r
  if let some r := align (reduce p true) (reduce q true) then return r
  throw "string diagrams differ (checked boxes syntactically; tried greedy iso cancellation)"


/-! ## Proof emission -/

private def Ambient.call (c : Ambient) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkAppN (mkConst n c.levels) c.args) xs

-- For a wide mask, represent by the xor of two literals, splitting
-- so their low bits also vary. Avoids clustering of expression
-- hashes for masks with a single bit set in a high position.
private def num (n : Nat) : Expr :=
  if n < 2147483648 then mkRawNatLit n
  else
    let low := n % 1000000007
    mkApp2 (mkConst ``Nat.xor) (mkRawNatLit (n ^^^ low)) (mkRawNatLit low)

private def reflTrue :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def reflN (n : Nat) :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (num n)

private def part (a b : Nat) : Expr :=
  let s := a ||| b
  mkAppN (mkConst ``Part.mk) #[num a, num b, num s, reflN 0, reflN s]

private structure Entry where
  obj : Expr
  mask : Nat
  enc : Expr

private def Entry.m (x : Entry) := num x.mask

private structure Subtree where
  support : Nat
  expr : Expr
  picks : Array (Nat × Entry)

private def singletonTree (c : Ambient) (bit w : Nat) (x : Expr) : Subtree :=
  let s := 1 <<< bit
  let args := #[x, num bit, num s, reflTrue]
  ⟨s, c.call ``leaf args, #[(w, ⟨x, s, c.call ``pickLeaf args⟩)]⟩

private def pairTree (c : Ambient) (l r : Subtree) : Subtree :=
  let s := l.support ||| r.support
  let args := #[num l.support, num r.support, num s, reflN s, l.expr, r.expr]
  let liftPicks (t : Subtree) (n : Name) : Array (Nat × Entry) := t.picks.map fun (w,x) =>
    (w, {x with enc := mkApp4 (c.call n args) x.m x.obj (reflN 0) x.enc})
  ⟨s, c.call ``branch args, liftPicks l ``pickLeft ++ liftPicks r ``pickRight⟩

private structure Paint extends Ambient where
  palette : Expr
  picks : Std.HashMap Nat Entry

private def paint (c : Ambient) (l r : Circuit) : Except String Paint := do
  let mut seen : Map := {}
  let mut layer := #[]
  -- Output ports (including boundary) cover all keys.
  for n in l ++ r do
    for (w,x) in wires n.output do
      unless seen.contains w do
        seen := seen.insert w w
        layer := layer.push (singletonTree c layer.size w x)
  if layer.isEmpty then layer := layer.push (singletonTree c 0 0 c.unit)
  for _ in [:layer.size] do
    if layer.size == 1 then break
    let mut next := #[]
    for i in [0:layer.size:2] do
      let some a := layer[i]? | throw mismatch
      let t := match layer[i+1]? with
        | none => a
        | some b => pairTree c a b
      next := next.push t
    layer := next
  let some t := layer[0]? | throw mismatch
  return ⟨c, c.call ``Tree.palette #[num t.support, t.expr], .ofArray t.picks⟩

private def Paint.app (p : Paint) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (p.call n #[p.palette]) xs

private inductive Layout
  | tip (e : Entry)
  | join (e : Entry) (l r : Layout)

private def Layout.e : Layout → Entry
  | .tip x | .join x _ _ => x

private def Paint.empty (p : Paint) : Layout :=
  .tip ⟨p.unit, 0, p.app ``Palette.emp #[]⟩

private def Paint.join (p : Paint) (l r : Layout) : Layout :=
  let x := l.e
  let y := r.e
  let m := x.mask ||| y.mask
  .join ⟨p.pair x.obj y.obj, m, p.app ``Palette.encPair
    #[x.obj, y.obj, x.m, y.m, num m, x.enc, y.enc, part x.mask y.mask]⟩ l r

private def Paint.layout (p : Paint) : Bus → Except String Layout
  | .unit => return p.empty
  | .atom (w, _) => do
    let some x := p.picks[w]? | throw mismatch
    return .tip x
  | .pair l r => return p.join (← p.layout l) (← p.layout r)

private def one (x : Entry) := #[x.obj, x.m, x.enc]

private def braidArgs (x y : Entry) :=
  #[x.obj, y.obj, x.m, y.m, num (x.mask ||| y.mask), x.enc, y.enc, part x.mask y.mask]

private def assocArgs (x y z : Entry) : Array Expr :=
  let a := x.mask
  let b := y.mask
  let c := z.mask
  let ab := a ||| b
  let bc := b ||| c
  #[x.obj, y.obj, z.obj, x.m, y.m, z.m, num ab, num bc, num (ab ||| c),
    x.enc, y.enc, z.enc, part a b, part ab c, part b c, part a bc]

open Palette

private def structural (p : Paint) : Structural → Layout → Except String (Layout × Expr)
  | .id, x => return (x, p.app ``Coherent.id (one x.e))
  | .braid false, .join _ x y =>
    return (p.join y x, p.app ``Coherent.braid (braidArgs x.e y.e))
  | .braid true, .join _ y x =>
    return (p.join x y, p.app ``Coherent.braidInv (braidArgs x.e y.e))
  | .assoc false, .join _ (.join _ x y) z =>
    return (p.join x (p.join y z), p.app ``Coherent.assoc (assocArgs x.e y.e z.e))
  | .assoc true, .join _ x (.join _ y z) =>
    return (p.join (p.join x y) z, p.app ``Coherent.assocInv (assocArgs x.e y.e z.e))
  | .left false, .join _ _ x =>
    return (x, p.app ``Coherent.unitLeft (one x.e))
  | .left true, x =>
    return (p.join p.empty x, p.app ``Coherent.unitLeftInv (one x.e))
  | .right false, .join _ x _ =>
    return (x, p.app ``Coherent.unitRight (one x.e))
  | .right true, x =>
    return (p.join x p.empty, p.app ``Coherent.unitRightInv (one x.e))
  | _, _ => throw mismatch

private structure Op where
  src : Entry
  dst : Entry
  hom : Expr

private def Op.args (f : Op) :=
  #[f.src.m, f.dst.m, f.src.obj, f.dst.obj, f.src.enc, f.dst.enc, f.hom]

private structure Setup extends Paint where
  start : Layout

private def Setup.i (p : Setup) := p.start.e.m

private structure Acc where
  mask : Nat
  hom : Expr

private def Acc.m (k : Acc) := num k.mask

private def Setup.initAcc (p : Setup) : Acc :=
  ⟨p.start.e.mask, p.app ``Palette.start #[p.i]⟩

private def spectator (k : Acc) (x : Entry) := k.mask ^^^ x.mask

private def after (k : Acc) (f : Op) := spectator k f.src ||| f.dst.mask

private def Setup.stepArgs (p : Setup) (k : Acc) (f : Op) : Array Expr :=
  let s := spectator k f.src
  #[p.i, num s, k.m, num (after k f)] ++ f.args ++
    #[part f.src.mask s, part f.dst.mask s, k.hom]

private def Setup.advance (p : Setup) (k : Acc) (f : Op) : Acc :=
  ⟨after k f, p.app ``Palette.step (p.stepArgs k f)⟩

-- Common arguments to tensor (execute two gates sequentially)
-- and slide (swap independent gates).
private def stateMask (s : Nat) (x y : Entry) :=
  num (x.mask ||| y.mask ||| s)

private def stateArgs (s : Nat) (x y : Entry) :=
  let m := x.mask ||| y.mask
  #[num m, part x.mask y.mask, part m s]

private def turnArgs (s : Nat) (f : Op) (y : Entry) :=
  let t := y.mask ||| s
  #[num t, part y.mask s, part f.src.mask t, part f.dst.mask t]

private def Setup.grid (p : Setup) (s : Nat) (f g : Op) : Array Expr :=
  #[p.i, num s,
    stateMask s f.src g.src, stateMask s f.dst g.src, stateMask s f.dst g.dst] ++
  f.args ++ g.args ++
  stateArgs s f.src g.src ++ stateArgs s f.dst g.src ++ stateArgs s f.dst g.dst ++
  turnArgs s f g.src ++ turnArgs s g f.dst

private structure Gate extends Op where
  idx : Nat
  undoProof : Option Expr

private structure Cert where
  output : Layout
  acc : Acc
  proof : Expr

-- Linear traversal (with layout construction for box ports).
-- State is the schedule emitted so far. The current global state
-- determines all spectator masks.
private abbrev CompileM := StateT (Array Gate) (Except String)

private def traceDiagram (p : Setup) (c : Circuit) :
    Diagram → Layout → Acc → CompileM Cert
  | .box b _, i, k => do
    let j := (← get).size + 1
    let some n := c[j]? | throw mismatch
    let o ← p.layout n.output
    let f := Op.mk i.e o.e b.hom
    modify fun a => a.push ⟨f, j, b.undo.map Prod.snd⟩
    return ⟨o, p.advance k f, p.app ``Palette.atom (p.stepArgs k f)⟩

  | .wire w h, i, k => do
    let (o,hc) ← structural p.toPaint w i
    let x := i.e
    let y := o.e
    let s := spectator k x
    let pr := p.app ``Palette.coherence
      #[p.i, num s, k.m, x.m, x.obj, y.obj, x.enc, y.enc, h, part x.mask s, k.hom, hc]
    return ⟨o, k, pr⟩

  | .via f h e, i, k => do
    let t ← traceDiagram p c f i k
    let x := i.e
    let y := t.output.e
    let s := spectator k x
    let pr := p.app ``Palette.rewriteGate
      #[p.i, num s, k.m, t.acc.m, x.m, y.m, x.obj, y.obj, x.enc, y.enc, h, f.hom,
        part x.mask s, part y.mask s, k.hom, t.acc.hom, e, t.proof]
    return ⟨t.output, t.acc, pr⟩

  | .seq f g h e, i, k => do
    let t ← traceDiagram p c f i k
    let u ← traceDiagram p c g t.output t.acc
    let x := i.e
    let y := t.output.e
    let z := u.output.e
    let s := spectator k x
    let pr := p.app ``Palette.compose
      #[p.i, num s, k.m, t.acc.m, u.acc.m, x.m, y.m, z.m,
        x.obj, y.obj, z.obj, x.enc, y.enc, z.enc, f.hom, g.hom, h,
        part x.mask s, part y.mask s, part z.mask s,
        k.hom, t.acc.hom, u.acc.hom, e, t.proof, u.proof]
    return ⟨u.output, u.acc, pr⟩

  | .par f g h e, i, k => do
    let .join v x y := i | throw mismatch
    let t ← traceDiagram p c f x k
    let u ← traceDiagram p c g y t.acc
    let args := p.grid (spectator k v) ⟨x.e,t.output.e,f.hom⟩ ⟨y.e,u.output.e,g.hom⟩
    let pr := p.app ``Palette.tensor (args ++
      #[h, k.hom, t.acc.hom, u.acc.hom, e, t.proof, u.proof])
    return ⟨p.join t.output u.output, u.acc, pr⟩

/-
Second half: prove equalities between terminal accumulators by
changing schedules.

A deletion edit has shape

    prefix f segment g suffix   -->   prefix segment suffix

where g is inverse to f; a move edit has shape

    prefix   segment g suffix   -->   prefix g segment suffix

Both are implemented by sliding g across segment: the two accumulators
after any segment gate are related by running g there. When we reach
g in the old schedule, this gives equality of accumulators and we
continue through suffix.
-/

private structure Comparison where
  old : Acc
  new : Acc
  proof : Expr

private def Setup.refl (p : Setup) (k : Acc) : Comparison :=
  ⟨k, k, p.app ``Palette.reflSlide #[p.i, k.m, k.hom]⟩

private def Setup.trans (p : Setup) (h j : Comparison) : Comparison :=
  ⟨h.old, j.new, p.app ``Palette.transSlide
    #[p.i, h.old.m, h.old.hom, h.new.hom, j.new.hom, h.proof, j.proof]⟩

private def Setup.symm (p : Setup) (h : Comparison) : Comparison :=
  ⟨h.new, h.old, p.app ``Palette.symmSlide
    #[p.i, h.old.m, h.old.hom, h.new.hom, h.proof]⟩

private def Setup.extend (p : Setup) (h : Comparison) (f : Gate) : Comparison :=
  ⟨p.advance h.old f.toOp, p.advance h.new f.toOp, p.app ``Palette.extendSlide
    (p.stepArgs h.old f.toOp ++ #[h.new.hom, h.proof])⟩

private def Setup.sweep (p : Setup) (g : Op) (seg tail : List Gate)
    (a b : Acc) (pr : Expr) : Comparison := Id.run do
  let mut k := a
  let mut l := b
  let mut run := pr
  for gate in seg do
    let f := gate.toOp
    let s := spectator k f.src ^^^ g.src.mask
    run := p.app ``Palette.slide (p.grid s f g ++
      #[stateMask s f.src g.dst] ++ stateArgs s f.src g.dst ++
      turnArgs s f g.dst ++ turnArgs s g f.src ++
      #[k.hom, l.hom, run])
    k := p.advance k f
    l := p.advance l f
  let e := p.app ``Palette.closeSlide (p.stepArgs k g ++ #[l.hom, run])
  return tail.foldl p.extend ⟨p.advance k g, l, e⟩

private def splitGate (todo : List Gate) (idx : Nat) :
    Except String (List Gate × Gate × List Gate) :=
  match todo.span (·.idx != idx) with
  | (pre, f :: post) => .ok (pre, f, post)
  | _ => .error mismatch

private def Setup.shorten (p : Setup) (finalAcc : Acc) (full : List Gate)
    (deletes : Array (Nat × Nat)) : Except String (List Gate × Comparison) := do
  let mut todo := full
  let mut cmp := p.refl finalAcc
  for (i,j) in deletes do
    let (pre,f,rest) ← splitGate todo i
    let (seg,g,tail) ← splitGate rest j
    let some e := f.undoProof | throw mismatch
    let k := pre.foldl (fun a x => p.advance a x.toOp) p.initAcc
    let pr := p.app ``Palette.cancel (p.stepArgs k f.toOp ++ #[g.hom, e])
    cmp := p.trans cmp (p.sweep g.toOp seg tail (p.advance k f.toOp) k pr)
    todo := pre ++ seg ++ tail
  return (todo, cmp)

private def Setup.reorder (p : Setup) (ids : Map) (finalAcc : Acc)
    (todo0 target : List Gate) : Except String Comparison := do
  let mut cmp := p.refl finalAcc
  let mut todo := todo0
  let mut k := p.initAcc
  for f in target do
    let some i := ids[f.idx]? | throw mismatch
    let (seg,g,tail) ← splitGate todo i
    let l := p.advance k g.toOp
    unless seg.isEmpty do
      let pr := p.app ``Palette.atom (p.stepArgs k g.toOp)
      cmp := p.trans cmp (p.sweep g.toOp seg tail k l pr)
    todo := seg ++ tail
    k := l
  return cmp

private def side (p : Setup) (d : Diagram) (pl : Plan) :
    Except String (Cert × List Gate × Comparison) := do
  let (t, gs) ← (traceDiagram p pl.circuit d p.start p.initAcc).run #[]
  let (rest, cmp) ← p.shorten t.acc gs.toList pl.deletes
  return (t, rest, cmp)

/-- Prepare a proof of equality of two diagrams. -/
def prove (c : Ambient) (input : Wires Expr) (f g : Diagram) : Except String Expr := do
  let (graph₁, fresh) ← simulate 0 input f
  let (graph₂, _) ← simulate fresh input g
  let (lhs, rhs, ids) ← plan graph₁ graph₂
  let dyeCtx ← paint c lhs.circuit rhs.circuit
  let some boundary := lhs.circuit[0]? | throw mismatch
  let p : Setup := ⟨dyeCtx, ← dyeCtx.layout boundary.output⟩
  let (t, left,  cmpL) ← side p f lhs
  let (u, right, cmpR) ← side p g rhs
  let cmp := p.trans cmpL (p.symm (p.trans cmpR (← p.reorder ids cmpR.new right left)))
  let x := p.start.e
  let y := t.output.e
  return p.app ``Palette.finish
    #[x.m, y.m, x.obj, y.obj, x.enc, y.enc, f.hom, g.hom, part x.mask 0, part y.mask 0,
      t.acc.hom, u.acc.hom, t.proof, u.proof, cmp.proof]

end OAI.NumberTheory.BSD.Cat.Wire.Solver
