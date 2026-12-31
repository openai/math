module
public meta import OAI.Tactic.ProofInput
public import OAI.Geometry.PlaneColoring.Band.Claim.Induction
public import OAI.Tactic.RelationalAlgebra.Access
public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

/-!
# Claim certificates

This generates proof terms for simultaneous well-founded induction of a
collection of Claims. Each Claim describes a condition imposed on one of the
geometric predicates. Some are goals (outright exclusion).

For one induction step, assume a counterexample to a Claim. The reified
geometric rules let us play challenges and obtain facts on witnesses.
From these, and from citing Claims at lesser rank, we obtain facts expressed
entirely as scalar terms (RelationalAlgebra). The final contradiction comes from an instance
of a theorem on such scalar terms (from RelationalAlgebra export, for the corresponding
Query), applied to those facts.

Metadata produced/used are not trusted. We generate raw terms
for checking by ordinary Lean.addDecl.
-/

open OAI.Tactic

meta section
namespace OAI.Geometry.PlaneColoring.Band.Claim.Meta

open Lean RelationalAlgebra

/-! ## Metadata format -/

structure Bits (α : Type) where
  r : α -- rank
  v : α -- valid
  g : α -- guard
  e : α -- effect
deriving Inhabited

def Bits.mapM {m : Type → Type} {α β : Type} [Monad m] (f : α → m β) (b : Bits α) : m (Bits β) := do
  return ⟨← f b.r, ← f b.v, ← f b.g, ← f b.e⟩

inductive Body where
  | atom (dec : Bool) (pred : Name) (key : Nat)
  | scalar (term : Nat)

structure Fact where
  index : Nat
  guard : Nat
  body : Body

structure Call where
  rule : Name
  parent : Nat
  play : Nat
  witness : Nat -- variable index
  facts : Array Fact

structure Cite where
  claim : Nat
  atom : Nat
  ix : Nat
  bits : Bits Nat -- instantiated at citation

structure Claim where
  pred : Name
  kw : Nat
  iw : Nat
  priority : Nat
  bits : Bits Nat
  calls : Array Call
  cites : Array Cite
  thm : Nat
  args : Array Nat
deriving Inhabited

structure Cert where
  w : Nat
  goals : Nat
  claims : Array Claim -- first `goals` are goals

namespace Parse

abbrev M := StateT String.Slice (Except String)

def word : M String := do
  let s := (← get).trimAsciiStart
  if s.isEmpty then throw "unexpected EOF"
  let w := s.takeWhile (!·.isWhitespace)
  set (s.dropWhile (!·.isWhitespace))
  return w.copy

def name : M Name := do return ((← word).splitOn ".").foldl .str .anonymous

def num : M Nat := do
  let s ← word
  let some n := s.toNat? | throw s!"not a Nat: {s}"
  return n

def array {α : Type} (f : M α) : M (Array α) := do
  let mut xs := #[]
  for _ in [:← num] do xs := xs.push (← f)
  return xs

def expect (token : String) : M Unit := do
  let s ← word
  unless token == s do throw s!"expected {token}, got {s}"

def bits : M (Bits Nat) := do return ⟨← num, ← num, ← num, ← num⟩

def body : M Body := do
  match ← word with
  | "atom" => return .atom false (← name) (← num)
  | "dec" => return .atom true (← name) (← num)
  | "scalar" => return .scalar (← num)
  | s => throw s!"unknown fact: {s}"

def fact : M Fact := do return ⟨← num, ← num, ← body⟩

def call : M Call := do
  expect "call"
  return ⟨← name, ← num, ← num, ← num, ← array fact⟩

def citation : M Cite := do
  expect "cite"
  return ⟨← num, ← num, ← num, ← bits⟩

def claim : M Claim := do
  expect "claim"
  return ⟨← name, ← num, ← num, ← num, ← bits,
    ← array call, ← array citation, ← (expect "thm" *> num), ← array num⟩

def cert : M Cert := do
  expect "claims"
  let d : Cert := ⟨← num, ← num, ← array claim⟩
  unless 0 < d.goals && d.goals ≤ d.claims.size do throw "goal count"
  unless (← get).trimAsciiStart.isEmpty do throw "unexpected trailing data"
  return d

end Parse

/-! ## Common Expr generation -/

def run (n : Name) (args : Array Expr) := mkAppN (mkConst n) args
def n := mkRawNatLit

def yes := mkLit 1 1

def mkNot (x : Expr) := run ``Op.not #[n 1, x]

def scoreEq (t s : Expr) :=
  mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Score) t s

def refl (ty x : Expr) :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty x

/-- Lightweight expression construction, no elaboration, inference, or
metavariables. We use fresh fvars temporarily to construct lambdas. -/
structure Binder where
  x : Expr
  name : Name
  type : Expr
  info : BinderInfo

def bind (name : Name) (ty : Expr) (info := BinderInfo.default) : CoreM Binder := do
  return ⟨mkFVar (← mkFreshFVarId), name, ty, info⟩

def closeWith (fn : Name → BinderInfo → Expr → Expr → Expr)
    (bs : Array Binder) (body : Expr) : Expr := Id.run do
  let mut xs := bs.map Binder.x
  let mut e := body.abstract xs
  for b in bs.reverse do
    xs := xs.pop
    e := fn b.name b.info (b.type.abstract xs) e
  return e

def pi := closeWith mkForall
def lam := closeWith mkLambda

def telescope (type : Expr) : CoreM (Array Binder) := do
  let mut xs := #[]
  let mut bs := #[]
  let mut tail := type
  while let .forallE name ty e bi := tail do
    let b ← bind name (ty.instantiateRev xs) bi
    xs := xs.push b.x
    bs := bs.push b
    tail := e
  return bs

/-- Context shared through the generated induction. -/
structure Ctx extends Cert where
  ra : Export
  ns : Name -- instantiated schema
  aux : Name -- namespace for generated auxiliaries
  bs : Array Binder -- environment telescope
  xs : Array Expr

namespace Ctx

variable (c : Ctx)

def count := c.claims.size

def addThm (name : Name) (type value : Expr) : CoreM Unit := do
  addDecl (.thmDecl { name, levelParams := [],
                       type := pi c.bs type, value := lam c.bs value })

/-! **Bundles.**
We do one simultaneous induction over a score triple in lex order
(rank, priority, predicate-specific hidden measure).
We package all Claims *at* a score in a balanced tree.
Heap numbering: node 1=root (all), children of i are 2i and 2i+1,
node count+i for the i-th leaf.

At each leaf we have ∀ key index, if their score matches, then the
Claim conclusion at these arguments.
-/

def nodeName (j : Nat) := c.aux.str s!"N{j}"
def node (j : Nat) := run (c.nodeName j) c.xs
def all := c.node 1

def addNode (j : Nat) (body : Expr) : CoreM Unit := do
  let name := c.nodeName j
  let value := lam c.bs body
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  modifyEnv (addNoncomputable · name)
  addDecl (.defnDecl { name, levelParams := [], type := pi c.bs (mkConst ``Pack),
                       value, hints, safety := .safe })

/-- Predicate application at a key. -/
structure Atom where
  key : Expr
  p : Expr
  m : Expr -- μ
deriving Inhabited

def wrapper (suffix : Name) := run (c.ns ++ suffix) c.xs

def atom (pred : Name) (key : Expr) : Atom where
  key
  p := mkApp (c.wrapper (`pred ++ pred)) key
  m := mkApp (c.wrapper (`mu ++ pred)) key

/-- A Claim instantiated at a key and index. -/
structure Inst extends Atom, Bits Expr where
  pri : Nat
  score : Expr

def inst (i : Nat) (key : Expr) (b : Bits Expr) : Inst :=
  let cl := c.claims[i]!
  let a := c.atom cl.pred key
  let s := run ``pt #[n c.w, b.r, n cl.priority, a.m]
  ⟨a, b, cl.priority, s⟩

/-- These two are always RelationalAlgebra variable indices 0,1. -/
def kvars (key ix : Expr) : Std.HashMap Nat Expr :=
  ((∅ : Std.HashMap Nat Expr).insert 0 key).insert 1 ix

def atKI (i : Nat) (key ix : Expr) : Inst :=
  c.inst i key <|
    (c.claims[i]!.bits.mapM (c.ra.exprM fun _ j => (kvars key ix)[j]!)).run' {}

def ki (i : Nat) : CoreM (Binder × Binder) := do
  let k ← bind `k (mkBV c.claims[i]!.kw)
  let ix ← bind `ix (mkBV c.claims[i]!.iw)
  return (k, ix)

def nodes : CoreM Unit := do
  for i in [:c.count] do
    let s ← bind `s (mkConst ``Score)
    let (k, ix) ← c.ki i
    let u := c.atKI i k.x ix.x
    let p := run ``AtScore #[s.x, u.score, u.p, u.v, u.g, u.e]
    c.addNode (c.count+i) (lam #[s] (pi #[k, ix] p))
  for i in [1:c.count] do
    let j := c.count - i
    c.addNode j (run ``pair #[c.node (2*j), c.node (2*j+1)])

/-- Access a Claim from the root whenever its score matches. -/
def accName (i : Nat) := c.aux.str s!"acc{i}"

def acc (i : Nat) (k ix : Expr) :=
  mkApp2 (run (c.accName i) c.xs) k ix

partial def proj (j : Nat) : Expr :=
  if j ≤ 1 then run ``here #[c.all]
  else
    let l := 2 * (j / 2)
    run (if l == j then ``goL else ``goR)
      #[c.all, c.node l, c.node (l+1), proj (j/2)]

def accesses : CoreM Unit := do
  for i in [:c.count] do
    let (k, ix) ← c.ki i
    let u := c.atKI i k.x ix.x
    let type := pi #[k, ix] (run ``Access #[c.all, u.score, u.p, u.v, u.g, u.e])
    let h ← bind `h (mkApp c.all u.score)
    let value := lam #[k, ix, h]
      (mkApp5 (c.proj (c.count+i)) u.score h.x k.x ix.x
        (refl (mkConst ``Score) u.score))
    c.addThm (c.accName i) type value

/-! ## Building one induction step -/

/-- Guarded fact proof. -/
structure Guarded where
  guard : Expr
  proof : Expr
deriving Inhabited

structure Known extends Atom, Guarded where
  smaller? : Option Expr := none -- guarded proof of decrease from step root
deriving Inhabited

structure Work where
  vars : Std.HashMap Nat Expr
  cache : Std.HashMap Nat Expr := {}
  atoms : Array Known := #[]
  proofs : Array Expr := #[]

/-- A challenge witness not needed to derive any facts may be set to zero. -/
def assignment (vars : Std.HashMap Nat Expr) : Vars :=
  fun w i => vars.getD i (mkLit w 0)

/--
Variables are populated in witness order (term inputs always available,
or set to zero).
-/
def scalar (t : Nat) : StateM Work Expr := fun ⟨vs, cache, a, p⟩ =>
  let (e, cache) := (c.ra.exprM (assignment vs) t).run cache
  (e, ⟨vs, cache, a, p⟩)

/-- Compose guards, optimizing away literal True as in the claim crate. -/
def chain (a : Known) (q y fact : Expr) : Guarded :=
  if a.guard == yes then
    ⟨y, run ``firstTrue #[a.p,q,y,a.proof,fact]⟩
  else if y == yes then
    ⟨a.guard, run ``secondTrue #[a.p,q,a.guard,a.proof,fact]⟩
  else
    ⟨run ``Op.and #[n 1,a.guard,y], run ``both #[a.p,q,a.guard,y,a.proof,fact]⟩

def push (e : Expr) : StateM Work Unit := modify fun s => { s with proofs := s.proofs.push e }

def pushAtom (a : Known) : StateM Work Unit :=
  modify fun s => { s with atoms := s.atoms.push a }

def call (ch : Call) : StateM Work Unit := do
  let play ← c.scalar ch.play
  let a := (← get).atoms[ch.parent]!
  let wit := mkApp2 (c.wrapper (`witness ++ ch.rule)) a.key play
  modify fun s => { s with vars := s.vars.insert ch.witness wit }

  for f in ch.facts do
    let guard ← c.scalar f.guard
    let fact := mkApp2 (c.wrapper ((`fact ++ ch.rule).str s!"f{f.index}")) a.key play
    match f.body with
    | .scalar t =>
      let v ← c.scalar t
      let g := chain a (mkHolds v) guard fact
      if g.guard == yes then
        push (run ``unguard #[v,g.proof])
      else
        push (run ``imp #[g.guard,v,g.proof])
    | .atom dec pred key =>
      let b := c.atom pred (← c.scalar key)
      if dec then
        let lt := run ``Nat.lt #[b.m,a.m]
        let g := chain a (run ``And #[lt,b.p]) guard fact
        let args := #[g.guard, lt, b.p, g.proof]
        pushAtom ⟨b, ⟨g.guard, run ``sideR args⟩,
          if ch.parent == 0 then some (run ``sideL args) else none⟩
      else
        pushAtom ⟨b, chain a b.p guard fact, none⟩

/-- Score decrease test for citing v while proving u. -/
def rankTest (u v : Inst) (a : Known) : Expr × Expr := Id.run do
  let head := #[n c.w, u.r, v.r, n u.pri]
  let tail := #[u.m, v.m, a.guard]
  let args := head ++ #[n v.pri] ++ tail
  let weak := mkNot (run ``Op.ult #[n c.w, u.r, v.r])
  if v.pri < u.pri then
    let eq := refl (mkConst ``Bool) (mkConst ``Bool.true)
    return (weak, run ``tiePriority (args.push eq))
  if v.pri == u.pri then
    if let some d := a.smaller? then
      return (weak, run ``tieMeasure ((head ++ tail).push d))
  return (run ``Op.ult #[n c.w, v.r, u.r], run ``strict args)

/-- Citing a Claim gives one scalar fact. -/
def citation (u : Inst) (ih : Expr) (z : Cite) : StateM Work Unit := do
  let a := (← get).atoms[z.atom]!
  let ix ← c.scalar z.ix
  let v := c.inst z.claim a.key (← z.bits.mapM c.scalar)
  let (l, test) := c.rankTest u v a
  push (run ``cite #[c.all, u.score, v.score, a.guard, l, v.p, v.v, v.g, v.e,
    ih, test, a.proof, c.acc z.claim a.key ix])

/-- Get contradiction on hypotheses of a counterexample.
Starting proof IDs: valid, guard, and (bitwise) negated effect. -/
def contradiction (cl : Claim) (u : Inst) (ih : Expr) : StateM Work Expr := do
  for ch in cl.calls do c.call ch
  for z in cl.cites do c.citation u ih z
  let t := c.ra.theoremRef cl.thm
  let s ← get
  let args := t.vars.map (fun (w,i) => assignment s.vars w i)
  return run t.name (args ++ cl.args.map fun i => s.proofs[i]!)

def stepName (i : Nat) := c.aux.str s!"step{i}"

/-- Prove the step for one Claim by contradiction from failure of the effect. -/
def step (i : Nat) : CoreM Unit := do
  let cl := c.claims[i]!
  let s ← bind `score (mkConst ``Score)
  let hs ← bind `ih (run ``Down #[c.all,s.x])
  let (k, ix) ← c.ki i
  let vars := kvars k.x ix.x
  let (bits, start) := (cl.bits.mapM c.scalar).run {vars}
  let u := c.inst i k.x bits
  let eq ← bind `eqScore (scoreEq u.score s.x)
  let ih := run ``rekey #[c.all,s.x,u.score,hs.x,eq.x]

  let hv ← bind `hv (mkHolds u.v)
  let hg ← bind `hg (mkHolds u.g)
  let hp ← bind `hp u.p
  let he ← bind `he (mkHolds (mkNot u.e))
  let root : Known := ⟨u.toAtom, ⟨yes, run ``raw #[u.p,hp.x]⟩, none⟩

  let initial : Work := { start with proofs := #[hv.x,hg.x,he.x], atoms := #[root] }
  let contra := (c.contradiction cl u ih).run' initial
  let effect := run ``finish #[u.e, lam #[he] contra]

  let value := lam #[s,hs,k,ix,eq,hv,hg,hp] effect
  let type := run ``Step #[c.all, c.node (c.count+i)]
  c.addThm (c.stepName i) type value

/-! ## Finish -/

def doneName := c.aux.str "done"

partial def subtreeStep (j : Nat) : Expr :=
  if j >= c.count then run (c.stepName (j - c.count)) c.xs
  else
    let l := 2*j
    run ``pairStep #[c.all, c.node l, c.node (l+1), subtreeStep l, subtreeStep (l+1)]

def conclude : CoreM Unit :=
  c.addThm c.doneName (run ``Done #[c.all]) (run ``done #[c.all, c.subtreeStep 1])

/-- Extract unqualified goal conclusion via transfer theorem. -/
def result (i : Nat) : CoreM Unit := do
  let cl := c.claims[i]!
  let (k, _) ← c.ki i
  let ix := mkLit cl.iw 0
  let u := c.atKI i k.x ix
  let imposs := lam #[k] (run ``goal #[c.all, u.score, u.p, run c.doneName c.xs,
    c.acc i k.x ix])

  let transfer := c.ns ++ `transfer ++ cl.pred
  let value := run transfer (c.xs.push imposs)
  let mut tail := (← getConstInfo transfer).type
  for _ in c.xs do
    let .forallE _ _ b _ := tail | throwError "missing transfer parameters"
    tail := b
  let .forallE _ _ out _ := tail | throwError "missing transfer premise"
  if out.hasLooseBVar 0 then throwError "dependent transfer"
  let type := (out.lowerLooseBVars 1 1).instantiateRev c.xs
  c.addThm (c.ns ++ `goal ++ cl.pred) type value

def build : CoreM Unit := do
  c.nodes
  c.accesses
  for i in [:c.count] do c.step i
  c.conclude
  for i in [:c.goals] do c.result i

end Ctx

def replay (ns pkg : Name) (path : String) : CoreM Unit := withoutExporting do
  let cert ← IO.ofExcept <| Parse.cert.run' (← readTextInput path).toSlice
  let bs ← telescope (← getConstInfo (ns ++ `scope)).type
  let c : Ctx := {
    toCert := cert, ns, bs, xs := bs.map Binder.x
    ra := ← getExport pkg
    aux := mkPrivateName (← getEnv) (ns ++ `claimAux)
  }
  c.build

end OAI.Geometry.PlaneColoring.Band.Claim.Meta

open Lean

/--
Generate Claim proofs. Call after `ra_instance X using pkg ...` on the same
fully qualified namespaces. File as produced by claim::emit::emit.

For each requested goal (predicate name P), generates public `X.goal.P`
proving the conclusion of the transfer theorem (unpacked), over the common
environment telescope. Use public imports (including RelationalAlgebra exports).
-/
elab (name := OAI.Geometry.PlaneColoring.Band.Claim.Meta.claimsCommand) "ra_claims " ns:ident " using " pkg:ident path:str : command =>
  Elab.Command.liftCoreM <|
    OAI.Geometry.PlaneColoring.Band.Claim.Meta.replay ns.getId pkg.getId path.getString
