module

public import OAI.Analysis.Langlands.Growth.World.TacticRules
public import OAI.Analysis.Langlands.Growth.TacticProof

/-!
# Instantiating comparison rules

Build a `Problem` (linear inequalities under guards) from `Input` (facts
produced by the frontend). Use only the growth rules with these facts, and
only a bounded set of instances; no lemma database or general ematching.

### Small explicit constants

Detect rational scalars and produce certificates, for use e.g. in
`World.timesNonneg`.
-/

namespace OAI.Analysis.Langlands.Growth

public meta section

open Lean

def intExpr : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def nat? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | _ => none

/-- Bound the sizes of explicit constants and computations. -/
def small (x : Nat) : Bool := x.log2 < 1024

structure Number where
  n : Int
  d : Nat
  pf : Expr
  deriving Inhabited

namespace Number

def num (q : Number) : Expr := intExpr q.n
def den (q : Number) : Expr := mkRawNatLit q.d

variable (k : Kit)

def inv (x : Expr) (q : Number) : Number :=
  match q.n with
  | .ofNat 0 => ⟨0, 1, k.app ``World.qInvZero #[x, q.den, q.pf]⟩
  | .ofNat (n + 1) => ⟨q.d, n + 1, k.app ``World.qInvPos #[x, mkRawNatLit n, q.den, q.pf]⟩
  | .negSucc n => ⟨-q.d, n + 1, k.app ``World.qInvNeg #[x, mkRawNatLit n, q.den, q.pf]⟩

def mk? (n : Int) (d : Nat) (p : Expr) : Option Number :=
  if small n.natAbs && small d then some ⟨n, d, p⟩ else none

def binop? (x y : Expr) (q r : Number) (rule : Name) : Option Number :=
  let r := if rule == ``World.qDiv then inv k y r else r
  let n :=
    if rule == ``World.qAdd then q.n * r.d + q.d * r.n
    else if rule == ``World.qSub then q.n * r.d - q.d * r.n
    else q.n * r.n
  mk? n (q.d * r.d)
    (k.app rule #[x, y, q.num, r.num, q.den, r.den, q.pf, r.pf])

def npow? (x : Expr) (n : Nat) (q : Number) : Option Number := do
  guard (n ≤ 1024 && q.n.natAbs.log2 * n < 1024 && q.d.log2 * n < 1024)
  mk? (q.n ^ n) (q.d ^ n) (k.app ``World.qPow #[x, q.num, q.den, mkRawNatLit n, q.pf])

def ipow? (x : Expr) (n : Int) (q : Number) : Option Number := do
  let m := n.natAbs
  let q ← npow? k x m q
  let e := mkRawNatLit m
  let q := if n < 0 then inv k (k.app ``World.npow #[x, e]) q else q
  let rule := if n < 0 then ``World.qIPowNeg else ``World.qIPowPos
  return { q with pf := k.app rule #[x, e, q.num, q.den, q.pf] }

def integer? (y : Expr) (q : Number) : Option (Int × Expr) :=
  let n := q.n / q.d
  if n * q.d == q.n then
    some (n, k.app ``World.qInteger #[y, intExpr n, q.den, q.pf])
  else none

def rpow? (x y : Expr) (q r : Number) : Option Number := do
  let (n, e) ← integer? k y r
  let q ← ipow? k x n q
  return { q with pf := k.app ``World.qRPow #[x, y, intExpr n, e, q.num, q.den, q.pf] }

/-- Sign rule (equality with zero, or strict inequality). -/
def signRule (x : Expr) (q : Number) : Expr :=
  match q.n with
  | .ofNat 0 => k.app ``World.qEqZero #[x, q.den, q.pf]
  | .ofNat (n + 1) => k.app ``World.qPos #[x, mkRawNatLit n, q.den, q.pf]
  | .negSucc n => k.app ``World.qNegLt #[x, mkRawNatLit n, q.den, q.pf]

/-- Equality or disequality with zero, according as numerator zero or not. -/
def eqz (x : Expr) (q : Number) : Expr :=
  let p := signRule k x q
  if q.n == 0 then p
  else k.app (if q.n < 0 then ``World.nzOfNeg else ``World.nzOfPos) #[x, p]

private def sci? (a b c : Expr) : Option Number := do
  let m ← nat? a
  let e ← nat? c
  guard (small m && e ≤ 308)
  if b.isConstOf ``Bool.true then
    mk? m (10 ^ e) (k.app ``World.qSciT #[a, c])
  else if b.isConstOf ``Bool.false then
    mk? (↑(m * 10 ^ e)) 1 (k.app ``World.qSciF #[a, c])
  else none

abbrev Cache := Std.HashMap Expr (Option Number)

private abbrev M := OptionT (StateM Cache)

private partial def eval (z : Expr) : M Number := do
  if let some q := (← get)[z]? then return ← liftOption q
  let q ← liftM (go ()).run
  modify (·.insert z q)
  liftOption q
where
  go (_ : Unit) : M Number := do
    let last := z.appArg!
    let bin (rule : Name) : M Number := do
      let x := z.appFn!.appArg!
      liftOption (binop? k x last (← eval x) (← eval last) rule)
    match z.getAppFn.constName! with
    | ``World.zro => return ⟨0, 1, k.app ``World.qZero⟩
    | ``World.one => return ⟨1, 1, k.app ``World.qOne⟩
    | ``World.nat =>
        liftOption (mk? (← liftOption (nat? last)) 1 (k.app ``World.qNat #[last]))
    | ``World.sci =>
        liftOption (sci? k z.appFn!.appFn!.appArg! z.appFn!.appArg! last)
    | ``World.neg =>
        let q ← eval last
        return ⟨-q.n, q.d, k.app ``World.qNeg #[last, q.num, q.den, q.pf]⟩
    | ``World.inv => return inv k last (← eval last)
    | ``World.add => bin ``World.qAdd
    | ``World.sub => bin ``World.qSub
    | ``World.mul => bin ``World.qMul
    | ``World.div => bin ``World.qDiv
    | ``World.rpow =>
        let x := z.appFn!.appArg!
        liftOption (rpow? k x last (← eval x) (← eval last))
    | _ => failure

def eval? (z : Expr) : StateM Cache (Option Number) := (eval k z).run

end Number

/-- A lemma application proving a fact. Conclusion must follow the syntax of growth lemmas,
with canonical atoms. In addition one can conclude an asymptotic comparison
such as `Moderate`, or its negation. -/
abbrev Fact := Expr

structure Input extends Kit where
  facts : Array Fact := #[]
  /-- Extra facts to use when a particular atom occurs. -/
  hints : Std.HashMap Expr (Array Fact) := {}
  full : Std.HashMap Expr Expr := {}

namespace Compile

/-- Specialize the type of the lemma being applied; assumes manifest Π-type. -/
def typeOf (thm : Expr) : CoreM Expr := do
  let .const name us := thm.getAppFn | throwError "growth internal error: rule head"
  let type ← Core.instantiateTypeLevelParams (← getConstInfo name).toConstantVal us
  let args := thm.getAppArgs
  return (type.getForallBodyMaxDepth args.size).instantiateRev args

end Compile

end

/-! Compile growth lemmas into guarded linear inequalities.

1. Worklist closure (`base`): instances for input facts and each
   new atom encountered. This introduces exactly the logs needed to
   express multiplications, powers, etc. as linear constraints under
   appropriate conditions.
2. Additional rules for these logs (`bridges`): pairs selected by
   a graph heuristic.
3. Some additional linear inequalities (`slopes`) for powers with
   variable exponent.
4. Intern all comparisons (`finish`).

Rules are constructed from the statements of the lemmas themselves,
with the proof-generating code alongside. So e.g. changing a lemma to
strengthen one conclusion does not require manually updating code
(as long as the syntax conventions are followed).
-/

meta section

open Lean

namespace Compile

structure S where
  atoms : Array Expr := #[]
  ids : Array (List Nat) := Array.replicate 512 []
  rules : Array (Rule Row) := #[]
  cache : Number.Cache := {}
  /-- Logs to consider bridges for; store the operand. -/
  anchors : Array Expr := #[]

def bucket (x : Expr) := (hash x).toNat % 512

def S.index? (s : S) (x : Expr) : Option Nat := Id.run do
  for i in s.ids[bucket x]! do
    if s.atoms[i]! == x then return some i
  return none

def S.idx (s : S) (x : Expr) : Nat := (s.index? x).get!

abbrev M := StateT S CoreM

def intern (x : Expr) : M Nat := do
  if let some i := (← get).index? x then return i
  let i := (← get).atoms.size
  if i ≥ 256 then throwError "growth: too many atoms"
  modify fun s => { s with atoms := s.atoms.push x, ids := s.ids.modify (bucket x) (i :: ·) }
  return i

/-- Parser assumes the exact syntax described around the rule lemmas.
In particular an OfNat as a term is always 0. -/
partial def term (e : Expr) : M Term := do
  match e.getAppFn.constName! with
  | ``World.zro | ``OfNat.ofNat => return .zero
  | ``World.plus => return .add (← term e.appFn!.appArg!) (← term e.appArg!)
  | ``World.scale =>
    let n := e.appFn!.appArg!
    let j := (nat? (if n.isAppOf ``OfNat.ofNat then n.appFn!.appArg! else n)).get!
    return .scale j (← term e.appArg!)
  | _ => return .atom (← intern e)

def row? (e : Expr) : M (Option Row) := do
  let s ← match e.getAppFn.constName! with
    | ``LE.le => pure Strength.weak
    | ``LT.lt => pure .strict
    | ``World.Faint => pure .faint
    | ``World.Sep => pure .sep
    | ``World.Loose => pure .loose
    | ``World.Gap => pure .gap
    | _ => return none
  return some ⟨s, ← term e.appFn!.appArg!, ← term e.appArg!⟩

def emit (r : Rule Row) (conclusion : Row) : M Unit := do
  if (← get).rules.size ≥ 8192 then throwError "growth: too many rules"
  modify fun s =>
    { s with rules := s.rules.push { r with guards := r.guards.push conclusion.flip } }

variable (k : Kit)

def eval? (x : Expr) : M (Option Number) :=
  modifyGet fun s =>
    let (q, cache) := Number.eval? k x s.cache
    (q, { s with cache })

/-- Which further lemma to apply when we have an asymptotic conclusion (or
negated conclusion). Returns lemma already applied to the relevant arguments
(except for the proof of the conclusion). -/
def next (type : Expr) : M Expr := do
  let neg := type.isAppOf ``Not
  let p := if neg then type.appArg! else type
  let un (a b : Name) := k.app (if neg then b else a) #[p.appArg!]
  let bn (a b : Name) := k.app (if neg then b else a) #[p.appFn!.appArg!, p.appArg!]
  match p.getAppFn.constName! with
  | ``Huge => return un ``World.hugeRules ``World.notHugeRules
  | ``Limited => return un ``World.limitedRules ``World.notLimitedRules
  | ``Infinitesimal => return un ``World.infinitesimalRules ``World.notInfinitesimalRules
  | ``LeO => return bn ``World.leORules ``World.notLeORules
  | ``LtO => return bn ``World.ltORules ``World.notLtORules
  | ``Moderate => return bn ``World.moderateRules ``World.notModerateRules
  | ``PowerGap => return bn ``World.powerGapRules ``World.notPowerGapRules
  | ``Subpower => return bn ``World.subpowerRules ``World.notSubpowerRules
  | ``Negligible => return bn ``World.negligibleRules ``World.notNegligibleRules
  | ``World.Near => return bn ``World.nearRules ``World.notNearRules
  | ``Eq =>
    let x := p.appFn!.appArg!
    let y := p.appArg!
    if y.isAppOf ``World.zro then return k.app ``World.neZeroRules #[x]
    if x.isAppOf ``World.zro then return k.app ``World.zeroNeRules #[y]
    return k.app ``World.notEqRules #[x, y]
  | ``World.Times =>
    let x := p.appFn!.appFn!.appArg!
    let y := p.appFn!.appArg!
    let z := p.appArg!
    let some q ← eval? k x | return k.app ``World.timesRule #[x, y, z]
    return k.app (if q.n < 0 then ``World.timesNeg else ``World.timesNonneg)
      #[x, y, z, mkRawNatLit q.n.natAbs, q.den, q.pf]
  | ``World.PowZero =>
    let x := p.appFn!.appFn!.appArg!
    let y := p.appFn!.appArg!
    let z := p.appArg!
    let some q ← eval? k y | return k.app ``World.powZeroRules #[x, y, z]
    return k.app (if q.n == 0 then ``World.powZ else ``World.powNZ) #[x, y, z, q.eqz k y]
  | n => throwError "growth internal error: unexpected rule conclusion ({n})"

def post (r : Rule Row) (f : Expr → Expr) : Rule Row :=
  { r with proof := fun args => f (r.proof args) }

/-- Turn each conclusion into a rule, threading the list of
assumptions (guards) made so far. If the type needs further processing
(e.g. a lemma yielding `Moderate`), apply another lemma to the conclusion
and continue. Assumes the conclusion of an implication does not mention
the proof binder. -/
partial def process (r : Rule Row) (type : Expr) : M Unit := do
  if let .forallE _ h t _ := type then
    let some guard ← row? h | throwError "growth internal error: expected guard"
    let i := r.guards.size
    -- Accept surplus arguments from guards appended later.
    let proof args := mkApp (r.proof args) args[i]!
    process { r with guards := r.guards.push guard, proof } t
    return
  if type.isAppOf ``And then
    process (post r (.proj ``And 0)) type.appFn!.appArg!
    process (post r (.proj ``And 1)) type.appArg!
    return
  if type.isAppOf ``Eq then
    let x := type.appFn!.appArg!
    let y := type.appArg!
    let a ← term x
    let b ← term y
    emit (post r fun p => k.app ``World.cmp_eq #[x, y, p]) ⟨.weak, a, b⟩
    emit (post r fun p => k.app ``World.cmp_eq_symm #[x, y, p]) ⟨.weak, b, a⟩
    return
  if let some c ← row? type then
    emit r c
    return
  if type.isAppOf ``Not then
    let t := type.appArg!
    if let some c ← row? t then
      let f p := k.app ``World.contrap #[c.s.flip.expr, t.appArg!, t.appFn!.appArg!, p]
      emit (post r f) c.flip
      return
  let e ← next k type
  process (post r (mkApp e)) (← typeOf e).bindingBody!

def fact (f : Fact) (prio : Nat := 0) : M Unit := do
  let type ← typeOf f
  let tag := f.getAppFn.constName?.getD .anonymous
  process k ⟨#[], fun _ => f, prio, tag⟩ type

def invoke (n : Name) (xs : Array Expr) (prio : Nat := 0) : M Unit :=
  fact k (k.app n xs) prio

def boolRefl : Expr := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

def logAtom (x : Expr) : M Unit := do
  match x.getAppFn.constName! with
  | ``World.zro => invoke k ``World.logZroRule #[]
  | ``World.one => invoke k ``World.logOneRule #[]
  | ``World.mag => invoke k ``World.logMagRule #[x.appArg!]
  | ``World.neg => invoke k ``World.logNegRule #[x.appArg!]
  | _ =>
    modify fun s => { s with anchors := s.anchors.push x }
    invoke k ``World.logZeroRule #[x]

def rpow (full : Std.HashMap Expr Expr) (x y : Expr) : M Unit := do
  invoke k ``World.rpowCommon #[x, y]
  if let some (n, e) := (← eval? k y).bind (Number.integer? k y) then
    let p := k.app ``World.fullInt #[y, intExpr n, e]
    invoke k ``World.rpowFull #[x, y, p]
    invoke k (if n % 2 == 0 then ``World.rpowEven else ``World.rpowOdd)
      #[x, y, intExpr n, e, boolRefl]
  else if let some p := full[y]? then invoke k ``World.rpowFull #[x, y, p]
  else invoke k ``World.rpowLog #[x, y]

def through (x z : Expr) : M Unit := do
  let bn n := invoke k n #[x.appFn!.appArg!, x.appArg!, z]
  match x.getAppFn.constName! with
  | ``World.add => bn ``World.throughAdd
  | ``World.sub => bn ``World.throughSub
  | ``World.neg => invoke k ``World.throughNeg #[x.appArg!, z]
  | ``World.mul =>
    if (← eval? k x.appFn!.appArg!).isSome then bn ``World.throughMulL
    else if (← eval? k x.appArg!).isSome then bn ``World.throughMulR
  | ``World.div =>
    if (← eval? k x.appArg!).isSome then bn ``World.throughDiv
  | _ => pure ()

def atom (full : Std.HashMap Expr Expr) (z : Expr) : M Unit := do
  if z.isAppOf ``World.one then
    invoke k ``World.oneRules #[]
    return
  if let some q ← eval? k z then
    fact k (q.signRule k z)
    if q.n != 0 then invoke k ``World.timesSelf #[z]
  let y := z.appArg!
  let un n := invoke k n #[y]
  let bn n := invoke k n #[z.appFn!.appArg!, y]
  match z.getAppFn.constName! with
  | ``World.mag =>
    invoke k ``World.magRules #[y] 1
    if y.isAppOf ``World.add then invoke k ``World.triAdd #[y.appFn!.appArg!, y.appArg!]
    if y.isAppOf ``World.sub then invoke k ``World.triSub #[y.appFn!.appArg!, y.appArg!]
  | ``World.height => un ``World.heightRules
  | ``World.log => logAtom k y
  | ``World.neg => un ``World.negRules
  | ``World.inv => un ``World.invRules
  | ``World.exp => un ``World.expRules
  | ``World.sqrt => un ``World.sqrtRules
  | ``World.add => bn ``World.addRules
  | ``World.sub => bn ``World.subRules
  | ``World.mx => bn ``World.mxRules
  | ``World.mn => bn ``World.mnRules
  | ``World.rpow => rpow k full z.appFn!.appArg! y
  | ``World.floor => un ``World.floorRules
  | ``World.ceil => un ``World.ceilRules
  | ``World.mul =>
    bn ``World.mulRules
    let x := z.appFn!.appArg!
    if x == y then un ``World.squareRule
    if (← eval? k x).isSome then bn ``World.timesMulL
    else if (← eval? k y).isSome then bn ``World.timesMulR
  | ``World.div =>
    bn ``World.divRules
    if (← eval? k y).isSome then bn ``World.timesDiv
  | _ => pure ()

def grow (i : Input) (start : Nat) : M Unit := do
  let k := i.toKit
  let mut j := start
  while j < (← get).atoms.size do
    Core.checkSystem "growth.compile"
    let z := (← get).atoms[j]!
    atom k i.full z
    for f in i.hints.getD z #[] do fact k f
    j := j + 1

def base (i : Input) (seed : Bool) : M Unit := do
  let k := i.toKit
  for f in i.facts do fact k f
  let n := (← get).atoms.size
  discard <| intern (k.app ``World.one)
  grow i 0
  if seed && !(← get).anchors.isEmpty then
    let j := (← get).atoms.size
    for h in [:n] do
      let x := (← get).atoms[h]!
      unless x.isAppOf ``World.one do
        if (← eval? k x).isSome then discard <| intern (k.app ``World.log #[x])
    grow i j

def bracket (m d : Nat) : Nat × Nat × Nat :=
  -- m ≥ d > 0. Enclose log(m/d)/log(2), with denominator 32.
  let coarse := (m / d).log2
  if d <<< coarse == m then (1, coarse, coarse)
  else
    let a := (m ^ 32 / d ^ 32).log2
    (32, a, a + 1)

/-! ### Bridge heuristic

An anchor is a value we take the log of. Unary bridge lemmas relate
constraints on its magnitude to constraints on the log. Pairwise
bridges relate a comparison of magnitudes to a comparison of logs.

We limit the number of generated lemmas by requiring:

* Anchor active: some constraint other than sign on the magnitude.
* Pairwise: values close in the graph of linear forms. We include
  values connected through non-anchors, and then repeat once since
  a bridge can introduce a comparison of logs.

Here we identify a value with its negation and absolute value. -/

def bit (i : Nat) : Nat := 1 <<< i

partial def root (s : S) (x : Expr) : Nat :=
  match x.getAppFn.constName! with
  | ``World.zro => 0
  | ``World.mag | ``World.neg => root s x.appArg!
  | _ => bit (s.idx x)

def support (roots : Array Nat) : Term → Nat
  | .zero => 0
  | .atom i => roots[i]!
  | .add x y => support roots x ||| support roots y
  | .scale _ x => support roots x

abbrev Graph := Array Nat

partial def fill (g : Graph) (xs ys : Nat) : Graph :=
  if xs == 0 then g
  else
    let i := xs.log2
    let g := g.set! i (g[i]! ||| ys)
    fill g (xs ^^^ bit i) ys

def initial (s : S) : Graph × Nat := Id.run do
  let roots := s.atoms.map (root s)
  let mut g := Array.replicate s.atoms.size 0
  let mut active := 0
  for rule in s.rules do
    unless rule.tag == ``World.magRules do
      for r in rule.guards do
        let xs := support roots r.lhs ||| support roots r.rhs
        if xs &&& (xs - 1) != 0 then
          active := active ||| xs
          g := fill g xs xs
        else if r.s != .weak && r.s != .strict then
          active := active ||| xs
  return (g, active)

/-- Eliminate non-anchor vertices. -/
def connect (g : Graph) (anchors : Nat) : Graph := Id.run do
  let mut remaining := bit g.size - 1
  let mut g := g
  for i in [:g.size] do
    unless anchors.testBit i do
      remaining := remaining ^^^ bit i
      let xs := g[i]! &&& remaining
      g := fill g xs xs
  return g

structure Anchor where
  x : Expr
  id : Nat
  log : Nat

def select (s : S) : Array Anchor × Graph × Graph := Id.run do
  let all : Array Anchor := s.anchors.map fun x =>
    ⟨x, (s.idx x), s.idx (k.app ``World.log #[x])⟩
  let (direct, active) := initial s
  let mut act := active
  for _ in [:all.size] do
    let old := act
    for a in all do
      if act.testBit a.id then act := act ||| bit a.log
    if act == old then break
  let chosen := all.filter (act.testBit ·.id)
  let one := bit (s.idx (k.app ``World.one))
  let anchors := all.foldl (fun m a => m ||| bit a.id) one
  let reach := connect direct anchors
  let mut next := direct
  for a in chosen do
    let row := reach[a.id]!
    let mut logs := 0
    for b in chosen do
      if row.testBit b.id then logs := logs ||| bit b.log
    next := next.set! a.log (next[a.log]! ||| logs)
  return (chosen, direct, connect next anchors)

public structure Options where
  /-- Generate the asymptotic (not just exact) bridges. -/
  asymptotic : Bool := true
  /-- Generate continuity bridges too. -/
  continuity : Bool := true
  /-- Do not restrict by graph distance. -/
  allPairs : Bool := false
  dyadic : Bool := true
  extraK : Nat := 0
  dominance : Bool := true
  useSlopes : Bool := true

def pin (x : Expr) : M Unit := do
  let some q ← eval? k x | return
  if q.n == 0 then return
  let m := q.n.natAbs
  let (rule, (d, a, b)) :=
    if m ≥ q.d then (``World.logBracket, bracket m q.d)
    else (``World.logBracketSmall, bracket q.d m)
  invoke k rule #[x, q.num, q.den, mkRawNatLit d, mkRawNatLit a, mkRawNatLit b,
    q.pf, boolRefl, boolRefl, boolRefl]

def upper (x : Expr) :=
  x.isAppOf ``World.log ||
  (x.isAppOf ``World.mul && x.appArg!.isAppOf ``World.log)

/-- Large but fixed standard factor used when comparing growth. -/
def large : Expr := mkRawNatLit (2 ^ 64)

/-- Log bridges and some other optional rules. Smaller priorities
mean more eager application (priorities 10 and up are delayed until
a rule would be violated).

Candidate heuristic to help with sums:
* If we have an additive cluster (near, at least one common
  neighbor), and not close to a log/product equation itself, add
  a `comparable` rule for a possible case split.
* For growth use a very large factor. For ordinary estimates try
  factor 2 (or 4 for more summands); keep the associated dyadic
  bridge eager too in this case. -/
def bridges (o : Options) : M Unit := do
  if (← get).anchors.isEmpty then return
  let (chosen, direct, reach) := select k (← get)
  let c := large
  let keys := if o.extraK == 0 then #[1, 2, 5] else #[1, 2, 5, min o.extraK 64]
  if o.asymptotic then
    for z in (← get).atoms do
      if z.isAppOf ``World.mul then
        invoke k ``World.mulLimits #[z.appFn!.appArg!, z.appArg!]
  let hs := (← get).atoms.filter (·.isAppOf ``World.height)
  for x in hs do
    for y in hs do
      if x != y then invoke k ``World.heightBridge #[c, x.appArg!, y.appArg!]
  if o.dyadic then invoke k ``World.ln2Bounds #[]
  let mask := chosen.foldl (fun m a => m ||| bit a.id) 0
  for a in chosen do
    if o.dyadic then
      pin k a.x
      for j in #[5, 13, 40] do
        invoke k ``World.dyadicTangent
          #[mkRawNatLit j, mkRawNatLit (2 ^ j), mkRawNatLit (2 ^ j * j),
            boolRefl, boolRefl, a.x] 10
    invoke k ``World.logActiveRule #[a.x] 2
    if o.asymptotic then
      invoke k ``World.logActiveGrowthRule #[c, a.x] 2
      if o.continuity then invoke k ``World.logActiveContRule #[a.x] 4
    for b in chosen do
      if a.id != b.id then
        let near := reach[a.id]!.testBit b.id
        if near || o.allPairs then
          let p := if direct[a.id]!.testBit b.id then 3 else if near then 5 else 9
          let crowd := reach[a.id]! &&& reach[b.id]! &&& (mask ^^^ bit a.id ^^^ bit b.id)
          let cmp := o.dominance && near && crowd != 0 && !(upper a.x || upper b.x)
          let k0 := if crowd &&& (crowd - 1) != 0 then 2 else 1
          if o.dyadic then
            for j in keys do
              let pr := if !o.asymptotic && cmp && j == k0 then p + 2 else p + 3 + j
              invoke k ``World.dyadicBridge
                #[mkRawNatLit j, mkRawNatLit (2 ^ j), boolRefl, a.x, b.x] pr
          invoke k ``World.bridgeRule #[a.x, b.x] p
          if cmp && (o.asymptotic || o.dyadic) then
            let m := if o.asymptotic then c else mkRawNatLit (2 ^ k0)
            invoke k ``World.comparable #[m, a.x, b.x] (p + 1)
          if o.asymptotic then
            invoke k ``World.bridgeGrowthRule #[c, a.x, b.x] (p + 1)
            if o.continuity then invoke k ``World.bridgeContRule #[a.x, b.x] (p + 3)

/-- Intern the rows as bounds on linear forms. -/
def finish (k : Kit) (atoms : Array Expr) (rules : Array (Rule Row)) : Problem := Id.run do
  let mut forms := #[]
  for i in [:atoms.size] do forms := forms.push (Form.mk .zero (.atom i))
  -- Fixed-size hash bucket array. We handle small problems, so no
  -- resizing needed. The hash only helps speed; full key checked below.
  let mut buckets := Array.replicate 4096 []
  let mut rules' := Array.emptyWithCapacity rules.size
  for r in rules do
    let mut gs := Array.emptyWithCapacity r.guards.size
    for ⟨s, x, y⟩ in r.guards do
      if let (.zero, .atom i) := (x, y) then
        gs := gs.push (Bound.mk i true s)
        continue
      if let (.atom i, .zero) := (x, y) then
        gs := gs.push (Bound.mk i false s)
        continue
      let h := (key x + key y) % 4096
      let mut j := forms.size
      let mut lower := true
      for i in buckets[h]! do
        let f := forms[i]!
        if f.lhs == x && f.rhs == y then
          j := i
          break
        if f.lhs == y && f.rhs == x then
          j := i
          lower := false
          break
      gs := gs.push (Bound.mk j lower s)
      if j == forms.size then
        buckets := buckets.modify h (j :: ·)
        forms := forms.push ⟨x, y⟩
    rules' := rules'.push { r with guards := gs }
  return { k with atoms, forms, rules := rules' }
where
  key : Term → Nat
    | .zero => 0
    | .atom i => mix i
    | .add x y => mix (key x * 3 + key y + 601)
    | .scale n x => mix (n % 4096 * 3 + key x + 683)
  mix (n : Nat) := (n * n + n + 3) * 3691 / 32 % 4096

/-!
### Slopes

Finish by adding some linear consequences of distributivity
inside the log-of-power rules. We distribute `t * log x` if the
exponent `t` is a linear expression. This may introduce further product
atoms `u * log x`; no log rules on these new products. Instead use
a simple monotonicity and growth rule for these slopes. -/
/-- A point on the line of slope z: eqn proves y = mul x z. -/
structure Point where
  x : Expr
  y : Expr
  eqn : Expr

def relate (z : Expr) (p q : Point) : M Unit := do
  let pf := k.app ``World.slopeDiff #[p.x, q.x, z, p.y, q.y, p.eqn, q.eqn]
  invoke k ``World.slope #[p.x, q.x, z, p.y, q.y, pf]

def slopes : M Unit := do
  let n := (← get).atoms.size
  let mut i := 0
  let mut lefts : Array (Expr × Point) := #[]
  let mut rights : Array (Expr × Point) := #[]
  while i < (← get).atoms.size do
    let early := i < n
    let a := (← get).atoms[i]!
    i := i + 1
    if a.isAppOf ``World.mul && a.appArg!.isAppOf ``World.log then
      let x := a.appFn!.appArg!
      let y := a.appArg!
      let arg := #[x, y]
      if (← eval? k x).isSome then
        if !early then invoke k ``World.timesMulL arg
        continue
      through k x y
      if early && ((← get).index? y.appArg!).isSome then
        invoke k ``World.tangentSlope #[large, x, y.appArg!]
      if let some q ← eval? k y.appArg! then
        if q.n == 2 * q.d then invoke k ``World.ln2Slope #[x, y.appArg!, q.den, q.pf]
      let l : Point := ⟨y, a, k.app ``World.slopeLeft arg⟩
      let zero : Point := ⟨k.zero, k.zero, k.app ``World.slopeZero #[x]⟩
      relate k x zero l
      relate k x l zero
      let r : Point := ⟨x, a, k.app ``World.slopeRight arg⟩
      lefts := lefts.push (x, l)
      rights := rights.push (y, r)
  for ps in #[lefts, rights] do
    for (z, p) in ps do
      for (w, q) in ps do
        if z == w && p.x != q.x then
          relate k z p q
          -- Also useful for comparing exponents differing in sign.
          invoke k ``World.stretch #[mkRawNatLit 8, z, p.x, q.x, p.y, q.y, p.eqn, q.eqn]

public def compile (i : Input) (o : Options := {}) : CoreM Problem := do
  let (_, s) ← (base i o.dyadic *> bridges i.toKit o *>
    (if o.useSlopes then slopes i.toKit else pure ())).run {}
  return finish i.toKit s.atoms s.rules

end Compile
end

end OAI.Analysis.Langlands.Growth
