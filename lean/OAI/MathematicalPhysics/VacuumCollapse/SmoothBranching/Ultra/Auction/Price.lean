module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Search
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Search
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# `aprice`, arithmetic of growth rates

The core of the `price` tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public meta section

open Lean Meta
open Ultra Ultra.Grow

/-! ## Attributes and settings -/

structure Trigger where
  lemmaName : Name
  nargs? : Option Nat
  deriving Inhabited

initialize unfoldExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s n => s.insert n
  }

scoped syntax (name := price_def) &"price_def" (ppSpace (prio <|> ident))? : attr
attribute [macro price_def] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``price_def
  descr := "unfold in price (on numbers or propositions)"
  add := fun decl _ kind => unfoldExt.add decl kind
}

initialize triggerExt :
    SimpleScopedEnvExtension (Name × Trigger) (NameMap (List Trigger)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n,t) => s.insert n (t :: s.getD n [])
  }

scoped syntax (name := price_rule) &"price_rule" ident (ppSpace num)? : attr
attribute [macro price_rule] Attributes.qualified

initialize Attributes.register {
  name := ``price_rule
  descr := "try adding the lemma as a hint for price when the specified head occurs"
  add := fun decl stx kind => do
    let `(attr| price_rule $id $[$n]?) := stx | throwError "invalid price_rule attribute"
    let head ← Elab.realizeGlobalConstNoOverloadWithInfo id
    triggerExt.add (head,⟨decl, n.map (·.getNat)⟩) kind
}

inductive Kind
  | r | n | z
  deriving BEq, Inhabited, Hashable

def wrap (e : Expr) : Expr := mkLambda `i .default (mkConst ``UIdx) e

def Kind.ty : Kind → Expr
  | .r => mkConst ``Real | .n => mkConst ``Nat | .z => mkConst ``Int

def Kind.cast : Kind → Expr
  | .r => mkConst ``Read.cR | .n => mkConst ``Read.cN | .z => mkConst ``Read.cZ

def Kind.comp : Kind → Expr
  | .r => mkConst ``Read.compR | .n => mkConst ``Read.compN | .z => mkConst ``Read.compZ

def kind? (a : Expr) : Option Kind :=
  if a.isConstOf ``Real then some .r
  else if a.isConstOf ``Nat then some .n
  else if a.isConstOf ``Int then some .z
  else none

/-- Opaque atom detected by the parser. -/
structure Token where
  kind : Kind
  /-- Input, body with loose bound variable 0 of type `UIdx`. -/
  body : Expr
  /-- Corresponding canonical `Seq`. Definitionally `wrap body` (cast
  to reals in the `.n`, `.z` cases). -/
  atom : Expr
  deriving Inhabited

abbrev PointHook := Expr → MetaM (Array Expr)

structure Settings where
  /-- As for `Grow.prove`: on a real atom, in a local `[UIdx]` extension,
  return proofs of pointwise facts. -/
  pointHook : PointHook := fun _ => pure #[]
  /-- Additional names for unfolding. -/
  unfold : Name → Bool := fun _ => false
  /-- Treat atoms with this head as rigid (no defeq search). -/
  rigid : Name → Bool := fun _ => false
  /-- Whether to attempt definitional equality (at instances transparency)
  between atoms. -/
  defeq : Bool := true
  /-- Whether to try unfolding abbreviations. -/
  abbreviations : Bool := true
  /-- Whether to use `price_rule`s. -/
  triggers : Bool := true

structure Parsed where
  /-- Canonical Seq. -/
  term : Expr
  /-- Proof of `Read.Rep`. -/
  proof : Expr
  deriving Inhabited

inductive HookJob where
  | trigger (e : Expr) (budget : Bool) (triggers : List Trigger)
  | point (e : Expr)

/-- State passed to plugin backends. Read via `Problem.tokens`. -/
structure Problem where
  settings : Settings
  rules : Array Rule := #[]
  transformations : PersistentHashMap (Expr × Bool) Expr := {}
  parsed : PersistentHashMap (Kind × Expr) Parsed := {}
  registered : PersistentHashSet Expr := {}
  logs : Array Expr := #[]
  /-- All opaque occurrences, possibly including definitionally-equal aliases
  of the same `atom`. -/
  tokens : Array Token := #[]
  real : Array Expr := #[]
  natural : Array Expr := #[]
  integer : Array Expr := #[]
  budgets : Array Expr := #[mkConst ``Budget.base]
  triggered : PersistentHashSet (Name × Expr) := {}
  jobs : Array HookJob := #[]

/-- As `isDefEqGuarded` but without offset constraints (which can e.g.
expand a shared expression). -/
def fitsDefEq (e f : Expr) : MetaM Bool :=
  withConfig (fun c => { c with offsetCnstrs := false }) <| isDefEqGuarded e f

namespace Build

abbrev M := StateRefT Problem MetaM

def push (type proof : Expr) (prio : Nat) : M Unit :=
  modify fun s => { s with rules := s.rules.push ⟨type,proof,prio⟩ }

def rule (n : Name) (args : Array Expr) (prio : Nat := 2) : M Unit := do
  push (resultType (← getConstInfo n).type args) (call n args) prio

/-! ## Register canonical terms for the solver

Here "canonical" refers to a simple operator syntax on `Seq` used by the
rules and the LP; not unique representatives modulo definitional equality.
The parser constructs these terms. The rules relate terms and sometimes
produce additional terms for the LP.

Internal invariant for solver/backend extensions:

* Opaque real atom usually a lambda; or a fully applied `Read.nval`/`Read.zval`.
* Operations are constant applications, e.g. `times x y` with `x y` canonical.
  See `register`. Internal use of `Grow.mul n x` is also OK.
* Non-Seq arguments: raw nat literals or bool constants. `decimal`
  exponents ≤ 200; `pow` exponents positive.
* The LP sees other syntax as atoms too. E.g. a synthetic slot can use a
  dedicated head.
* Use unannotated expressions (except inside atoms).
-/

def lit (x : Expr) (n d : Nat) (p : Expr) : M Unit := do
  rule ``fixed_lit #[x,num n,num d,p]
  if d == 1 then rule ``whole_lit #[x,num n,p]
  if n == 0 then rule ``litZero #[x,num d,p]
  else
    rule ``litPos #[x,num (n-1),num d,p]
    if n == d then rule ``litEq #[x,num n,p]
    else rule ``bound_log #[x,num n,num d,p,mkConst ``rflTrue]

partial def register (t : Expr) : M Unit := do
  if (← get).registered.contains t then return
  modify fun s => { s with registered := s.registered.insert t }
  rule ``sign #[t] 5
  rule ``support #[t] 6
  rule ``v_fixed #[t]
  match_expr (meta := false) t with
  | nil => lit t 0 1 (mkConst ``nilLit)
  | one => lit t 1 1 (mkConst ``oneLit)
  | nat k => lit t k.rawNatLit?.get! 1 (call ``natLit #[k])
  | decimal n b d =>
    let k := n.rawNatLit?.get!
    let v := 10 ^ d.rawNatLit?.get!
    if b.isConstOf ``Bool.true then lit t k v (call ``decimalLit #[n,d])
    else lit t (k*v) 1 (call ``shiftLit #[n,d])
  | plus x y =>
    register x
    register y
    rule ``addSigns #[x,y]
    rule ``either_sum #[x,y] 2
    rule ``either_rev #[x,y] 4
    rule ``add_misc #[x,y]
  | times x y =>
    register x
    register y
    rule ``mulRule #[x,y]
    rule ``mul_misc #[x,y]
  | neg x =>
    register x
    rule ``negRule #[x]
    rule ``neg_misc #[x]
  | mag x =>
    register x
    rule ``magRule #[x]
    rule ``mag_misc #[x]
  | inv x =>
    register x
    rule ``invRule #[x]
    rule ``inv_misc #[x]
  | root x =>
    register x
    rule ``rootRule #[x]
    rule ``root_misc #[x]
  | v x =>
    modify fun s => { s with logs := s.logs.push t }
    register x
    rule ``v_rule #[x]
  | expo x =>
    register x
    rule ``expo_rule #[x]
  | pow x n =>
    register x
    let args := #[x,n]
    rule ``pow_misc args
    rule ``powRule (args.push (mkConst ``rflTrue))
    let b := n.rawNatLit?.get! % 2
    rule (if b == 0 then ``powEven else ``powOdd) (args.push (call ``rflNat #[num b]))
  | power x y =>
    register x
    register y
    rule ``powerRule #[x,y]
    rule ``whole_power #[x,y]
    rule ``power_misc #[x,y]
  | fl x =>
    register x
    register (call ``plus #[t,mkConst ``one])
    rule ``fl_rule #[x]
  | larger x y =>
    register x
    register y
    rule ``larger_rule #[x,y] 2
  | _ => return

/-! ## Numeric syntax -/

def addJob (j : HookJob) : M Unit := modify fun s => { s with jobs := s.jobs.push j }

def trigger (e key : Expr) (budget : Bool := false) : M Unit := do
  unless (← get).settings.triggers do return
  let some n := e.getAppFn.constName? | return
  let some ts := (triggerExt.getState (← getEnv)).get? n | return
  if (← get).triggered.contains (n,key) then return
  modify fun s => { s with triggered := s.triggered.insert (n,key) }
  addJob (.trigger e budget ts)

def rigid (s : Settings) (e : Expr) : Bool :=
  e.getAppFn.constName?.any s.rigid

def reduce? (e : Expr) : M (Option Expr) := do
  let some n := e.getAppFn.constName? | return none
  let env ← getEnv
  let s := (← get).settings
  if s.unfold n || (unfoldExt.getState env).contains n then return ← delta? e
  if s.abbreviations && !s.rigid n then
    if let some (.defnInfo d) := env.find? n then
      if let .abbrev := d.hints then
        if !env.isProjectionFn n then return ← delta? e
  return none

/-- Read a representation lemma from its type. Check that it matches the
original expression (including any implicit instances). -/
def parseVia (e : Expr) (lemmaName : Name) (args : Array Expr) : M Parsed := do
  let proof := call lemmaName args
  let ty ← inferType proof
  unless ← fitsDefEq (wrap e) ty.appFn!.appArg! do
    throwError "price: instance mismatch on {wrap e}"
  return ⟨ty.appArg!.headBeta, proof⟩

def asReal (e t : Expr) : M Parsed := parseVia e ``Read.atomR #[t]

def numeral (k : Kind) (e : Expr) (v : Nat) : M Parsed :=
  match k with
  | .r =>
    asReal e (if v == 0 then mkConst ``nil else if v == 1 then mkConst ``one
      else call ``nat #[num v])
  | .n =>
    if v == 0 then parseVia e ``Read.nzero #[]
    else if v == 1 then parseVia e ``Read.noneLit #[]
    else parseVia e ``Read.nnat #[num v]
  | .z =>
    if v == 0 then parseVia e ``Read.zzero #[]
    else if v == 1 then parseVia e ``Read.zone #[]
    else parseVia e ``Read.znat #[num v]

def specializePower (k : Kind) (e : Expr) (r : Parsed) : M Parsed := do
  let_expr power x y := r.term | return r
  match_expr (meta := false) y with
  | nil => via ``Read.power_zero #[x]
  | one => via ``Read.power_one #[x]
  | nat n => via ``Read.power_nat #[x,n]
  | neg z =>
    match_expr (meta := false) z with
    | one => via ``Read.power_none #[x]
    | nat n => via ``Read.power_nnat #[x,n]
    | _ => return r
  | _ => return r
where
  via (n : Name) (args : Array Expr) : M Parsed := do
    let t := (resultType (← getConstInfo n).type args).appArg!
    return ⟨t, call ``Read.change #[k.ty,k.cast,wrap e,r.term,t,r.proof,call n args]⟩

def aliases (s : Problem) : Kind → Array Expr
  | .r => s.real
  | .n => s.natural
  | .z => s.integer

def append (s : Problem) (k : Kind) (x : Expr) : Problem :=
  match k with
  | .r => { s with real := s.real.push x }
  | .n => { s with natural := s.natural.push x }
  | .z => { s with integer := s.integer.push x }

/-- Canonicalize opaque atoms within each sort, attempting defeq unless rigid. -/
def atom (k : Kind) (e : Expr) : M Parsed := do
  let cfg := (← get).settings
  let x := wrap e
  let compare := cfg.defeq && !rigid cfg e
  let found ←
    if compare then
      let ys := aliases (← get) k
      withImplicit (ys.findM? (fun y => fitsDefEq x y))
    else pure none
  if found.isNone then
    if compare then modify fun s => append s k x
    if k == .r then addJob (.point e)
  let y := found.getD x
  let res : Parsed := match k with
    | .r => ⟨y,call ``Read.atomR #[y]⟩
    | .n => ⟨call ``Read.nval #[y], call ``Read.atomN #[y]⟩
    | .z => ⟨call ``Read.zval #[y], call ``Read.atomZ #[y]⟩
  modify fun s => { s with tokens := s.tokens.push ⟨k,e,res.term⟩ }
  return res

def head (e : Expr) : Expr :=
  go 32 e.consumeMData
where
  go : Nat → Expr → Expr
    | 0, e => e
    | n+1, e =>
      if e.isHeadBetaTarget then go n e.headBeta.consumeMData
      else e

def select (k : Kind) (r n z : Name) : Name :=
  match k with | .r => r | .n => n | .z => z

partial def parse (k : Kind) (e : Expr) : M Parsed := do
  let e := head e
  if let some r := (← get).parsed.find? (k,e) then return r
  withIncRecDepth do
    checkSystem "price parse"
    let r ← specializePower k e (← process k e)
    register r.term
    modify fun s => { s with parsed := s.parsed.insert (k,e) r }
    if (← get).rules.size > 6000 then throwError "price: too many expressions"
    unless e.hasLooseBVars do
      rule ``Read.fixed #[k.ty,k.cast,e,r.term,r.proof]
    match k with
    | .n => rule ``Read.wholeN #[wrap e,r.term,r.proof]
    | .z => rule ``Read.wholeZ #[wrap e,r.term,r.proof]
    | .r => pure ()
    trigger e r.term
    return r
where
  process (k : Kind) (e : Expr) : M Parsed := do
    let un (t : Kind) (x : Expr) (n : Name) : M Parsed := do
      let p ← parse t x
      parseVia e n #[wrap x,p.term,p.proof]
    let bin (a b : Kind) (x y : Expr) (n : Name) : M Parsed := do
      let p ← parse a x
      let q ← parse b y
      parseVia e n #[wrap x,wrap y,p.term,q.term,p.proof,q.proof]
    let binary := bin k k
    let r := k == .r
    let nn := k == .n
    let real := fun a : Expr => a.isConstOf ``Real
    let both := fun a b => kind? a == some k && kind? b == some k
    if nn then
      if let some v := e.rawNatLit? then return ← numeral k e v
    match_expr (meta := false) e with
    | OfNat.ofNat _ n _ =>
      if let some v := n.rawNatLit? then return ← numeral k e v
    | OfScientific.ofScientific _ _ m b d =>
      if r then
        if let (some _,some l) := (m.rawNatLit?,d.rawNatLit?) then
          if l ≤ 200 && (b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
            return ← asReal e (call ``decimal #[m,b,d])
    | HAdd.hAdd a b _ _ x y =>
      if both a b then return ← binary x y (select k ``Read.radd ``Read.nadd ``Read.zadd)
    | HMul.hMul a b _ _ x y =>
      if both a b then return ← binary x y (select k ``Read.rmul ``Read.nmul ``Read.zmul)
    | HSub.hSub a b _ _ x y =>
      if both a b then return ← binary x y (select k ``Read.rsub ``Read.nsub ``Read.zsub)
    | HDiv.hDiv a b _ _ x y =>
      if both a b && (r || nn) then return ← binary x y (if r then ``Read.rdiv else ``Read.ndiv)
    | Max.max _ _ x y =>
      return ← binary x y (select k ``Read.rmax ``Read.nmax ``Read.zmax)
    | Min.min _ _ x y =>
      return ← binary x y (select k ``Read.rmin ``Read.nmin ``Read.zmin)
    | HPow.hPow a b _ _ x y =>
      if kind? a == some k then
        if b.isConstOf ``Nat then
          return ← bin k .n x y (select k ``Read.rnpow ``Read.npow ``Read.zpow)
        if r then
          if b.isConstOf ``Real then return ← binary x y ``Read.rpow
          if b.isConstOf ``Int then return ← bin k .z x y ``Read.rzpow
    | Neg.neg _ _ x =>
      unless nn do return ← un k x (if r then ``Read.rneg else ``Read.zneg)
    | Inv.inv _ _ x =>
      if r then return ← un k x ``Read.rinv
    | _root_.abs _ _ _ x =>
      unless nn do return ← un k x (if r then ``Read.rabs else ``Read.zabs)
    | Norm.norm a _ x =>
      if real a then return ← un k x ``Read.rabs
    | Real.sqrt x => return ← un k x ``Read.rsqrt
    | Real.log x => return ← un k x ``Read.rlog
    | Real.exp x => return ← un k x ``Read.rexpo
    | Nat.cast _ _ x =>
      unless nn do return ← un .n x (if r then ``Read.rcastN else ``Read.zcast)
    | Int.cast _ _ x =>
      if r then return ← un .z x ``Read.rcastZ
    | Nat.succ x => return ← un k x ``Read.nsucc
    | Int.toNat x => return ← un .z x ``Read.ztoNat
    | Int.floor a _ _ _ x =>
      if real a then return ← un .r x ``Read.floor
    | Int.ceil a _ _ _ x =>
      if real a then return ← un .r x ``Read.ceil
    | Nat.floor a _ _ _ x =>
      if real a then return ← un .r x ``Read.nfloor
    | Nat.ceil a _ _ _ x =>
      if real a then return ← un .r x ``Read.nceil
    | _ => pure ()
    if let some y ← reduce? e then return ← parse k y
    atom k e

/-! ## Logical input

As in `Grow`, `transform` maps a formula (or its negation) into a formula
for the positive-rule engine.
-/

def budget (b : Expr) : M Expr := do
  let b := head b
  let s ← get
  let found ← if s.budgets.contains b then pure (some b)
    else if s.settings.defeq then
      withImplicit (s.budgets.findM? fun y => fitsDefEq b y)
    else pure none
  let y := found.getD b
  if found.isNone then
    modify fun s => { s with budgets := s.budgets.push b }
    rule ``Film.loss_mono #[mkConst ``Budget.base,b,call ``Budget.base_le #[b]]
  trigger b y (budget := true)
  return y

def result (f : Expr) : M Expr := do
  return (← inferType f).bindingBody!

/-- Precompose a map with an equivalence (according to polarity). -/
def pre (neg : Bool) (e f : Expr) : M Expr := do
  let t ← inferType e
  return call (if neg then ``viaNot else ``via)
    #[t.appFn!.appArg!, t.appArg!, ← result f,e,f]

def doneIff (neg : Bool) (e : Expr) (notMap : Expr) : M Expr := do
  let q := (← inferType e).appArg!
  let f := if neg then notMap else call ``copy #[q]
  pre neg e f

def comparison (neg : Bool) (lemmaName negative : Name) (a x y : Expr) : M Expr := do
  let some k := kind? (head a) | throwError "price: expected comparison of reals, nats or integers"
  let u ← parse k x
  let w ← parse k y
  let e := call lemmaName #[k.ty,k.cast,k.comp,wrap x,wrap y,u.term,w.term,u.proof,w.proof]
  doneIff neg e (call negative #[u.term,w.term])

def operand (x : Expr) : M Parsed := parse .r (mkApp x (.bvar 0))

def growth (neg : Bool) (x y : Expr) (b? : Option Expr) (little : Bool := false) : M Expr := do
  let u ← operand x
  let w ← operand y
  let args := #[x,y,u.term,w.term,u.proof,w.proof]
  let b ← if let some b := b? then budget b else pure (mkConst ``Budget.base)
  if little then
    return call (if neg then ``Read.not_read_little else ``Read.read_little) (#[b] ++ args)
  let e := if b?.isSome then call ``Read.read_atMost (#[b] ++ args)
    else call ``Read.read_base args
  doneIff neg e (call ``Read.not_atMost #[b,u.term,w.term])

def budgetLe (neg : Bool) (x y : Expr) : M Expr := do
  return call (if neg then ``Film.loss_not_le else ``Film.loss_mono) #[← budget x, ← budget y]

/-- Recognize propositional arrows, possibly under the index binder. -/
def isArrow (p : Expr) : M Bool := do
  if !p.isForall || p.bindingBody!.hasLooseBVar 0 then return false
  withLocalDeclD `i (mkConst ``UIdx) fun i =>
    isProp (p.bindingDomain!.instantiate1 i)

partial def transform (p : Expr) (neg : Bool) : M Expr := do
  let p := head p
  if let some f := (← get).transformations.find? (p,neg) then return f
  withIncRecDepth do
    checkSystem "price propositions"
    let f ← process p neg
    unless ← fitsDefEq (if neg then mkNot p else p) (← inferType f).bindingDomain! do
      throwError "price: instance mismatch on {p}"
    modify fun s => { s with transformations := s.transformations.insert (p,neg) f }
    return f
where
  process (p : Expr) (neg : Bool) : M Expr := do
    match_expr (meta := false) p with
    | True => return if neg then mkConst ``Read.not_true else call ``copy #[p]
    | False => return if neg then mkConst ``Read.harmless else call ``copy #[p]
    | Not x =>
      let f ← transform x (!neg)
      if neg then return call ``notNot #[x,← result f,f]
      return f
    | And x y => return ← bin neg x y ``andMap ``andNot
    | Or x y => return ← bin neg x y ``orMap ``orNot
    | Iff x y => return ← via neg ``Read.equiv #[x,y]
    | Bound x y => return ← growth neg x y none
    | StrictBound x y => return ← transform (mkNot (call ``Bound #[y,x])) neg
    | SameOrder x y =>
      return ← transform (mkAnd (call ``Bound #[x,y]) (call ``Bound #[y,x])) neg
    | Little x y => return ← via neg ``littleTo #[x,y]
    | Budget.Bound b x y => return ← growth neg x y (some b)
    | Budget.StrictBound b x y =>
      return ← transform (mkNot (call ``Budget.Bound #[b,y,x])) neg
    | Budget.SameOrder b x y =>
      return ← transform (mkAnd (call ``Budget.Bound #[b,x,y]) (call ``Budget.Bound #[b,y,x])) neg
    | Budget.Little b x y => return ← growth neg x y (some b) true
    | Budget.ok b x => return ← via neg ``okTo #[b,x]
    | Ev e => return ← event neg (head (mkApp e (.bvar 0)))
    | LE.le a _ x y => if a.isConstOf ``Budget then return ← budgetLe neg x y
    | GE.ge a _ x y => if a.isConstOf ``Budget then return ← budgetLe neg y x
    | LT.lt a _ x y => if a.isConstOf ``Budget then return ← via neg ``Read.budget_lt #[x,y]
    | GT.gt a _ x y => if a.isConstOf ``Budget then return ← via neg ``Read.budget_lt #[y,x]
    | Film.Fixed x =>
      if neg then throwError "price: Fixed only supported in positive polarity"
      let u ← operand x
      return call ``Read.read_fixed #[x,u.term,u.proof]
    | _ => pure ()
    if ← isArrow p then return ← via neg ``Read.imply #[p.bindingDomain!,p.bindingBody!]
    if let some y ← reduce? p then return ← transform y neg
    via neg ``toEv #[p]
  event (neg : Bool) (p : Expr) : M Expr := do
    match_expr (meta := false) p with
    | True => via neg ``Read.ev_unwrap #[p]
    | False => via neg ``Read.ev_unwrap #[p]
    | And x y => via neg ``ev_and #[wrap x,wrap y]
    | Or x y => via neg ``ev_or #[wrap x,wrap y]
    | Iff x y => via neg ``Read.ev_equiv #[wrap x,wrap y]
    | Not x => via neg ``ev_not #[wrap x]
    | LE.le a _ x y => comparison neg ``Read.comp_le ``notEL a x y
    | GE.ge a _ x y => comparison neg ``Read.comp_le ``notEL a y x
    | LT.lt a _ x y => comparison neg ``Read.comp_lt ``notET a x y
    | GT.gt a _ x y => comparison neg ``Read.comp_lt ``notET a y x
    | Eq a x y => comparison neg ``Read.comp_eq ``notEE a x y
    | Ne a x y => comparison neg ``Read.comp_ne ``notEN a x y
    | _ =>
      if ← isArrow p then
        return ← via neg ``Read.ev_imply
          #[wrap p.bindingDomain!, wrap (p.bindingBody!.lowerLooseBVars 1 1)]
      if let some y ← reduce? p then return ← transform (call ``Ev #[wrap y]) neg
      throwError "price: unsupported proposition {wrap p}"
  via (neg : Bool) (n : Name) (args : Array Expr) : M Expr := do
    let e := call n args
    pre neg e (← transform (← inferType e).appArg! neg)
  bin (neg : Bool) (x y : Expr) (a b : Name) : M Expr := do
    let f ← transform x neg
    let g ← transform y neg
    return call (if neg then b else a) #[x,y,← result f,← result g,f,g]

def input (t h : Expr) (neg : Bool) : M Unit := do
  let f ← transform t neg
  push (← result f) (mkApp f h) 0

def hypothesis (h : Expr) : M Unit := do
  let h ← instantiateMVars h
  let t ← instantiateMVars (← inferType h)
  unless ← isProp t do throwError "price: expected proof, not {h}"
  input t h false

/-! ## Hook processing -/

/--
Apply rule to the first n head arguments, including implicit arguments.
If working externally, try lifting an argument to a lambda (if the direct
argument is unavailable or doesn't typecheck). Synthesize any additional
instance arguments of the rule.
-/
def tryLemma (lemmaName : Name) (e : Expr) (n : Nat) (lift : Bool) : MetaM (Option Expr) :=
  observing? <| withNewMCtxDepth do
    let mut h ← mkConstWithFreshMVarLevels lemmaName
    let mut t ← inferType h
    let args := e.getAppArgs
    unless n ≤ args.size do throwError "not enough arguments"
    for a in args.extract 0 n do
      unless t.isForall do throwError "not a forall"
      let dom := t.bindingDomain!
      let arg ← do
        if !a.hasLooseBVars then
          if ← fitsDefEq dom (← inferType a) then pure a
          else lifted lift dom a
        else lifted lift dom a
      t := t.bindingBody!.instantiate1 arg
      h := mkApp h arg
    while t.isForall && t.binderInfo == .instImplicit do
      let arg ← synthInstance t.bindingDomain!
      t := t.bindingBody!.instantiate1 arg
      h := mkApp h arg
    let h' ← instantiateMVars h
    if h'.hasMVar then throwError "contains metavariables"
    return h'

where
  lifted (lift : Bool) (dom a : Expr) : MetaM Expr := do
    if lift then
      if ← fitsDefEq dom (← inferType (wrap a)) then return wrap a
    throwError "argument mismatch"

def pointwise (e : Expr) (action : PointHook) : MetaM (Array Expr) :=
  withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    (← action (e.instantiate1 i)).mapM fun h => do
      let h ← instantiateMVars h
      let t ← instantiateMVars (← inferType h)
      unless ← isProp t do throwError "price hook: expected proof, not {h}"
      return call ``Ev.of_forall #[← mkLambdaFVars #[i] t, ← mkLambdaFVars #[i] h]

def factsAt (hook : PointHook) (x : Expr) : MetaM (Array Expr) := do
  let mut hs ← hook x
  if x.isAppOfArity ``Norm.norm 3 then
    if let some h ← observing? (mkAppM ``norm_nonneg #[x.appArg!]) then
      hs := hs.push h
  return hs

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.trigger

def hooks : M Unit := do
  let mut i := 0
  repeat
    let some j := (← get).jobs[i]? | break
    checkSystem "price hooks"
    if i > 1000 then throwError "price: too many hook applications"
    match j with
    | .point e =>
      let impl := factsAt (← get).settings.pointHook
      for h in (← pointwise e impl) do hypothesis h
    | .trigger e isBudget ts =>
      for t in ts do
        let n := t.nargs?.getD e.getAppNumArgs
        let hs ←
          if !isBudget && t.nargs?.isNone then
            pointwise e fun a => do
              return (← tryLemma t.lemmaName a n false).toArray
          else pure (← tryLemma t.lemmaName e n (!isBudget)).toArray
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.trigger] "{t.lemmaName} on {wrap e}: {hs}"
        for h in hs do hypothesis h
    i := i+1
  modify ({ · with jobs := #[] })

def addHints (hs : Array Expr) : M Unit := do
  for h in hs do hypothesis h
  hooks

def start (target hn : Expr) (hs : Array Expr) : M Unit := do
  register (mkConst ``nil)
  register (mkConst ``one)
  input target hn true
  addHints hs

end Build

/-! ## Backend API

A backend receives a `Problem` and should return a proof of False (using the
negative goal and the supplied hypotheses). It can inspect `Problem.tokens`,
extend the context and problem, specify slots and invoke `finish`. -/

namespace Problem

/-- Add hypotheses (well-typed proofs) and saturate parsing hooks. -/
def add (p : Problem) (hs : Array Expr) : MetaM Problem := do
  return (← (Build.addHints hs).run p).2

/-- Parse a numeric expression (body with loose UIdx bvar 0) and add the
associated rules and hook facts to the problem. The caller must provide a
well-typed expression corresponding to the given kind. -/
def parse (p : Problem) (k : Kind) (e : Expr) : MetaM (Parsed × Problem) := do
  let (r,p') ← (Build.parse k e).run p
  return (r,(← Build.hooks.run p').2)

/-- Add a solver rule directly (in the rule language with canonical terms).
Caller must provide the correct type and follow the solver's syntax invariants.
For trusted tactic implementation. No validation. -/
def addRule (p : Problem) (r : Rule) : Problem :=
  { p with rules := p.rules.push r }

/-- Call the solver and return a proof of False. -/
def finish (p : Problem) (slots : Slots := {}) : MetaM Expr :=
  refutation slots p.rules

end Problem

abbrev Backend := Problem → MetaM Expr

structure Options extends Settings where
  backend : Backend := fun p => p.finish

/-- Core tactic. Caller supplies a well-typed goal and proofs. -/
def prove (target : Expr) (hs : Array Expr) (options : Options := {}) : MetaM Expr := do
  let target ← instantiateMVars target
  unless ← isProp target do throwError "price: expected a proposition"
  withLocalDeclD `hn (mkNot target) fun hn => withNewMCtxDepth do
    let (_,p) ← (Build.start target hn hs).run { settings := options.toSettings }
    let proof ← options.backend p
    return call ``Classical.byContradiction #[target, ← mkLambdaFVars #[hn] proof]

open Lean.Elab Lean.Elab.Tactic

def evalWith (options : Options) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `price fun target _ => do
    let hs ← hs.mapM fun h => elabTerm h none
    prove target hs options

/-- Growth-rate arithmetic with explicit hints. -/
scoped elab &"aprice" "[" hs:term,* "]" : tactic => evalWith {} hs.getElems

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction
