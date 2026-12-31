module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.Canon
public meta import Lean.Meta.SynthInstance
public meta import Lean.Meta.LitValues
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# A tensor ring tactic

`tens_ring` proves identities involving symbolic tensor contractions.

* Core: language and base proof combinators
* Canon: symmetry reduction and graph canonization
* This file: elaboration, relation search, proof assembly

`prove`, `proveTask`, and `Input.run` may also be useful e.g. to build
automation for your own tensor operations. Other definitions should be
considered implementation details.
-/

/-! ## Reading a tensor problem and expanding by distributivity -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing

public meta section
set_option autoImplicit false

open Lean Meta

namespace Input

/-- No unfolding (and in particular no unfolding local definitions).
Just head beta, zeta internal lets, and remove annotations at head. -/
partial def head (e : Expr) : CoreM Expr := do
  checkSystem "tens_ring"
  let e := e.cleanupAnnotations
  match e.getAppFn with
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .lam .. => if e.isApp then head e.headBeta else return e
  | _ => return e

def hasAny (e : Expr) (xs : Array Expr) : Bool :=
  !xs.isEmpty && e.hasFVar && (e.find? fun a => a.isFVar && xs.contains a).isSome

def small (type : Expr) : MetaM Bool := do
  isDefEq (← inferType type) (mkSort oneLevel)

structure FieldOps where
  field : Expr
  divide : Expr
  inv : Expr

/-- Configuration and current parameters. Atom identification is at reducible
transparency by default; `!` uses default transparency. -/
structure Context extends Ops where
  field? : Option FieldOps
  transparency : TransparencyMode
  ps : Array Expr := #[]
  psSorts : Array SortId := #[]

/-- Symbols are identified at each fixed signature. -/
abbrev Signature := Option SortId × Array SortId

structure State where
  sorts : Array SortInfo := #[]
  syms : Array Expr := #[]
  groups : Std.HashMap Signature (Array SymId) := {}
  symCache : Std.HashMap (Signature × Expr) SymId := {}

abbrev M := ReaderT Context (StateRefT State MetaM)

def getEnvData : M Env := do
  let c ← read
  let s ← get
  return { c with syms := s.syms, sorts := s.sorts }

def findSort? (t : Expr) : M (Option SortId) := do
  withTransparency (← read).transparency do
    let ts := (← get).sorts
    for i in [:ts.size] do
      if ← isDefEq t ts[i]!.type then return some i
    return none

def registerSort (t : Expr) : M Unit := do
  unless (← findSort? t).isSome do
    modify fun s => {s with sorts := s.sorts.push ⟨t, none⟩}

def registerFin (s : SortId) (f : Expr) : M Unit := do
  let some prev := (← get).sorts[s]!.fin? | do
    modify fun st => {st with sorts := st.sorts.modify s ({· with fin? := some f})}
    return
  unless ← isDefEq f prev do
    throwError "tens_ring: incompatible Fintype instances"

inductive Op
  | add | sub | mul | pow | div

def binOp? (e : Expr) : Option Op :=
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``HAdd.hAdd, 6 | some ``Add.add, 4 => some .add
  | some ``HSub.hSub, 6 | some ``Sub.sub, 4 => some .sub
  | some ``HMul.hMul, 6 | some ``Mul.mul, 4 => some .mul
  | some ``HSMul.hSMul, 6 | some ``SMul.smul, 5 => some .mul
  | some ``HPow.hPow, 6 | some ``Pow.pow, 5 => some .pow
  | some ``HDiv.hDiv, 6 | some ``Div.div, 4 => some .div
  | _, _ => none

def literalShape (e : Expr) : CoreM Bool := do
  let e ← head e
  return e.isAppOf ``OfNat.ofNat || e.isAppOf ``Zero.zero || e.isAppOf ``One.one

/-- Pre-pass to discover index sorts. We look for sums and deltas
even without checking the ring operations (over-approximation is fine). -/
partial def collect (ps : Array Expr) (input : Expr) : M Unit := withIncRecDepth do
  let e ← head input
  match_expr e with
  | Neg.neg _ _ a => collect ps a
  | Finset.sum i _ _ set f =>
    unless (← head set).isAppOfArity ``Finset.univ 2 && !hasAny i ps do return
    if ← small i then
      registerSort i
      withLocalDeclD `i i fun x => collect (ps.push x) (mkApp f x)
  | ite _ p _ x y =>
    unless ← literalShape x <&&> literalShape y do return
    let_expr Eq i _ _ := (← head p) | return
    if hasAny i ps then return
    if ← small i then registerSort i
  | _ =>
    let some op := binOp? e | return
    collect ps e.appFn!.appArg!
    match op with
    | .pow | .div => pure ()
    | _ => collect ps e.appArg!

/-! ### Atom abstraction

Traverse down nondependent argument paths; every maximal argument of an
index sort (not an implicit instance, independent of local binders) provides one slot. Its content
will be processed recursively in the first-order language. Thus we can
typically recognize the same tensor head on all of its appearances. Any
remaining parameters (e.g., those used dependently) are safely abstracted
as a group, at the cost of possibly missing matches.
-/

structure Hole where
  sort : SortId
  placeholder : Expr
  value : Expr

abbrev AbstractM := StateRefT (Array Hole) M

/-- The *output* expression may mention placeholders; it is never passed
back into type-aware operations until placeholders are abstracted. -/
partial def excavate (locals : Array Expr) (e : Expr) : AbstractM Expr := withIncRecDepth do
  match ← head e with
  | .app f a =>
    let ty ← whnfForall (← inferType f)
    let f' ← excavate locals f
    if !ty.isArrow || ty.bindingInfo!.isInstImplicit then return mkApp f' a
    if !hasAny a locals then
      if let some s ← findSort? ty.bindingDomain! then
        let x := mkFVar (← mkFreshFVarId)
        modify fun hs => hs.push ⟨s, x, a⟩
        return mkApp f' x
    -- This preserves typing: changing along an arrow argument preserves
    -- the result type, and dependent arguments are left alone.
    return mkApp f' (← excavate locals a)
  | .lam n d b bi =>
    withLocalDeclD n d fun x => do
      let v ← excavate (locals.push x) (b.instantiate1 x)
      return .lam n d (v.abstract #[x]) bi
  | e' => return e'

def intern (sig : Signature) (e : Expr) : M SymId := do
  let key := (sig, e)
  if let some i := (← get).symCache[key]? then return i
  let group := (← get).groups.getD sig #[]
  for i in group do
    if ← withTransparency (← read).transparency <| isDefEq e (← get).syms[i]! then
      modify fun s => {s with symCache := s.symCache.insert key i}
      return i
  let i := (← get).syms.size
  modify fun s => {s with
    syms := s.syms.push e
    groups := s.groups.insert sig (group.push i)
    symCache := s.symCache.insert key i }
  return i

def symbol (result : Option SortId) (e : Expr) : M (SymId × List Hole) := do
  let ts := (← get).sorts
  if ts.isEmpty then return (← intern (result, #[]) e, [])
  let ps := (← read).ps
  let (f, hs) ← (excavate #[] e).run #[]
  let mut hs := hs
  if hasAny f ps then
    for id in (collectFVars {} f).fvarIds do
      let p := mkFVar id
      if let some i := ps.idxOf? p then
        let s := (← read).psSorts[i]!
        hs := hs.push ⟨s, p, p⟩
  if hs.size > maxSize then throwError "tens_ring: too many slots in symbol"
  let sorts := hs.map Hole.sort
  let f := closeLams (hs.map Hole.placeholder) (sorts.map (ts[·]!.type)) f
  return (← intern (result, sorts) f, hs.toList)

partial def index (s : SortId) (e : Expr) : M Term := withIncRecDepth do
  let e ← head e
  if let some i := (← read).ps.idxOf? e then
    if (← read).psSorts[i]! == s then return .param i
  let (f, hs) ← symbol (some s) e
  let t : Term := .app f (← hs.mapM fun h => index h.sort h.value)
  checkIndices [t]
  return t

def atom (e : Expr) : M Atom := do
  let (f, hs) ← symbol none e
  let ts ← hs.mapM fun h => index h.sort h.value
  checkIndices ts
  return ⟨.fn f, ts⟩

/-! ### Literal coefficients -/

partial def natVal? (e : Expr) : MetaM (Option Nat) := withIncRecDepth do
  let e ← head e
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``Nat.succ 1 then return (← natVal? e.appArg!).map Nat.succ
  if let some n ← getNatValue? e then
    if ← isDefEq e (mkRawNatLit n) then return some n
  return none

/-- Read the usual literals of type ℚ, checking against a canonical
term by defeq (in particular, don't assume the instances are standard). -/
def rational? (e : Expr) : MetaM (Option Rat) := do
  if let some q ← readVal (← head e) then
    if ← withTransparency .all (isDefEq e (qExpr q)) then return some q
  return none
where
  readVal e := match_expr e with
    | Inv.inv _ _ x => return (← getRatValue? x).map (·⁻¹)
    | Neg.neg _ _ x => return (← getRatValue? x).map (-·)
    | _ => getRatValue? e

/-- Is this operation the standard one for our ring? -/
def standard (op expected : Expr) : MetaM Bool := do
  unless ← isDefEq (← inferType op) (← inferType expected) do return false
  isDefEq op expected

def natPf (c : Ops) (n : Nat) : Expr :=
  mkApp3 (c.A ``L.of_nat) (mkRawNatLit n) (qExpr n) ttPf

def FieldOps.R (f : FieldOps) (o : Ops) (n : Name) : Expr :=
  mkApp2 (mkConst n [o.level]) o.type f.field

def FieldOps.A (f : FieldOps) (o : Ops) (n : Name) : Expr :=
  mkApp (f.R o n) o.alg

/-- Get coefficient and proof of equality of input to `c q`, if literal. -/
partial def coeff? (ctx : Context) (input : Expr) : MetaM (Option (Rat × Expr)) := withIncRecDepth do
  let o := ctx.toOps
  let e ← head input
  -- `head` has already cleaned outermost annotations; in application
  -- cases we can thus safely use `e.appFn!` (one level).
  match_expr (meta := false) e with
  | OfNat.ofNat _ n _ =>
    let some n ← natVal? n | return none
    if n == 0 then
      if ← isDefEq e o.zero then return some (0, o.A ``L.of_zero)
    if n == 1 then
      if ← isDefEq e o.one then return some (1, o.A ``L.of_one)
    if ← isDefEq e (mkApp (o.R ``L.castNat) (mkRawNatLit n)) then return some (n, natPf o n)
  | Zero.zero _ _ =>
    if ← isDefEq e o.zero then return some (0, o.A ``L.of_zero)
  | One.one _ _ =>
    if ← isDefEq e o.one then return some (1, o.A ``L.of_one)
  | Inv.inv _ _ a =>
    let some f := ctx.field? | return none
    if ← standard e.appFn! f.inv then
      if let some (q, p) ← coeff? ctx a then
        return some (q⁻¹, mkApp5 (f.A o ``L.of_inv) a (qExpr q) p (qExpr q⁻¹) ttPf)
  | Neg.neg _ _ a =>
    if ← standard e.appFn! o.neg then
      if let some (q, p) ← coeff? ctx a then
        return some (-q, mkApp5 (o.A ``L.of_neg) a (qExpr q) p (qExpr (-q)) ttPf)
  | DFunLike.coe _ _ _ _ f a =>
    unless (← head f).isAppOf ``algebraMap do return none
    if ← standard e.appFn! (o.A ``L.c) then
      if let some q ← rational? a then
        return some (q, refl o.level o.type (o.c q))
  | _ =>
    if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
      if let some n ← natVal? e.appArg! then
        if ← standard e.appFn! (o.R ``L.castNat) then
          return some (n, natPf o n)
    if e.isAppOfArity ``Int.cast 3 || e.isAppOfArity ``IntCast.intCast 3 then
      if let some n ← getIntValue? e.appArg! then
        let v := intExpr n
        if ← isDefEq e.appArg! v <&&> standard e.appFn! (o.R ``L.castInt) then
          return some (n, mkApp3 (o.A ``L.of_int) v (qExpr n) ttPf)
    if e.isAppOfArity ``Rat.cast 3 || e.isAppOfArity ``RatCast.ratCast 3 then
      let some f := ctx.field? | return none
      if ← standard e.appFn! (f.R o ``L.castRat) then
        if let some q ← rational? e.appArg! then
          return some (q, mkApp (f.A o ``L.of_rat) (qExpr q))
  return none

/-- Card of Fin n becomes the cast of n (itself evaluated when literal). -/
def makeCard (ix : Ix) : M Card := do
  let c ← read
  let cast ← opExpr c.level ``L.castNat #[c.type, c.ring]
  let lhs := mkApp2 (c.R ``L.card) ix.type ix.fin
  let t ← withTransparency c.transparency do whnf ix.type
  if t.isAppOfArity ``Fin 1 then
    let n ← instantiateMVars t.appArg!
    let rhs := mkApp cast n
    let p := mkApp2 (c.R ``L.card_fin) n ix.fin
    if let some v ← natVal? n then
      return ⟨.inl v, c.pf <| c.trans ⟨lhs, rhs, some p⟩ ⟨rhs, c.c v, some (natPf c.toOps v)⟩⟩
    else
      return ⟨.inr (← atom rhs), p⟩
  let a := mkApp2 (mkConst ``Fintype.card [.zero]) ix.type ix.fin
  return ⟨.inr (← atom (mkApp cast a)), refl c.level c.type lhs⟩

/-! ### Expansion -/

/-- Expansion size estimate for catching e.g. accidental high powers. -/
structure Size where
  terms : Nat := 1
  /-- Max factors + dummies -/
  width : Nat := 1
deriving Inhabited

def Size.checked (s : Size) : M Size := do
  checkSystem "tens_ring"
  if s.terms > 4096 || s.width > maxSize || s.terms * s.width > 65536 then
    throwError "tens_ring: expansion too large"
  return s

/-- `bare?` is used to recognize symmetries. It is set only for *definitional*
equality of input to an atom or its negation. -/
structure Parsed extends Expansion where
  size : Size := {}
  bare? : Option (Atom × Bool) := none
deriving Inhabited

def parseAtom (e : Expr) : M Parsed := do
  let c ← read
  if let some (q, pf) ← coeff? c e then
    return { (c.literal q).via c.toOps ⟨e, c.c q, some pf⟩ with }
  let a ← atom e
  return { (← getEnvData).atomic a with bare? := some (a, false) }

def multiply (l r : Parsed) : M Parsed := do
  let size ← Size.checked ⟨l.size.terms * r.size.terms, l.size.width + r.size.width⟩
  return { (← getEnvData).product l.toExpansion r.toExpansion with size }

def via (p : Parsed) (lhs pf : Expr) : M Parsed := do
  return { p.toExpansion.via (← read).toOps ⟨lhs, p.expr, some pf⟩ with size := p.size }

def powPos (a : Expr) (p : Parsed) : Nat → M Parsed
  | 0 => do
    let c ← read
    via p (mkApp2 c.power a (mkRawNatLit 1)) (mkApp (c.R ``L.pow1) a)
  | n+1 => do
    let c ← read
    let m ← multiply (← powPos a p n) p
    via m (mkApp2 c.power a (mkRawNatLit (n+2)))
      (mkApp2 (c.R ``L.powS) a (mkRawNatLit (n+1)))

def parseBin (parse : Expr → M Parsed) (tag : Op) (op a b : Expr) : M Parsed := do
  let c ← read
  let expr := mkApp2 op a b
  let add (f : Expansion → Expansion → Expansion) : M Parsed := do
    let p ← parse a
    let q ← parse b
    let size ← Size.checked ⟨p.size.terms + q.size.terms, max p.size.width q.size.width⟩
    return { f p.toExpansion q.toExpansion with size }
  match tag with
  | .add => if ← standard op c.add then return ← add c.plus
  | .sub => if ← standard op c.sub then return ← add c.minus
  | .mul =>
    if ← standard op c.mul then return ← multiply (← parse a) (← parse b)
    if ← standard op (c.A ``L.qsmul) then
      if let some q ← rational? a then
        return ← via (← multiply {c.literal q with} (← parse b)) expr
          (mkApp2 (c.A ``L.of_smul) (qExpr q) b)
  | .pow =>
    if ← standard op c.power then
      if let some n ← natVal? b then
        if n ≤ 128 then
          match n with
          | 0 =>
            let p ← via {c.literal 1 with} c.one (c.A ``L.of_one)
            return ← via p expr (mkApp (c.R ``L.pow0) a)
          | n+1 => return ← powPos a (← parse a) n
  | .div =>
    if let some f := c.field? then
      if ← standard op f.divide then
        let p ← multiply (← parse a) (← parseAtom (mkApp f.inv b))
        return ← via p expr (mkApp2 (f.R c.toOps ``L.div) a b)
  parseAtom expr

partial def parse (input : Expr) : M Parsed := withIncRecDepth do
  let c ← read
  let e ← head input
  match_expr (meta := false) e with
  | Neg.neg _ _ a =>
    if ← standard e.appFn! c.neg then
      let p ← parse a
      let bare? := match p.bare? with
        | some (a, false) => some (a, true)
        | _ => none
      return { c.negative p.toExpansion with size := p.size, bare? }
  | Finset.sum i _ _ set f =>
    -- A sum needs a fixed domain and fixed Fintype.
    let_expr Finset.univ _ fin := (← head set) | return ← parseAtom e
    unless ← small i do return ← parseAtom e
    let some s ← findSort? i | return ← parseAtom e
    if hasAny i c.ps || hasAny fin c.ps then return ← parseAtom e
    if ← standard e.appFn! (c.sm ⟨i, fin⟩) then
      registerFin s fin
      return ← withLocalDeclD `i i fun x => do
        let p ← withReader (fun c => {c with ps := c.ps.push x, psSorts := c.psSorts.push s})
          (parse (mkApp f x))
        let size ← Size.checked ⟨p.size.terms, p.size.width + 1⟩
        return { (← getEnvData).sum s x p.toExpansion with size }
  | ite _ q d one zero =>
    unless ← literalShape one <&&> literalShape zero do return ← parseAtom e
    let_expr Eq i l r := (← head q) | return ← parseAtom e
    unless ← small i do return ← parseAtom e
    let some s ← findSort? i | return ← parseAtom e
    if ← isDefEq one c.one <&&> isDefEq zero c.zero then
      let a := Atom.delta s (← index s l) (← index s r)
      return ← via {(← getEnvData).atomic a with} e
        (mkApp4 (c.R ``L.delta_in) i l r d)
  | _ =>
    if let some op := binOp? e then
      return ← parseBin parse op e.appFn!.appFn! e.appFn!.appArg! e.appArg!
  parseAtom e

/-! ### Assembling the task -/

def equality (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let type ← instantiateMVars (← whnf e)
  if type.hasExprMVar then throwError "tens_ring: metavariables in {type}"
  let_expr Eq r a b := type | throwError "tens_ring expected equality, got {e}"
  return (r, a, b)

/-- Open the parameters of an input identity. -/
def openFact {α} (f : Expr)
    (k : Array Expr → Array Expr → Expr → Expr → M α) : M α := do
  let ty ← instantiateMVars (← inferType f)
  if ty.hasExprMVar then throwError "tens_ring: metavariables in type of {f}"
  forallTelescopeReducing ty fun xs eq => do
    let (t, a, b) ← equality eq
    unless ← isDefEq t (← read).type do
      throwError "tens_ring: equality in wrong type {t}"
    let tys ← xs.mapM (fun x => do instantiateMVars (← inferType x))
    for t in tys do
      if t.hasExprMVar || hasAny t xs then
        throwError "tens_ring expected independent parameters, got {t}"
      if ← isProp t then throwError "tens_ring didn't expect hypothesis {t}"
    k xs tys a b

def collectFact (f : Expr) : M Unit :=
  openFact f fun xs tys a b => do
    for t in tys do registerSort t
    collect xs a
    collect xs b

/-- Forget order/bracketing, keep the multiset of labels of all the
nodes of a term. -/
partial def labels (acc : List Term) : Term → List Term
  | .app f xs => xs.foldl labels (.app f [] :: acc)
  | t => t :: acc

def bag (ts : List Term) : List Term :=
  (ts.foldl labels []).mergeSort fun x y => !(compare x y).isGT

/-- An equation on a single atom which merely rearranges its arguments
(or rearranges labels within its argument terms) is processed as an intrinsic
symmetry; preserving bags guarantees finite orbits. -/
def symmetry? (f : Expr) (n : Nat) (l r : Parsed) : Option Symm := do
  let (a, false) ← l.bare? | none
  let (b, neg) ← r.bare?
  guard (a.head == b.head)
  let keys := bag a.args
  guard (keys == bag b.args)
  for i in [:n] do guard (keys.contains (.param i))
  return ⟨n, a, b, neg, f⟩

def parseFact (f : Expr) : M (Fact ⊕ Symm) :=
  openFact f fun xs tys a b => do
    let psSorts ← tys.mapM fun t => do
      let some s ← findSort? t | throwError "tens_ring: unknown sort"
      return s
    let (l, r) ← withReader (fun c => {c with ps := xs, psSorts}) do
      pure (← parse a, ← parse b)
    if let some symm := symmetry? f xs.size l r then return .inr symm
    let c ← read
    let expansion := c.plusNeg l.toExpansion r.toExpansion
    let eq0 : Eqn := ⟨mkApp2 c.add a (mkApp c.neg b), c.zero,
      some <| mkApp3 (c.R ``L.of_eq) a b (mkAppN f xs)⟩
    let pf := c.pf (c.trans (c.symm expansion.eqn) eq0)
    return .inl ⟨xs.size, expansion.poly, closeLams xs tys pf⟩

def task (lhs rhs : Expr) (fs : Array Expr) : M Task := do
  collect #[] lhs
  collect #[] rhs
  fs.forM collectFact
  let l ← parse lhs
  let r ← parse rhs
  let norm := (← read).plusNeg l.toExpansion r.toExpansion
  let rules ← fs.mapM parseFact
  let facts := rules.filterMap Sum.getLeft?
  let symsEq := rules.filterMap Sum.getRight?
  let cards ← (← get).sorts.mapM fun s =>
    s.fin?.mapM fun f => makeCard ⟨s.type, f⟩
  return { lhs, rhs, norm, data := { (← getEnvData) with facts, symsEq, cards } }

def fieldOps? (level : Level) (type ring : Expr) : MetaM (Option FieldOps) := do
  let .some f ← trySynthInstance (mkApp (mkConst ``Field [level]) type) | return none
  let f ← instantiateMVars f
  if f.hasExprMVar then return none
  let args := #[type, f]
  let r ← opExpr level ``L.fieldRing args
  if ← withNewMCtxDepth (isDefEq r ring) then
    return some ⟨f, ← opExpr level ``L.divide args, ← opExpr level ``L.inv args⟩
  return none

/-- Parse and expand a goal and facts. Like the tactic, assumes expressions
(and entities they depend on) free of unresolved metavariables. -/
def run (goal : Expr) (facts : Array Expr) (transparency : TransparencyMode) :
    MetaM Task := withDefault do
  let goal ← instantiateMVars goal
  let facts ← facts.mapM instantiateMVars
  if goal.hasExprMVar || facts.any Expr.hasExprMVar then
    throwError "tens_ring: unresolved metavariables"
  let (type, lhs, rhs) ← equality goal
  let level ← getDecLevel type
  let ring ← instantiateMVars (← synthInstance (mkApp (mkConst ``CommRing [level]) type))
  let algType := (← inferType (mkApp2 (mkConst ``L.c [level]) type ring)).bindingDomain!
  let alg ← instantiateMVars (← synthInstance algType)
  if ring.hasExprMVar || alg.hasExprMVar then
    throwError "tens_ring: metavariables in instances"
  let ctx : Context := {
    toOps := ← Ops.make level type ring alg
    field? := ← fieldOps? level type ring
    transparency
  }
  -- Freeze here: don't want unification to succeed by assigning level
  -- metavariables e.g. just because we're trying to identify index sorts.
  -- Do instance synthesis outside this, so as to not leak any new metavariables.
  withNewMCtxDepth <| (task lhs rhs facts ctx).run' {}

end Input

end

/-!
## Tensor relation search

Ultimately a linear-span certificate: adding scalar multiples of instances
of user identities, the goal polynomials coincide after canonicalization.
Instances here have the form "substitute parameters, multiply by a monomial,
and sum".

We discover instances by matching against canonical monomials. The LHS of
each identity defines its triggers. The fast phase resembles rewriting
(just try the first match on any monomial currently needed); the fallback
explores more relations. Throughout we use sparse Gaussian elimination.
-/

public meta section
set_option autoImplicit false

open Lean

/-- Scalar multiples of instances, to add to LHS minus RHS to get zero. -/
abbrev Certificate := Array (Rat × Use)

structure Failure where
  reason : String
  remainder : Array Piece

namespace Search

abbrev Idx := Nat

/-- Sparse equation (a linear combination of canonical monomials claimed
to be zero). -/
abbrev Row := Std.TreeMap Idx Rat

def Row.incr (r : Row) (i : Idx) (q : Rat) : Row :=
  let w := r.getD i 0 + q
  if w == 0 then r.erase i else r.insert i w

structure Work where
  row : Row := {}
  /-- Multiples of earlier relations added to get this row. -/
  trail : Array (Nat × Rat) := #[]
deriving Inhabited

/-- A new independent relation: the row for some instance,
reduced against the previous pivots. -/
structure Pivot where
  work : Work
  pivot : Idx
  source : Use
deriving Inhabited

structure Config where
  maxDegree : Nat := 32
  maxUses : Nat := 1000

structure State where
  config : Config
  -- Monomials
  monos : Array Mono := #[]
  ids : Std.HashMap Mono Idx := {}
  -- Elimination
  -- Goal reduced against the pivots so far.
  goal : Work := {}
  basis : Array Pivot := #[]
  -- Pivot variable → position in basis
  order : Std.HashMap Idx Nat := {}
  -- Triggers
  primary : Array Idx := #[]
  secondary : Array Idx := #[]
  exhausted : Std.HashSet Idx := {}
  seen : Std.HashSet Use := {}
  hitDegree : Bool := false

def State.done (s : State) : Bool := s.goal.row.isEmpty
def State.hitUses (s : State) : Bool := s.seen.size >= s.config.maxUses
def State.stop (s : State) : Bool := s.done || s.hitUses

abbrev M := StateRefT State SolveM

def intern (m : Mono) : M Idx := do
  if let some i := (← get).ids[m]? then return i
  let i := (← get).monos.size
  modify fun s => {s with monos := s.monos.push m, ids := s.ids.insert m i}
  return i

def fill (r : Row) : Poly → M Row
  | .node l t => do fill (← fill r l) t
  | .leaf a => do
    if a.q == 0 then
      -- Still check size after instantiation: proof generation visits
      -- even these terms.
      checkSystem "tens_ring"
      for b in a.m.atoms do checkIndices b.args
      return r
    let n ← normalize a.m
    let some m := n.rhs? | return r
    if n.scale == 0 then return r
    return r.incr (← intern m) (a.q * n.scale)

def Work.elim (w : Work) (index : Nat) (p : Pivot) : Work :=
  let q := -w.row[p.pivot]! / p.work.row[p.pivot]!
  let r := p.work.row.foldl (fun r i c => r.incr i (q * c)) w.row
  ⟨r, w.trail.push (index, q)⟩

def reduce (w₀ : Work) : M Work := do
  let s ← get
  let mut w := w₀
  repeat
    let n := s.basis.size
    let j := w.row.foldl (fun j i _ => min j (s.order.getD i n)) n
    if j == n then break
    checkSystem "tens_ring (reduce)"
    w := w.elim j s.basis[j]!
  return w

def pick? (r goal : Row) (prefer : Idx) : Option Idx :=
  if r.contains prefer then some prefer
  else
    let ks := r.keysArray
    ks.find? goal.contains <|> ks[0]?

def State.insert (s : State) (p : Pivot) : State :=
  let j := s.basis.size
  let s := {s with basis := s.basis.push p, order := s.order.insert p.pivot j}
  if s.goal.row.contains p.pivot then
    {s with goal := s.goal.elim j p, primary := s.primary ++ p.work.row.keysArray}
  else s

/-- Add a relation, with preferred pivot. -/
def add (prefer : Idx) (u : Use) : M Unit := do
  if (← get).seen.contains u then return
  modify fun s => {s with seen := s.seen.insert u}
  let f := (← read).facts[u.fact]!
  let r ← fill {} (f.poly.map (u.apply 1))
  modify fun s => {s with secondary := s.secondary ++ r.keysArray}
  let w ← reduce { row := r }
  if let some i := pick? w.row (← get).goal.row prefer then
    modify (·.insert ⟨w, i, u⟩)

def propagate (weights : Array Rat) (w : Work) (scale : Rat) : Array Rat :=
  w.trail.foldl (fun v (i, q) => v.modify i (· + scale * q)) weights

def State.certificate (s : State) : Certificate := Id.run do
  let n := s.basis.size
  let mut weights := propagate (Array.replicate n 0) s.goal 1
  let mut cert := #[]
  for k in [:n] do
    let i := n-1-k
    let q := weights[i]!
    if q != 0 then
      let p := s.basis[i]!
      weights := propagate weights p.work q
      cert := cert.push (q, p.source)
  return cert

/-! ### Triggers -/

structure Trigger where
  fact : Nat
  params : Nat
  dummies : Nat
  atoms : Array Atom

/-- Use canonical monomials in LHS as triggers (or RHS if LHS
vanishes). Constant monomial *can* be a trigger, but then we won't
allow multiplying by any factors. -/
def triggers : M (Array Trigger) := do
  let facts := (← read).facts
  let mut ts := #[]
  for i in [:facts.size] do
    let f := facts[i]!
    let .node l r := f.poly | throwError "tens_ring: missing LHS"
    let row ← fill {} l
    let row ← if row.isEmpty then fill {} r else pure row
    for j in row.keysArray do
      let m := (← get).monos[j]!
      ts := ts.push ⟨i, f.arity, m.dom.size, m.atoms⟩
  return ts

structure Target where
  idx : Idx
  sorts : Array SortId
  atoms : Array Atom

/-- Having matched the trigger, separate the extra factors and dummies.
A pattern summation dummy must correspond to a summation dummy unused
outside the match. -/
def instance? (t : Target) (fact : Nat) (taken : Mask) (s : Subst) : Option Use := do
  let args ← s.args?
  let mut factors := #[]
  for i in [:t.atoms.size] do
    if !taken.testBit i then
      let a := t.atoms[i]!
      guard (s.used &&& a.mask == 0)
      factors := factors.push a
  let extra := (Array.range t.sorts.size).filter (fun i => !s.used.testBit i)
  let mapping := invert t.sorts.size extra
  let lower := Term.subst .param (fun i => .dummy mapping[i]!)
  let dom := Dom.ofSorts (extra.map (t.sorts[·]!))
  let m : Mono := ⟨dom, Factors.ofAtoms (factors.map (·.map lower))⟩
  return ⟨fact, m, args.map lower⟩

/-- Try matching pattern factors, using all target factor orientations.
`true` means we tried all matches. In the primary phase we can bail
out early if this monomial becomes a pivot. -/
def matchesAll (t : Target) (fact : Nat) (first : Bool) (taken : Mask) (s : Subst) :
    List Atom → M Bool
  | [] => do
    let some u := instance? t fact taken s | return true
    add t.idx u
    let state ← get
    return !(state.stop || (first && state.order.contains t.idx))
  | a :: tail => do
    checkSystem "tens_ring (matching)"
    let mut seen := []
    for i in [:t.atoms.size] do
      if !taken.testBit i then
        let b := t.atoms[i]!
        if a.head == b.head && !seen.contains b then
          seen := b :: seen
          for c in ← orbit b do
            if let some s' := s.atom a c.atom then
              unless ← matchesAll t fact first (taken ||| bit i) s' tail do return false
    return true

def visit (ts : Array Trigger) (idx : Idx) (first : Bool) : M Unit := do
  if (← get).exhausted.contains idx then return
  if first then
    unless (← get).goal.row.contains idx do return
  let m := (← get).monos[idx]!
  let t : Target := ⟨idx, m.dom.sorts, m.atoms⟩
  if t.atoms.size > (← get).config.maxDegree then
    modify fun s => {s with hitDegree := true}
  else
    for tr in ts do
      if tr.atoms.size <= t.atoms.size && tr.dummies <= t.sorts.size &&
          (!tr.atoms.isEmpty || t.atoms.isEmpty) then
        let init := Subst.empty tr.params tr.dummies
        unless ← matchesAll t tr.fact first 0 init tr.atoms.toList do return
  modify fun s => {s with exhausted := s.exhausted.insert idx}

def phase (ts : Array Trigger) (first : Bool) : M Unit := do
  let mut k := 0
  repeat
    let s ← get
    if s.stop then break
    checkSystem "tens_ring"
    let some i := (if first then s.primary else s.secondary)[k]? | break
    k := k + 1
    visit ts i first

def run (goal : Poly) : M Unit := do
  let row ← fill {} goal
  let keys := row.keysArray
  modify fun s => {s with goal := {row}, primary := keys, secondary := keys}
  if (← get).stop then return
  let ts ← triggers
  if ts.isEmpty then return

  -- Focus on the support of the current goal row; in typical applications
  -- (simple contraction rewrites) this suffices.
  phase ts true

  -- Otherwise, also trigger on all monomials reached via such rewrites
  -- (support of all generated relations). Doesn't matter if they have
  -- already been eliminated from the goal.
  phase ts false

def solve (goal : Poly) (config : Config := {}) : SolveM (Except Failure Certificate) := do
  let (_, s) ← (run goal).run { config }
  if s.done then return .ok s.certificate
  let reason :=
    if s.hitUses then " (reached relation limit)"
    else if s.hitDegree then " (search cut at high degree)"
    else ""
  let remainder := s.goal.row.toArray.map (fun (i, q) => (⟨q, s.monos[i]!⟩ : Piece))
  return .error { reason, remainder }

end Search

end

/-! ## Producing the final proof -/

meta section
set_option autoImplicit false
section
open Lean

namespace Proof

variable (p : Problem)

/-- Distribute the context of an instance over a polynomial. `t` is in
a context with one loose bvar (dummy tuple for the instance). -/
def distribute (u : Use) (q : Rat) (g : Body) (t : Expanded) : Expansion :=
  let close := mkLam1 g.ix.type
  let start (name : Name) := g.args (mkApp (p.A name) (qExpr q))
  let lhs := mkApp (start ``L.ctx) (close t.val)
  match t with
  | .node _ l r =>
    p.finishTwo (distribute u q g l) (distribute u q g r) lhs
      (mkApp2 (start ``L.ctx_add) (close l.val) (close r.val))
  | .leaf _ a =>
    let b := u.apply q a.toPiece
    .ofProof (p.leaf b (p.body b.m)) lhs
      (mkApp6 (start ``L.ctx_val) (qExpr a.q) a.body.ix.type a.body.ix.fin
        (close a.body.f) (qExpr b.q) ttPf)

/-- Expansion with LHS zero. -/
def instances : Tree (Rat × Use) → CoreM Expansion
  | .node l r => do
    let x := p.plus (← instances l) (← instances r)
    return x.via p.toOps (p.symm (p.addAC.rId p.zero))
  | .leaf (q, u) => do
    checkSystem "tens_ring"
    let fact := p.facts[u.fact]!
    let g := p.body u.context
    let args := u.args.map (p.term (Env.unpack u.context.dom (.bvar 0)))
    let t := ({p.toEnv with ps := args}).expand fact.poly
    let r := distribute p u q g t
    let close := mkLam1 g.ix.type
    let pf := mkApp2 (g.args (mkApp (p.A ``L.ctx_zero) (qExpr q)))
      (close t.val) (close (mkAppN fact.proof args))
    return r.via p.toOps (p.symm ⟨r.expr, p.zero, some pf⟩)

def appendCert (e : Expansion) (cert : Certificate) : CoreM Expansion := do
  if cert.isEmpty then return e
  let result := p.plus e (← instances p (Tree.ofArray cert))
  return result.via p.toOps (p.symm (p.addAC.rId e.expr))

/-- Canonical monomial labels as natural numbers, for the final AC
cancellation. -/
structure Entry where
  key : Nat
  q : Rat
  body : Body

abbrev Keys := Std.HashMap Mono Nat

def toZero (b : Body) : Eqn :=
  ⟨p.val 0 b, p.zero, some <| b.args (p.A ``L.val_zero)⟩

def canonicalize : Expanded → StateRefT Keys SolveM (ToForest Entry)
  | .node _ l r => do return p.addAC.join (← canonicalize l) (← canonicalize r)
  | .leaf _ a => do
    checkSystem "tens_ring"
    if a.q == 0 then return ⟨none, toZero p a.body⟩
    let n ← normalize a.m
    let h ← n.prove p.toEnv a.q
    let some m := n.rhs? | return ⟨none, h⟩
    let q := a.q * n.scale
    let b := p.body m
    if q == 0 then return ⟨none, p.trans h (toZero p b)⟩
    let key ← modifyGet fun map =>
      if let some i := map[m]? then (i, map) else (map.size, map.insert m map.size)
    return ⟨some (.leaf h.rhs ⟨key, q, b⟩), h⟩

/-- Add the coefficients in a single group. -/
def combine : Cached Entry → Eqn × Entry
  | .leaf e a => (.rfl e, a)
  | .node _ l r =>
    let (h, x) := combine l
    let (k, y) := combine r
    let q := x.q + y.q
    let pf := mkApp2 (x.body.args (mkApp2 (p.A ``L.val_add) (qExpr x.q) (qExpr y.q)))
      (qExpr q) ttPf
    let s := p.addEq h k
    let eqn := p.trans s ⟨s.rhs, p.val q x.body, some pf⟩
    (eqn, {x with q})

partial def cancel (f : Forest Entry) (lo hi : Nat) : SolveM Eqn := do
  let some t := f | return .rfl p.zero
  if hi ≤ lo+1 then
    let (e, x) := combine p t
    if x.q != 0 then throwError "tens_ring: bad certificate"
    return p.trans e (toZero p x.body)
  let mid := (lo+hi)/2
  let (l, r, first) := p.addAC.split (·.key < mid) f
  let h := p.addEq (← cancel l lo mid) (← cancel r mid hi)
  return p.trans (p.trans first h) (p.addAC.rId p.zero)

def build (goal : Task) (cert : Certificate) : SolveM Expr := do
  let ex ← appendCert p goal.norm cert
  let (normal, keys) ← (canonicalize p ex.tree).run {}
  let zero ← cancel p normal.forest 0 keys.size
  let h := p.trans (p.trans ex.eqn normal.eqn) zero
  return mkApp3 (p.R ``L.to_eq) goal.lhs goal.rhs (p.pf h)

end Proof

def Failure.report (f : Failure) (p : Problem) : CoreM MessageData := do
  let n := 10
  let mut msg := m!"tens_ring did not solve{f.reason}. Remainder after elimination \
    (lambda-bound indices summed):"
  for a in f.remainder[:n] do
    let ts := a.m.dom.sorts.map (fun s => p.sorts[s]!.type)
    let ds := (Array.range ts.size).reverse.map Expr.bvar
    let prod ← Core.betaReduce (ts.foldr mkLam1 (p.factors ds a.m.factors))
    msg := msg ++ m!"\n  {toString a.q} × ({prod})"
  if f.remainder.size > n then msg := msg ++ m!"\n  ... ({f.remainder.size-n} more)"
  return msg

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing

def solve (task : Task) (config : Search.Config) : SolveM (Except Failure Expr) := do
  match ← Search.solve task.norm.poly config with
  | .ok cert =>
    trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing] "{cert.size} relation(s) used, {(← get).normals.size} normalizations"
    let proof ← Proof.build task.data task cert
    return .ok (ShareCommon.shareCommon proof)
  | .error failure => return .error failure

/-- Solver on a task from `Input.run`. Also allows callers to add valid
symmetries (which should preserve label bags). -/
public def proveTask (task : Task) (config : Search.Config := {}) : MetaM Expr := do
  match ← (solve task config task.data).run' {} with
  | .ok proof => return proof
  | .error failure => throwError (← failure.report task.data)

/-- Meta-level entry point. Calls the solver and produces a proof on success. -/
public def prove (goal : Expr) (facts : Array Expr := #[])
    (transparency : Meta.TransparencyMode := .reducible)
    (config : Search.Config := {}) : MetaM Expr := do
  let task ← Input.run goal facts transparency
  proveTask task config

end

initialize maxDegree : Lean.Option Nat ←
  Lean.Option.register `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.maxDegree {
  defValue := 32
  descr := "maximum degree for triggering rewrites in tens_ring"
}

initialize maxUses : Lean.Option Nat ←
  Lean.Option.register `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.maxUses {
  defValue := 1000
  descr := "maximum number of relations generated in tens_ring"
}

open Lean Meta Elab Tactic

def elabRule (stx : TSyntax ``Parser.Tactic.rwRule) : TacticM Expr := do
  let `(Parser.Tactic.rwRule| $[←%$rev]? $term) := stx | throwUnsupportedSyntax
  let f ← instantiateMVars (← elabTerm term none)
  if rev.isNone then return f
  withRef stx <| withDefault do
    forallTelescopeReducing (← inferType f) fun xs _ => do
      mkLambdaFVars xs (← mkEqSymm (mkAppN f xs))

/-- Solve tensor identities (ring operations over a rational algebra and
finite sums). Optional identities, with universally quantified index
variables, are used as symmetries and contraction rewrite rules.
`tens_ring!` uses default instead of reducible transparency for atom
identification. -/
scoped syntax (name := tensRing) "tens_ring"
  (" [" Parser.Tactic.rwRule,* "]")? : tactic

/-- Variant of `tens_ring` with default transparency. -/
scoped syntax (name := tensRingBang) "tens_ring!"
  (" [" Parser.Tactic.rwRule,* "]")? : tactic

def evalTac (rules : Option (Syntax.TSepArray ``Parser.Tactic.rwRule ","))
    (tr : TransparencyMode) : TacticM Unit := withMainContext do
  let fs ← if let some rules := rules then rules.getElems.mapM elabRule else pure #[]
  let goal ← (← getMainGoal).getType
  let opts ← getOptions
  let config : Search.Config := {
    maxDegree := TensRing.maxDegree.get opts
    maxUses := TensRing.maxUses.get opts
  }
  let proof ← prove goal fs tr config
  closeMainGoal `tens_ring proof

elab_rules : tactic
  | `(tactic| tens_ring $[[$rules,*]]?) => evalTac rules .reducible

elab_rules : tactic
  | `(tactic| tens_ring! $[[$rules,*]]?) => evalTac rules .default

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing
