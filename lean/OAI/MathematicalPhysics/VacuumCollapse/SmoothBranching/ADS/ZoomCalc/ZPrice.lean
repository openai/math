module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPriceRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# The zprice solver

We extend the input language for the price arithmetic solver. Like that
solver, *not* intended to specify a complete logic. Use well-ground typeclass
instances and ordinary syntax; avoid unresolved metavariables. See module
ZPrice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra

public theorem projPi {ι : Type} (A : ι → Type) [∀ i, Prices (A i)]
    (f : ∀ i, A i) (i : ι) : valZ f ≤ valZ (f i) :=
  valZ_le_valZ.mpr fun _ h => h i

public theorem projMat {m n A : Type} [Prices A]
    (f : Matrix m n A) (i : m) : valZ f ≤ valZ (f i) :=
  valZ_le_valZ.mpr fun _ h => h i

public theorem memDisc (A : Type) [Sub A] [Prices A] (p : ℝ) (a x : A) :
    x ∈ disc p a ↔ High p (x-a) := Iff.rfl

public theorem memDelta [Zoom] (x : K) :
    x ∈ delta ↔ High 0 x := Iff.rfl

public theorem kValue [Zoom] (x : K) : valZ x ≤ valZ x := le_rfl

public theorem flipV {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] (x y : A) :
    valZ (x-y) = valZ (y-x) :=
  valZ_eq_valZ.mpr fun _ => by rw [← neg_sub y x, price_neg_iff]

public theorem flipS [Zoom] (x y : K) :
    (Up (x-y) → Dn (y-x)) ∧ (Dn (x-y) → Up (y-x)) ∧
    (Up (y-x) → Dn (x-y)) ∧ (Dn (y-x) → Up (x-y)) := by
  simp only [Up, Dn, sub_nonneg, sub_nonpos]
  exact ⟨id,id,id,id⟩

public theorem selfV {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] (x : A) :
    valZ (x-x) = ⊤ := valZ_top_iff.mpr (sub_self _)

meta section

open Lean Meta
open Ultra.Grow Ultra.Auction

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice.trigger

/-! ## Registering triggers -/

structure Entry where
  key : Name × Nat
  decl : Name
  params : Nat
  sign : Bool
  group : Name
  rank : Nat
  split : Nat
  deriving Inhabited

abbrev Table := Std.HashMap (Name × Nat) (List Entry)

initialize ext : SimpleScopedEnvExtension Entry Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t e => t.alter e.key fun es =>
      some ((e :: es.getD []).mergeSort (fun a b => a.rank ≤ b.rank))
  }

/-- Apply a theorem when zprice processes a term with that head. -/
scoped syntax (name := zpriceRule) &"zprice_rule" ppSpace ident
  (ppSpace &"sign")? (ppSpace &"group" ppSpace ident ppSpace num)?
  (ppSpace &"split" ppSpace num)? : attr
attribute [macro zpriceRule] Attributes.qualified

def pattern (key : Name) (t : Expr) : MetaM Expr := do
  let heads := #[(``valZ,3),(``Price,4),(``High,4),(``Low,4),(``ExactPrice,4),(``Up,2),(``Dn,2)]
  if let some e := t.find? (fun e =>
      e.isApp && e.getAppFn.constName?.any (fun n => heads.contains (n,e.getAppNumArgs)) &&
      e.appArg!.consumeMData.isAppOf key && !e.appArg!.hasLooseBVars) then
    return e.appArg!.consumeMData
  if let some e := t.find? (fun e => e.isAppOf key && !e.hasLooseBVars) then return e
  throwError "no occurrence of {key} in conclusion"

partial def keyArity (key : Name) (t : Expr) (num : Nat := 0) : MetaM (Nat × Nat) := do
  unless t.isForall do return ((← pattern key t).getAppNumArgs, num)
  if (t.binderInfo != .default || !(← isProp t.bindingDomain!)) then
    withLocalDecl `x t.binderInfo t.bindingDomain! fun x =>
      keyArity key (t.bindingBody!.instantiate1 x) (num+1)
  else return ((← pattern key t).getAppNumArgs, num)

initialize Attributes.register {
  name := ``zpriceRule
  descr := "register zprice trigger"
  add := fun decl stx kind => do
    let `(attr| zprice_rule $id $[sign%$sign]? $[group $g $r]? $[split $s]?) := stx
      | throwError "invalid attribute"
    let key ← Elab.realizeGlobalConstNoOverloadWithInfo id
    let (arity, params) ← MetaM.run' (keyArity key (← getConstInfo decl).type)

    ext.add ⟨(key,arity), decl, params, sign.isSome,
      ((g.map fun n => n.getId.eraseMacroScopes).getD .anonymous),
      (r.map (·.getNat)).getD 0, (s.map (·.getNat)).getD 1⟩ kind
}

/-- Try matching: arguments other than instances first. Then synthesize
the instance parameters and check complete definitional equality. -/
def applyEntry (e : Entry) (target : Expr) : MetaM (Option (Expr × Expr)) :=
  withImplicit <| withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels e.decl
    let (xs,bis,t) ← forallMetaBoundedTelescope (← inferType c) e.params
    let p ← pattern e.key.1 t
    unless ← isDefEqGuarded p.getAppFn target.getAppFn do return none
    let mut ty ← inferType p.getAppFn
    for a in p.getAppArgs, b in target.getAppArgs do
      unless ty.isForall do break
      unless ty.binderInfo.isInstImplicit do
        unless ← isDefEqGuarded a b do return none
      ty := ty.bindingBody!
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let .some i ← trySynthInstance (← instantiateMVars (← inferType x)) | return none
        unless ← isDefEqGuarded x i do return none
    unless ← isDefEqGuarded p target do return none
    let pf ← instantiateMVars (mkAppN c xs)
    if pf.hasMVar then return none
    let p ← instantiateMVars p
    -- Use the target spelling in the hint type (CSE and less defeq).
    let outTy := (← instantiateMVars t).replace fun e => if e == p then some target else none
    return some (outTy,pf)

/-! ## Reading expressions -/

structure Node where
  term : Expr
  cash : Expr
  cover : Expr
  cast? : Option (Expr × Expr) := none -- real expression and representation proof
  deriving Inhabited

structure State where
  sign : Bool
  nodes : PersistentHashMap Expr Node := {}
  leaves : PersistentHashMap UInt64 (List Node) := {}
  keys : PersistentHashMap Expr UInt64 := {}
  transformed : PersistentHashMap (Expr × Bool) Expr := {}
  -- One job per valuation input. For each *node*, try each trigger once.
  jobs : Array (Node × Expr) := #[]
  present : PersistentHashSet Expr := {}
  tried : PersistentHashSet (Expr × Name) := {}
  projected : PersistentHashSet Expr := {}

abbrev M := StateRefT State Build.M

def node (cov : Name) (args : Array Expr) : M Node := do
  let r := resultType (← getConstInfo cov).type args
  return { term := r.getArg! 0, cash := r.getArg! 1, cover := call cov args }

def rule (n : Name) (args : Array Expr) (priority := 1) : M Unit :=
  liftM (Build.rule n args priority)

def nodeAtom (t : Expr) : M Node := do
  rule ``marks #[t] 7
  node ``coversAtom #[t]

def args₂ (x y : Node) : Array Expr :=
  #[x.term, y.term, x.cash, y.cash, x.cover, y.cover]

partial def normalize (e : Expr) : M Expr := withIncRecDepth do
  let e := Build.head e
  if let some e' ← Build.reduce? e then normalize e' else return e

-- Syntactic fingerprint, ignoring most implicit arguments. Avoid expensive
-- negative defeq checks (e.g. two long, similar sums).

partial def fingerprint (e : Expr) : M UInt64 := withIncRecDepth do
  if let some k := (← get).keys.find? e then return k
  checkSystem "zprice key"
  let x ← normalize e
  let head := x.getAppFn
  let mut k := if let .const n _ := head then hash n else hash head
  if let some f := head.constName? then
    let mut t := (← getConstInfo f).type
    for a in x.getAppArgs do
      if !t.isForall || t.binderInfo == .default then
        k := mixHash k (← fingerprint a)
      if t.isForall then t := t.bindingBody!
    if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs ≥ 2 then k := mixHash k (hash (x.getArg! 1))
  else
    for a in x.getAppArgs do k := mixHash k (← fingerprint a)
  modify fun s => {s with keys := s.keys.insert e k}
  return k

def leaf (t : Expr) : M Node := do
  let k ← fingerprint t
  let ns := (← get).leaves.findD k []
  if let some n ← withImplicit (ns.findM?
      (fun n => if n.term.isAppOf ``valZ == t.isAppOf ``valZ then isDefEqGuarded n.term t
                 else pure false)) then
    return n
  let n ← nodeAtom t
  modify fun s => {s with leaves := s.leaves.insert k (n :: ns)}
  return n

def edge (x y : Node) : M Unit := rule ``edgeRules (args₂ x y)

def lattice (x y : Node) (min : Bool) : M Node := do
  let lm := if min then ``minRules else ``maxRules
  let args := #[x.term, y.term]
  rule lm args
  let r := resultType (← getConstInfo lm).type args
  let z ← nodeAtom ((r.getArg! 0).getArg! (if min then 0 else 1))
  edge x z; edge z x; edge y z; edge z y
  return z

def castNode (p : Expr) : M Node := do
  rule ``realMarks #[p]
  let u ← Build.parse .r p
  return { (← node ``coversReal #[p, u.term, u.proof]) with cast? := some (p,u.proof) }

def templates : M (Expr × Expr × Expr × Expr × Expr) := do
  let t := (← getConstInfo ``constants).type
  let a := t.getArg! 0
  let b := t.appArg!.getArg! 0
  return (a.getArg! 2, a.appArg!, b.getArg! 2, b.appArg!,
    t.appArg!.appArg!.bindingBody!.appArg!.appFn!)

def extSort (a : Expr) := a.isConstOf ``EReal

partial def parse (t : Expr) : M Node := withIncRecDepth do
  let t := Build.head t
  if let some n := (← get).nodes.find? t then return n
  checkSystem "zprice parse"
  let n ← read t
  unless ← isDefEqGuarded n.term t do throwError "zprice: instance mismatch on {t}"
  modify fun s => { s with nodes := s.nodes.insert t n }
  return n
where
  fallback (t : Expr) : M Node := do
    if let some e ← Build.reduce? t then parse e else leaf t
  read (t : Expr) : M Node := do
    match_expr (meta := false) t with
    | Real.toEReal p => castNode p
    | valZ a i x =>
      let z ← normalize x
      let n ← leaf (call ``valZ #[a,i,z])
      modify fun s =>
        if s.present.contains z then s
        else { s with jobs := s.jobs.push (n,z), present := s.present.insert z }
      return n
    | Bot.bot _ _ =>
      rule ``botMarks #[]
      nodeAtom (← templates).1
    | Top.top _ _ =>
      rule ``topMarks #[]
      nodeAtom (← templates).2.1
    | Nat.cast _ _ x => castNode (mkApp (← templates).2.2.2.2 x)
    | OfNat.ofNat _ x _ =>
      let some n := x.rawNatLit? | fallback t
      let (z,o,f) := (← templates).2.2
      castNode (if n == 0 then z else if n == 1 then o else mkApp f x)
    | Min.min _ _ x y => lattice (← parse x) (← parse y) true
    | Max.max _ _ x y => lattice (← parse x) (← parse y) false
    | Neg.neg _ _ x =>
      let n ← parse x
      rule ``negRules #[n.term]
      node ``coversNeg #[n.term, n.cash, n.cover]
    | HAdd.hAdd a b _ _ x y =>
      unless extSort a && extSort b do return ← fallback t
      let l ← parse x
      let r ← parse y
      rule ``addRules #[l.term,r.term]
      let n ← node ``coversAdd (args₂ l r)
      rule ``marks #[n.term] 7
      return n
    | HSub.hSub a b _ _ x y =>
      unless extSort a && extSort b do return ← fallback t
      parse (resultType (← getConstInfo ``mkSub).type #[x,y]).appArg!
    | HMul.hMul a b _ _ x y =>
      unless extSort a && extSort b do return ← fallback t
      let l ← parse x
      let some (p,hp) := l.cast? | fallback t
      let r ← parse y
      rule ``mulRules #[p,r.term,l.cash,hp]
      node ``coversMul #[p,r.term,l.cash,r.cash,hp,r.cover]
    | _ => fallback t

/-! ## Propositions

Compile formulas into the Price search engine's rule language. Same approach
there for connectives: distribute negations so we only need to handle the
positive and negative cases of inputs separately.
-/

def idMap (a : Expr) := call ``copy #[a]

def zeroLit (x : Expr) : Bool :=
  match_expr (Build.head x) with
  | OfNat.ofNat _ n _ => n.rawNatLit? == some 0
  | _ => false

def posLE (x y : Expr) : M Expr := do
  -- Optimize common fork: no separate node for min.
  match_expr (meta := false) (Build.head x) with
  | Min.min _ _ a b =>
    let v ← parse a
    let w ← parse b
    let z ← parse y
    edge v z; edge w z
    return call ``forkRules #[v.term,w.term,z.term]
  | _ => return call ``leRules (args₂ (← parse x) (← parse y))

def eqLemma (x y : Expr) (neg : Bool) : M Expr := do
  let (lm,args) :=
    if zeroLit y then (``eqZero,#[some x])
    else if zeroLit x then (``zeroEq,#[some y])
    else (if neg then ``eqIff else ``eqVia,#[some x,some y])
  mkAppOptM lm (#[none,none] ++ args ++ #[none,none])

def mark (head : Name) (x : Expr) : M Expr := do
  return call head #[(← parse x).term]

def signAtom (head : Name) (z x : Expr) : M Expr := do
  let v := (resultType (← getConstInfo ``kValue).type #[z,x]).appArg!
  let w := (← parse v).term.appArg!
  unless (← isDefEqGuarded (← inferType w) (← inferType x)) &&
      (← isDefEqGuarded w x) do
    throwError "zprice: sign alias mismatch"
  return call head #[z,w]

def guard? (p : Expr) : M (Option Expr) := do
  match_expr (meta := false) (Build.head p) with
  | H x => return some (← mark ``H x)
  | L x => return some (← mark ``L x)
  | Up z x => return some (← signAtom ``Up z x)
  | Dn z x => return some (← signAtom ``Dn z x)
  | _ => return none

partial def translate (p : Expr) (neg : Bool) : M Expr := withIncRecDepth do
  let p := Build.head p
  if let some e := (← get).transformed.find? (p,neg) then return e
  checkSystem "zprice formula"
  let e ← go p neg
  unless ← isDefEqGuarded (← inferType e).bindingDomain! (if neg then mkNot p else p) do
    throwError "zprice: instance mismatch on {p}"
  modify fun s => { s with transformed := s.transformed.insert (p,neg) e }
  return e
where
  go (p : Expr) (neg : Bool) : M Expr := do
    match_expr (meta := false) p with
    | Not x =>
      let f ← translate x (!neg)
      if neg then return call ``notNot #[x,← Build.result f,f]
      return f
    | And x y => pair neg ``andMap ``andNot x y
    | Or x y => pair neg ``orMap ``orNot x y
    | Iff x y => equiv neg ``Read.equiv #[x,y]
    | Price a i p x => equiv neg ``price_iff_valZ #[a,i,x,p]
    | Prices.price a i p x => equiv neg ``price_iff_valZ #[a,i,x,p]
    | High a i p x => equiv neg ``high_iff_valZ #[a,i,x,p]
    | Low a i p x => equiv neg ``low_iff_valZ #[a,i,x,p]
    | ExactPrice a i p x => equiv neg ``exactPrice_iff_valZ #[a,i,x,p]
    | Membership.mem a _ _ s x =>
      match_expr (meta := false) (← normalize s) with
      | disc b sub i q y =>
        unless ← isDefEq a b do throwError "unexpected disc type"
        equiv neg ``memDisc #[b,sub,i,q,y,x]
      | delta z =>
        unless ← isDefEq a (call ``K #[z]) do throwError "unexpected delta type"
        equiv neg ``memDelta #[z,x]
      | _ => throwError "zprice: unknown membership: {s}"
    | Eq a x y =>
      if extSort a then
        if neg then
          if y.isAppOf ``Top.top then return call ``notTop #[(← parse x).term]
          forward ``notEQ #[x,y]
        else return call ``eqRules (args₂ (← parse x) (← parse y))
      else if (kind? (Build.head a)).isSome then Build.transform p neg
      else bridge neg (← eqLemma x y neg)
    | Ne a x y =>
      -- Let Auction handle ≠ on its own numeric sorts directly.
      if (kind? (Build.head a)).isSome then Build.transform p neg
      else translate (mkNot (← mkEq x y)) neg
    | LE.le a _ x y => cmp p neg false a x y
    | LT.lt a _ x y => cmp p neg true a x y
    | GE.ge a _ x y => cmp p neg false a y x
    | GT.gt a _ x y => cmp p neg true a y x
    | Up z x =>
      if neg then forward ``upNot #[z,x]
      else return idMap (← signAtom ``Up z x)
    | Dn z x =>
      if neg then forward ``dnNot #[z,x]
      else return idMap (← signAtom ``Dn z x)
    | Guard x q => translate (← mkArrow (call ``H #[x]) q) neg
    | _ =>
      if !neg then
        if let some atom ← guard? p then return idMap atom
      if ← Build.isArrow p then
        let a := p.bindingDomain!
        let b := p.bindingBody!
        if !neg then
          if let some atom ← guard? a then
            let f ← translate b false
            return call ``guardMap #[atom,b,← Build.result f,f]
        equiv neg ``Read.imply #[a,b]
      else if let some e ← Build.reduce? p then translate e neg
      else Build.transform p neg

  cmp (p : Expr) (neg lt : Bool) (a x y : Expr) : M Expr := do
    let a ← normalize a
    if extSort a then
      if neg then forward (if lt then ``notLT else ``notLE) #[x,y]
      else if lt then return call ``ltRules (args₂ (← parse x) (← parse y))
      else posLE x y
    else if a.isAppOf ``K then
      let z := a.appArg!
      if lt then
        if zeroLit x then equiv neg ``kLtPos #[z,y]
        else if zeroLit y then equiv neg ``kLtNeg #[z,x]
        else equiv neg ``kLt #[z,x,y]
      else if zeroLit x then translate (call ``Up #[z,y]) neg
      else if zeroLit y then translate (call ``Dn #[z,x]) neg
      else equiv neg ``kLe #[z,x,y]
    else Build.transform p neg

  pair (neg : Bool) (lm lmNot : Name) (x y : Expr) : M Expr := do
    let f ← translate x neg
    let g ← translate y neg
    return call (if neg then lmNot else lm) #[x,y,← Build.result f,← Build.result g,f,g]

  bridge (neg : Bool) (e : Expr) : M Expr := do
    let f ← translate (← inferType e).appArg! neg
    Build.pre neg e f

  equiv (neg : Bool) (lm : Name) (args : Array Expr) : M Expr :=
    bridge neg (call lm args)

  forward (lm : Name) (args : Array Expr) : M Expr := do
    let ty := resultType (← getConstInfo lm).type args
    let f ← translate ty.bindingBody! false
    return call ``compose #[ty.bindingDomain!,ty.bindingBody!,← Build.result f,call lm args,f]

def input (t h : Expr) (neg : Bool) (split : Nat) : M Unit := do
  let f ← translate t neg
  let ty ← Build.result f
  Build.push ty (mkApp f h) split

def hint (h : Expr) (split := 0) : M Unit := do
  let t ← instantiateMVars (← inferType h)
  unless ← isProp t do throwError "zprice: not proof {h}"
  input t (← instantiateMVars h) false split

def lookup (table : Table) (x : Expr) : List Entry :=
  match x.getAppFn.constName? with
  | none => []
  | some k => table.getD (k,x.getAppNumArgs) []

/-- Should we try inferring the price of `f i` from that of `f`?
For efficiency only try if the prefix (or an earlier one in the spine)
is itself present in the problem, or might trigger. -/
partial def prefixUseful (table : Table) (f : Expr) : M Bool := withIncRecDepth do
  let f ← normalize f
  if (← get).present.contains f || !(lookup table f).isEmpty then return true
  if f.isApp then prefixUseful table f.appFn! else return false

def projection (f i : Expr) : MetaM (Option Expr) := observing? do
  let p ← withReducible (whnf (← inferType f))
  if p.isAppOf ``Matrix then return ← mkAppM ``projMat #[f,i]
  unless p.isForall do throwError "not pi or matrix"
  let b := mkLambda `x .default p.bindingDomain! p.bindingBody!
  mkAppM ``projPi #[b,f,i]

def project (table : Table) (x : Expr) : M Unit := do
  unless x.isApp && !(← get).projected.contains x do return
  if (← prefixUseful table x.appFn!) then
    modify fun s => { s with projected := s.projected.insert x }
    if let some h ← projection x.appFn! x.appArg! then hint h

def once (n : Node) (k : Name) : M Bool := do
  if (← get).tried.contains (n.term,k) then return false
  modify fun s => { s with tried := s.tried.insert (n.term,k) }
  return true

def trigger (table : Table) (n : Node) (x : Expr) : M Unit := do
  if ← once n .anonymous then
    let a := n.term.getArg! 0
    let i := n.term.getArg! 1
    let y := n.term.appArg!
    if let .some g ← withImplicit
        (trySynthInstance (call ``PriceFinite #[a,i])) then
      rule ``priceFinite #[a,i,g,y]
    if (← get).sign then
      let a' ← normalize a
      if a'.isAppOf ``K then hint (call ``kSplit #[a'.appArg!,y]) 7
  let mut success : List Name := []
  for e in lookup table x do
    if e.sign && !(← get).sign then continue
    if success.contains e.group then continue
    unless ← once n e.decl do continue
    let h ← applyEntry e x
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice.trigger] "{x}, trying {e.decl}: {if h.isSome then "ok" else "-"}"
    if let some (t,pf) := h then
      unless ← isProp t do throwError "zprice: trigger expected proof"
      input t pf false e.split
      if !e.group.isAnonymous then success := e.group :: success

def process : M Unit := do
  let table := ext.getState (← getEnv)
  let mut i := 0
  repeat
    repeat
      let some (n,x) := (← get).jobs[i]? | break
      if i > 1000 then throwError "zprice: too many triggers"
      checkSystem "zprice trigger"
      trigger table n x
      i := i+1
    for (_,x) in (← get).jobs do project table x
    if i == (← get).jobs.size then break

/-- If both directions of a difference occur, suggest their symmetry.
Last pass; doesn't have to trigger new rules. -/
def flips : M Unit := do
  let mut seen : Std.HashSet (UInt64 × UInt64) := {}
  for (_,t) in (← get).jobs do
    match_expr (meta := false) t with
    | HSub.hSub a _ _ _ x y =>
      let i ← fingerprint x
      let j ← fingerprint y
      if i == j then offer ``selfV #[x]
      if seen.contains (j,i) then
        offer ``flipV #[x,y]
        if (← get).sign && (← normalize a).isAppOf ``K then
          offer ``flipS #[x,y]
      seen := seen.insert (i,j)
    | _ => pure ()
where
  offer (n : Name) (args : Array Expr) : M Unit := do
    if let some h ← liftM (observing? (mkAppM n args)) then hint h

def start (t h : Expr) (hs : Array Expr) : M Unit := do
  Build.register (mkConst ``nil)
  Build.register (mkConst ``one)
  input t h true 0
  for g in hs do hint g
  process
  flips
  Build.hooks

public def prove (target : Expr) (hs : Array Expr) (options : Auction.Options := {})
    (sign := false) : MetaM Expr := do
  let t ← instantiateMVars target
  unless ← isProp t do throwError "zprice: expected proposition"
  withLocalDeclD `hn (mkNot t) fun h => withNewMCtxDepth do
    let (_,p) ← ((start t h hs).run {sign}).run {settings := options.toSettings}
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice] "sending {p.rules.size} rules to price solver"
    let pf ← options.backend p
    return call ``Classical.byContradiction #[t,← mkLambdaFVars #[h] pf]

open Lean.Elab Lean.Elab.Tactic

public section
syntax args := ("+" &"sign")? "[" term,* "]"

end

public def evalWith (options : Auction.Options) (args : TSyntax ``args) : TacticM Unit :=
  closeMainGoalUsing `zprice fun target _ => do
    let `(args| $[+ sign%$sign]? [$hs,*]) := args | throwUnsupportedSyntax
    let hs ← hs.getElems.mapM (fun h => elabTerm h none)
    prove target hs options sign.isSome

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice
