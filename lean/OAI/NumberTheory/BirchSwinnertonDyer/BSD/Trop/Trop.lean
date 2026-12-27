module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Solve

/-!
A tactic for routine explicit polynomial cost inequalities. See `trop`.
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop
open Lean Elab Tactic Meta
open Search

inductive K where | nat | int | rat | real | nne
  deriving Inhabited, DecidableEq, Repr

def K.of? (t : Expr) : MetaM (Option K) := do
  let getK (u : Expr) : Option K :=
    if u.isConstOf ``Nat then .some .nat
    else if u.isConstOf ``Int then .some .int
    else if u.isConstOf ``Rat then .some .rat
    else if u.isConstOf ``Real then .some .real
    else if u.isConstOf ``NNReal then .some .nne
    else none
  if let some k := getK t then return some k
  return getK (← withReducible (whnf t))

def K.dom (k : K) : Expr :=
  mkConst (match k with
    | .nat => ``Dom.nat
    | .int => ``Dom.int
    | .rat => ``Dom.rat
    | .real => ``Dom.real
    | .nne => ``Dom.nne)

structure Input where
  k : K
  l : Expr
  r : Expr
  strict : Bool
  proof : Expr
deriving Inhabited

structure Term where
  k : K
  /-- source term (type k.α) -/
  x : Expr
  m : M
  /-- k.OK x m.val -/
  proof : Expr
deriving Inhabited

structure ParseState where
  unfold : Array Name
  p : Problem := {}
  atomDict : Std.HashMap Expr Nat := {}
  cache : Std.HashMap Expr (Option Term) := {}
  nonneg : Std.HashMap Expr Expr := {}
deriving Inhabited

abbrev PM := StateRefT ParseState MetaM

def atom (v : Expr) : PM M := do
  if let some i := (←get).atomDict[v]? then return .atom i v
  let i := (← get).p.atoms.size
  modify fun s =>
    {s with p.atoms := s.p.atoms.push v
            atomDict := s.atomDict.insert v i}
  return .atom i v

def zero : M := .atom 0 (mkConst ``Dom.monZero)
def two : M := .atom 1 (mkConst ``Dom.monTwo)

def rule (l r : M) (proof : Expr) (strict := false) (pre : Option M := none) : PM Unit :=
  modify fun s => {s with p.rules := s.p.rules.push ⟨⟨⟨l,r,strict⟩,proof⟩,pre⟩}

def splitRule (l r l' r' : M) (proof : Expr) : PM Unit :=
  modify fun s =>
    {s with p.splits := s.p.splits.push ⟨⟨l,r,false⟩,⟨l',r',false⟩,proof⟩}

def plus (p q : M) : PM M := do
  let a := #[p.val,q.val]
  let z ← atom (call ``Dom.monAdd a)
  rule p z (call ``addL a)
  rule q z (call ``addR a)
  splitRule z (.mul two p) z (.mul two q) (call ``addUp a)
  return z

def numeral (k : K) (e : Expr) (n : Nat) : PM Term := do
  if n == 0 then return ⟨k,e,zero,call ``Dom.zero #[k.dom]⟩
  if n == 1 then return ⟨k,e,.unit,call ``Dom.one #[k.dom]⟩
  if n == 2 then return ⟨k,e,two,call ``Dom.two #[k.dom]⟩
  let m ← atom (call ``Dom.monNat #[nn n])
  let lo := n.log2
  let exact' := 2^lo == n
  let hi := if exact' then lo else lo+1
  rule (.pow two (lo-1)) m
    (call (if exact' then ``numeq1 else ``numlower) #[nn n,nn lo,rflTrue]) (!exact')
  rule m (.pow two (hi-1))
    (call (if exact' then ``numeq2 else ``numupper) #[nn n,nn hi,rflTrue]) (!exact')
  return ⟨k,e,m,call ``Dom.numeral #[k.dom,nn n]⟩

def leaf (k : K) (e : Expr) : PM (Option Term) := do
  if k == .nne then return some ⟨k,e,←atom e,call ``Dom.nne_ok #[e]⟩
  let proof ←
    if k == .nat then pure (some (call ``Dom.nat_ok #[e]))
    else pure ((←get).nonneg[e]?.map (fun h => call ``Dom.valid #[k.dom,e,h]))
  let some proof := proof | return none
  let m ← atom (call ``Dom.val #[k.dom,e])
  if k == .nat then rule .unit m (call ``Dom.nat_step #[e,m.val,proof]) false (some m)
  return some ⟨k,e,m,proof⟩

inductive Op where | add | mul | div | max | mini

def binary (k : K) (e : Expr) (op : Op) (x y : Term) : PM (Option Term) := do
  let p := x.m
  let q := y.m
  let args := #[k.dom,x.x,y.x,p.val,q.val,x.proof,y.proof]
  let short := #[p.val, q.val]
  match op with
  | .mul => return some ⟨k,e,.mul p q,call ``Dom.mul args⟩
  | .add => return some ⟨k,e,← plus p q,call ``Dom.add args⟩
  | .max =>
    let m ← atom (call ``Dom.monMax short)
    rule p m (call ``maxL short)
    rule q m (call ``maxR short)
    splitRule m p m q (call ``maxUp short)
    return some ⟨k,e,m,call ``Dom.max' args⟩
  | .mini =>
    let m ← atom (call ``Dom.monMin short)
    rule m p (call ``minL short)
    rule m q (call ``minR short)
    splitRule p m q m (call ``minDn short)
    return some ⟨k,e,m,call ``Dom.min' args⟩
  | .div =>
    if k == .nat then
      let some z ← leaf k e | return none
      let m := z.m
      let args := #[x.x,y.x,p.val,q.val,m.val,x.proof,y.proof,z.proof]
      rule (.mul m q) p (call ``Dom.natDiv1 args)
      rule zero q (call ``Dom.natDivPos args) true (some m)
      rule p (.mul (← plus m .unit) q) (call ``Dom.natDiv2 args) true (some q)
      return some z
    if k == .int then return none
    let m ← atom (call ``monDiv short)
    rule (.mul m q) p (call ``div_le short)
    rule zero q (call ``div_pos short) true (some m)
    rule p (.mul m q) (call ``div_ge short) false (some q)
    let pf :=
      if k == .rat then ``Dom.ratDiv else if k == .nne then ``Dom.nneDiv else ``Dom.realDiv
    return some ⟨k,e,m,call pf (args.extract 1)⟩

def expn (k : K) (e : Expr) (x : Term) (n : Nat) : PM Term := do
  let v := x.m.val
  let proof := call ``Dom.pow #[k.dom,x.x,v,nn n,x.proof]
  if n != 0 then return ⟨k,e,.pow x.m (n-1),proof⟩
  let m ← atom (call ``monPow #[v,nn 0])
  rule m .unit (call ``pow_zero_l #[v])
  rule .unit m (call ``pow_zero_r #[v])
  return ⟨k,e,m,proof⟩

def recast (k : K) (e : Expr) (x : Term) : Option Term :=
  let a := #[x.x,x.m.val,x.proof]
  let mk (n : Name) := some (Term.mk k e x.m (call n a))
  match x.k,k with
  | .nat,_ => some ⟨k,e,x.m,call ``Dom.natCast (#[k.dom] ++ a)⟩
  | .int,.real => mk ``Dom.intReal
  | .int,.rat => mk ``Dom.intRat
  | .rat,.real => mk ``Dom.ratReal
  | .nne,.real => mk ``Dom.nneReal
  | _,_ => none

def lit? (e : Expr) : Option Nat :=
  if let .lit (.natVal n) := e then some n
  else if e.isConstOf ``Nat.zero || e.isAppOfArity ``Zero.zero 2 then some 0
  else if e.isAppOfArity ``One.one 2 then some 1
  else e.nat?

partial def head (e : Expr) : PM Expr := do
  let e := e.consumeMData.headBeta.consumeMData
  let next ←
    match e.getAppFn with
    | .fvar i => do
      let val := (←i.getDecl).value?
      pure (val.map fun v => mkAppN v e.getAppArgs)
    | .const n _ =>
      if (← get).unfold.contains n then unfoldDefinition? e
      else pure none
    | .letE _ _ v b _ => pure (some (mkAppN (b.instantiate1 v) e.getAppArgs))
    | _ => pure none
  if let some u := next then withIncRecDepth (head u) else return e

def binaryOp? : Name → Option Op
  | ``HMul.hMul | ``Mul.mul | ``Nat.mul => some .mul
  | ``HAdd.hAdd | ``Add.add | ``Nat.add => some .add
  | ``HDiv.hDiv | ``Div.div | ``Nat.div => some .div
  | ``Max.max => some .max
  | ``Min.min => some .mini
  | _ => none

def castKind? : Name → Option K
  | ``Nat.cast | ``NatCast.natCast | ``Int.ofNat => some .nat
  | ``Int.cast | ``IntCast.intCast => some .int
  | ``Rat.cast | ``RatCast.ratCast => some .rat
  | ``NNReal.toReal => some .nne
  | _ => none

mutual
partial def parse (k : K) (e : Expr) : PM (Option Term) := withIncRecDepth do
  let e ← head e
  if let some r := (←get).cache[e]? then return r
  let mut r ← composite k e
  if r.isNone then r ← leaf k e
  if let some t := r then
    if t.m.size > 8 then
      let v := t.m.val
      let a ← atom v
      let pf := call ``ref #[v]
      rule a t.m pf
      rule t.m a pf
      r := some {t with m := a}
  modify fun s => {s with cache := s.cache.insert e r}
  return r

partial def composite (k : K) (e : Expr) : PM (Option Term) := do
  if let some n := lit? e then return some (← numeral k e n)
  let some op := e.getAppFn.constName? | return none
  if let some o := binaryOp? op then
    let .app (.app _ a) b := e | return none
    if (←K.of? (←inferType a)) != some k || (←K.of? (←inferType b)) != some k then return none
    let some x ← parse k a | return none
    let some y ← parse k b | return none
    return ← binary k e o x y
  if op == ``HPow.hPow || op == ``Pow.pow || op == ``Nat.pow then
    let .app (.app _ a) b := e | return none
    let some n := lit? (← head b) | return none
    if (←K.of? (←inferType a)) != some k || (←K.of? (←inferType b)) != some .nat then return none
    let some x ← parse k a | return none
    return some (← expn k e x n)
  if let some src := castKind? op then
    let .app _ a := e | return none
    if (←K.of? (←inferType a)) != some src then return none
    let some x ← parse src a | return none
    return recast k e x
  if op == ``Nat.succ then
    let .app _ a := e | return none
    let some x ← parse .nat a | return none
    return ← binary k e .add x (←numeral .nat (nn 1) 1)
  return none
end

/-- Normalize head before attempting to read an inequality.
In particular negated goals after `by_contra` can have annotations
or applications left over. -/
private partial def relHead (t : Expr) : MetaM Expr := withIncRecDepth do
  Core.checkSystem "trop.relHead"
  let t := t.consumeMData
  match t.getAppFn with
  | .mdata _ f => relHead (mkAppN f t.getAppArgs)
  | .letE _ _ v b _ => relHead (mkAppN (b.instantiate1 v) t.getAppArgs)
  | .lam .. => if t.isApp then relHead t.headBeta else return t
  | _ => return t

partial def inputs (h : Expr) (t : Expr) : MetaM (List Input) := withIncRecDepth do
  Core.checkSystem "trop.inputs"
  let u ← relHead t
  if u.isAppOfArity ``And 2 then
    let args := u.getAppArgs
    let hs₁ ← inputs (call ``And.left (args.push h)) args[0]!
    let hs₂ ← inputs (call ``And.right (args.push h)) args[1]!
    return hs₁ ++ hs₂
  let neg := u.isAppOfArity ``Not 1
  let u ← if neg then relHead u.appArg! else pure u
  let rel := u.getAppFn.constName?.getD .anonymous
  let eq := rel == ``Eq
  let rev := rel == ``GE.ge || rel == ``GT.gt
  let nat := rel == ``Nat.lt || rel == ``Nat.le
  let strict := rel == ``GT.gt || rel == ``LT.lt || rel == ``Nat.lt
  unless eq && !neg || rev || strict || rel == ``LE.le || nat do return []
  let some k ← (if nat then pure (some K.nat) else K.of? (u.getArg! 0)) | return []
  let .app (.app _ a) b := u | return []
  let (x,y) := if rev then (b,a) else (a,b)
  let mk (n : Name) := call n #[k.dom,x,y,h]
  if eq then
    return [⟨k,x,y,false,mk ``Dom.eq1⟩,⟨k,y,x,false,mk ``Dom.eq2⟩]
  if neg then
    return [⟨k,y,x,!strict,mk (if strict then ``Dom.not_lt else ``Dom.not_le)⟩]
  return [⟨k,x,y,strict,h⟩]

def setup (xs : Array Input) : PM Problem := do
  discard <| atom two.val
  rule .unit two (mkConst ``two_strict) true
  for r in xs do
    if r.k != .nat && lit? (← head r.l) == some 0 then
      let e ← head r.r
      let pf := if r.strict then call ``Dom.weak #[r.k.dom,r.l,r.r,r.proof] else r.proof
      modify fun s => {s with nonneg := s.nonneg.insert e pf}
  for r in xs do
    let some x ← parse r.k r.l | continue
    let some y ← parse r.k r.r | continue
    rule x.m y.m (call (if r.strict then ``Dom.lt else ``Dom.le)
      #[r.k.dom,x.x,y.x,x.m.val,y.m.val,x.proof,y.proof,r.proof]) r.strict
  let p := (← get).p
  -- Bias split order towards root before children.
  return {p with splits := p.splits.reverse}

def proveFalse (hyps : Array Expr) (unfold : Array Name) : MetaM Expr := do
  let mut xs := #[]
  for h in hyps do
    let t ← instantiateMVars (← inferType h)
    if !h.hasMVar && !t.hasMVar then
      xs := xs ++ (← inputs h t).toArray
  let p ← (setup xs).run' {unfold}
  match ← run p with
  | .ok pf => return Lean.ShareCommon.shareCommon pf
  | .error v =>
    let scale := v[1]!.getD 1
    let mut msg := m!"trop relaxation admits model (last ≤16 monoids' log₂ values):"
    for i in [v.size-16:v.size] do
      let s := match v[i]! with
      | none => "-∞"
      | some n => toString (n/scale)
      msg := msg ++ m!"\n  {s} : {p.atoms[i]!}"
    throwError msg

def prove (g : MVarId) (hs : Array Expr) (unfold : Array Name) : MetaM Unit := do
  let checkOpen (g : MVarId) : MetaM Unit := do
    if ← g.isAssignedOrDelayedAssigned then throwError "trop goal already assigned"
  let finish (g : MVarId) (hyps : Array Expr) : MetaM Unit := do
    let pf ← instantiateMVars (← proveFalse hyps unfold)
    if pf.hasExprMVar then throwError "metavariable in trop proof"
    checkOpen g
    unless ← g.checkedAssign pf do throwError "trop could not assign proof"
  let work (g : MVarId) : MetaM Unit := g.withContext do
    checkOpen g
    if (← g.getType).isConstOf ``False then
      finish g hs
    else
      let [g'] ← g.apply (mkConst ``Classical.byContradiction)
        | throwError "Expected a proposition"
      let (h,g') ← g'.intro1P
      g'.withContext do
        finish g' (hs.push (.fvar h))
  g.withContext do
    checkOpen g
    let t ← instantiateMVars (← g.getType)
    if (← relHead t).isAppOfArity ``Eq 3 then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``le_antisymm)
      gs.forM work
    else work g

/--
Prove routine inequalities in nonnegative arithmetic, by tropical
relaxation and LP. Works well for monomial comparisons with generous
budgets (don't expect tight bounds for + or numerals!).

`trop`, `trop [facts]`, `trop only [facts]`, `trop (unfold := [defs]) ...`.
Unless `only`, also looks for facts in the local context. Uses direct facts and And.
Facts/goals are ≤, <, = (or reversed; False goals too).

Atoms matched *syntactically*, after reducing head lets/beta and unfolding
specified definitions at head, not recursively normalizing atoms.
Domains ℕ,ℤ,ℚ,ℝ,ℝ≥0. Standard instances only. Signed-domain
variables/atoms need explicit 0≤ or 0<. Supports ×, ^ (nat literal), min,
max, + (up to factor 2 per operation), casts, / (field or nat approx).
No guarantees of success or efficiency; splits for additions may be
exponential. Countermodel in failure message for rough guidance only.

Intended for straightforward goals (finish a fully elaborated inequality;
no need to infer any metavariables), with ordinary arithmetic throughout
(standard instances, ops, numerals, etc., also in any facts/local context
it reads). It builds proof terms for the kernel; like many tactics it does
not type-check the proof as it constructs it. Unsupported inputs (e.g.
nonstandard instances) could lead to ill-typed terms and late errors. Also
beware huge reductions, e.g., if conversions around giant powers are
involved.
-/
syntax (name := tropTac) &"trop" (" (" &"unfold" " := " "[" ident,* "]" ")")?
    (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
 | `(tactic| trop $[(unfold := [$ds,*])]? $[only%$only]? $[[$hs,*]]?) => withMainContext do
  let goal ← getMainGoal
  let ds ← (ds.map (·.getElems) |>.getD #[]).mapM (fun id => return (← realizeGlobalConstNoOverloadWithInfo id))
  let items ← (hs.map (·.getElems) |>.getD #[]).mapM fun stx => do
    instantiateMVars (← elabTerm stx none)
  let more ← if only.isSome then pure #[] else getLocalHyps
  liftMetaFinishingTactic fun g => do
    unless g == goal do throwError "trop goal changed"
    prove g (more ++ items) ds

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop
