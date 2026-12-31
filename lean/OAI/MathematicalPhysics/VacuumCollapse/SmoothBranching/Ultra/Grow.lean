module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Rules
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear

/-!
# The `ugrow` tactic for growth rates in `Ultra`

**Usage:** `ugrow [h₁,h₂,...]`. Pass explicit proof terms (like `linarith only`).
No automatic context. For examples see the end of this file.

Targets **order of magnitude** reasoning. Handles quite complex combinations of

* big-O, little-o and their strict/symmetric variants (`≲`, `≺`, `≺₀`, `≐`, with
  or without `[b]`), and `b.ok`,
* `Ev` of comparisons of reals (order, equality, non-equality),
* ordinary comparisons of reals,
* and, or, not.

Goal may also be `False`. A hint may also be a comparison `a ≤ b` of budgets,
used with reflexivity/transitivity and `Budget.base_le`. Budgets are not
automatically put in total order.

Syntax/features on reals:

* Multiplication / division / inverse, negation, absolute value, square root,
  literal natural powers, real powers (`^`) with **nonnegative base**.
  Handles zeros. For real exponents, does linear arithmetic in the exponent
  at a given base (including rational coefficients). Doesn't use comparison
  hypotheses between exponents as such; if needed, give a comparison between
  two powers as a hint instead.
* Addition / subtraction: only *tropical* rules with signs. In particular, the
  sum is bounded in magnitude mod constants by one of the addends; if there's
  no cancellation (addends same sign), both are bounded by the sum. Also
  the reversed statements treating one of the addends as the sum.
  Don't expect the tactic to use associativity/commutativity of addition or
  even basic identities like `x + x = 2*x` exactly.
* Zero and one; signs and comparisons with 1 of numerals and decimals.
  Not general exact computations like `2 < 3` or `0.5 = 1/2` (give such
  facts as hints if needed). Decimals work as coefficients in real exponents.
* Opaque atoms for other expressions. Recognizes that terms not depending
  on `UIdx` are standard constants (if syntactically constant after head beta).
  Adds nonnegativity of norms if recognized.

The tactic isn't intended to be complete. Syntax matching is basic (the usual
notation with standard instances; head-beta; tries defeq with instances to
identify opaque atoms). You may have to `change`/`unfold`/give extra hints.
Case splitting can be exponential and there's a cutoff. Best for small
problems — keep inputs minimal and break up large goals. As usual be careful
of costly defeq (instances, large powers, etc.).

## Implementation

Parses real expressions under one loose index binder and rebuilds canonical
`Seq` nodes (`UIdx → ℝ`), adding rules from `Grow.Rules` for each. Transforms
input formulas/polarities to the rule language of `Grow.Linear`. That file
implements propositional and LP reasoning; the variables in the LP are
log-magnitudes (plus auxiliary variables for exponent arithmetic).

There is a meta API (`Ultra.Grow.prove`, `Ultra.Grow.evalWith`) including
a way for a caller to hook in extra rules, e.g. for vector norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

set_option autoImplicit false

meta section

open Lean Meta

/-- Return fact proofs (without the Ev wrapper) about real expression `x`.
Called under a local instance `i : UIdx`, on opaque atoms once each (first
representative). More atoms can be generated parsing these facts, so beware
runaway growth. -/
public abbrev Hook := Expr → MetaM (Array Expr)

structure State where
  rules : Array Rule := #[]
  parsed : _root_.Std.HashMap Expr Expr := {}
  seen : _root_.Std.HashSet Expr := {}
  expanded : _root_.Std.HashSet (Expr × Expr) := {}
  lits : _root_.Std.HashMap Expr (Nat × Nat × Expr) := {}
  scalar : _root_.Std.HashMap Expr Bool := {}
  atoms : Array Expr := #[]
  budgets : Array Expr := #[mkConst ``Budget.base]
  edges : Array (Expr × Expr × Expr) := #[]

abbrev M := StateRefT State MetaM

def rule (n : Name) (args : Array Expr) (priority := 1) : M Unit := do
  let p := call n args
  let r := ⟨← inferType p, p, priority⟩
  modify fun s => { s with rules := s.rules.push r }

def learn (x : Expr) (facts : M Unit) : M Expr := do
  unless (← get).seen.contains x do
    modify fun s => { s with seen := s.seen.insert x }
    if (← get).seen.size > 400 then throwError "ugrow: too many expressions"
    rule ``sign #[x] 2
    rule ``support #[x] 3
    facts
  return x

def unary (f lem : Name) (x : Expr) : M Expr :=
  learn (call f #[x]) (rule lem #[x])

def binary (f lem : Name) (x y : Expr) : M Expr :=
  learn (call f #[x, y]) (rule lem #[x, y])

def wrap (x : Expr) : Expr :=
  mkLambda `i .default (mkConst ``UIdx) x

def sum (x y : Expr) : M Expr :=
  learn (call ``plus #[x, y]) do
    rule ``addRule #[x, y]
    rule ``addSigns #[x, y]

def lit (x : Expr) (n d : Nat) (p : Expr) : M Expr :=
  learn x do
    modify fun s => { s with lits := s.lits.insert x (n, d, p) }
    if n == 0 then rule ``litZero #[x, num d, p]
    else
      let args := #[x, num (n-1), num d, p]
      rule ``litPos args
      if n == d then rule ``litEq #[x, num n, p]
      else if n < d then rule ``litLt (args.push (mkConst ``rflTrue))
      else rule ``litGt #[x, num n, num d, p, mkConst ``rflTrue]

def numeral (n : Nat) : M Expr :=
  if n == 0 then lit (mkConst ``nil) 0 1 (mkConst ``nilLit)
  else if n == 1 then lit (mkConst ``one) 1 1 (mkConst ``oneLit)
  else lit (call ``nat #[num n]) n 1 (call ``natLit #[num n])

def decimalExpr (m : Nat) (b : Bool) (e : Nat) : M Expr :=
  let x := call ``decimal #[num m, toExpr b, num e]
  let args := #[num m, num e]
  if b then lit x m (10^e) (call ``decimalLit args)
  else lit x (m*10^e) 1 (call ``shiftLit args)

partial def scalar (x : Expr) : M Bool := do
  if let some b := (← get).scalar[x]? then return b
  let b ← do
    match_expr x with
    | plus a b => pure ((← scalar a) && (← scalar b))
    | times a b => pure ((← scalar a) && (← scalar b))
    | neg a => scalar a
    | inv a => scalar a
    | _ => pure ((← get).lits.contains x)
  modify fun s => { s with scalar := s.scalar.insert x b }
  return b

partial def expand (z x : Expr) : M Unit := do
  if (← get).expanded.contains (z, x) then return
  modify fun s => { s with expanded := s.expanded.insert (z, x) }
  checkSystem "ugrow exponent"
  match_expr x with
  | plus a b =>
    rule ``expandAdd #[z, a, b]
    expand z a
    expand z b
  | neg a =>
    rule ``expandNeg #[z, a]
    expand z a
  | times a b =>
    if ← scalar b then
      rule ``expandRight #[z, a, b]
      expand z a
      expand (call ``times #[z, a]) b
    else if ← scalar a then
      rule ``expandLeft #[z, a, b]
      expand z b
      expand (call ``times #[z, b]) a
  | inv a =>
    if ← scalar a then
      rule ``expandInv #[z, a]
      expand (call ``times #[z, x]) a
  | _ =>
    if let some (n, d, p) := (← get).lits[x]? then
      rule ``expandLit #[z, x, num n, num d, p]

def natPower (x : Expr) (n : Nat) : M Expr :=
  if n == 0 then numeral 1
  else
    let args := #[x, num n]
    learn (call ``pow args) do
      rule ``powRule (args.push (mkConst ``rflTrue))
      rule (if n % 2 == 0 then ``powEven else ``powOdd)
        (args.push (call ``rflNat #[num (n%2)]))

def realPower (x y : Expr) : M Expr :=
  learn (call ``power #[x, y]) do
    rule ``powerRule #[x, y]
    expand (call ``v #[x]) y

def find? (xs : Array Expr) (x : Expr) : M (Option Expr) :=
  if xs.contains x then pure (some x)
  else withImplicit <| xs.findM? fun y => isDefEqGuarded x y

def atom (e : Expr) : M Expr := do
  let x := wrap e
  if let some y ← find? (← get).atoms x then return y
  modify fun s => { s with atoms := s.atoms.push x }
  learn x (pure ())

def budget (x : Expr) : M Expr := do
  if let some y ← find? (← get).budgets x then return y
  modify fun s => { s with budgets := s.budgets.push x }
  return x

def betaHeads (e : Expr) : Expr := Id.run do
  let mut t := e.consumeMData
  for _ in [:64] do
    if !t.isHeadBetaTarget then break
    t := t.headBeta.consumeMData
  return t

partial def parse (e : Expr) : M Expr := do
  let e := betaHeads e
  if let some x := (← get).parsed[e]? then return x
  withIncRecDepth do
    let x ← process e
    modify fun s => { s with parsed := s.parsed.insert e x }
    unless e.hasLooseBVars do
      unless ← isDefEqGuarded x (wrap e) do
        throwError "ugrow: could not match instances in {e}"
      rule ``constRule #[x, e, call ``constRfl #[x]]
    return x
where
  process (e : Expr) : M Expr := do
    let inv := unary ``Grow.inv ``invRule
    let neg := unary ``Grow.neg ``negRule
    let abs := unary ``mag ``magRule
    let times := binary ``Grow.times ``mulRule
    let real := fun a : Expr => a.isConstOf ``Real
    match_expr e with
    | OfNat.ofNat _ n _ =>
      if let some n := n.rawNatLit? then return ← numeral n
    | OfScientific.ofScientific _ _ m b d =>
      if let (some m, some d) := (m.rawNatLit?, d.rawNatLit?) then
        if d ≤ 200 then
          if b.isConstOf ``Bool.true then return ← decimalExpr m true d
          if b.isConstOf ``Bool.false then return ← decimalExpr m false d
    | Inv.inv _ _ x => return ← inv (← parse x)
    | Neg.neg _ _ x => return ← neg (← parse x)
    | _root_.abs _ _ _ x => return ← abs (← parse x)
    | Norm.norm a _ x => if real a then return ← abs (← parse x)
    | Real.sqrt x => return ← unary ``root ``rootRule (← parse x)
    | HAdd.hAdd a b _ _ x y =>
      if real a && real b then return ← sum (← parse x) (← parse y)
    | HSub.hSub a b _ _ x y =>
      if real a && real b then return ← sum (← parse x) (← neg (← parse y))
    | HMul.hMul a b _ _ x y =>
      if real a && real b then return ← times (← parse x) (← parse y)
    | HDiv.hDiv a b _ _ x y =>
      if real a && real b then return ← times (← parse x) (← inv (← parse y))
    | HPow.hPow a b _ _ x y =>
      if real a then
        if real b then return ← realPower (← parse x) (← parse y)
        if b.isConstOf ``Nat then
          if let some n := y.nat? then return ← natPower (← parse x) n
    | _ => pure ()
    atom e

def operand (x : Expr) : M Expr := do
  let y ← parse (mkApp x (.bvar 0))
  unless ← isDefEqGuarded x y do
    throwError "ugrow could not reconcile instances in {x}"
  return y

def result (f : Expr) : M Expr := do
  return (← inferType f).bindingBody!

def evBin (a x y : Expr) (neg : Bool) (relation no : Name) : M Expr := do
  unless a.isConstOf ``Real do throwError "ugrow: expected comparison of reals"
  let x ← operand (wrap x)
  let y ← operand (wrap y)
  let p := call relation #[x, y]
  let f := if neg then call no #[x, y] else call ``copy #[p]
  let lt := fun x y => rule ``ltRule #[x, y] 2
  match_expr ← result f with
  | EL x y => rule ``leRule #[x, y]
  | ET x y => lt x y
  | EE x y => rule ``eqRule #[x, y]
  | EN x y =>
    rule ``neRule #[x, y] 2
    lt x y
    lt y x
  | _ => throwError "ugrow: bad comparison"
  return f

partial def transform (p : Expr) (neg : Bool) : M Expr := do
  checkSystem "ugrow"
  withIncRecDepth do
    let f ← process
    unless ← isDefEqGuarded (if neg then mkNot p else p) (← inferType f).bindingDomain! do
      throwError "ugrow: could not match instances in {p}"
    return f
where
  process : M Expr := do
    match_expr betaHeads p with
    | Not q =>
      let f ← transform q (!neg)
      if neg then return call ``notNot #[q, ← result f, f] else return f
    | And x y => combine x y ``andMap ``andNot
    | Or x y => combine x y ``orMap ``orNot
    | Bound x y => pair x y ``ofBound ``ofNotBound
    | StrictBound x y => transform (mkNot (call ``Bound #[y, x])) neg
    | Little x y => via ``littleTo #[x, y]
    | SameOrder x y =>
      transform (mkAnd (call ``Bound #[x, y]) (call ``Bound #[y, x])) neg
    | Budget.Bound b x y =>
      return call (if neg then ``ofNotBudget else ``ofBudget)
        #[← budget b, ← operand x, ← operand y]
    | Budget.StrictBound b x y => transform (mkNot (call ``Budget.Bound #[b, y, x])) neg
    | Budget.Little b x y =>
      return call (if neg then ``notLittleRule else ``littleRule)
        #[← budget b, ← operand x, ← operand y]
    | Budget.SameOrder b x y =>
      transform (mkAnd (call ``Budget.Bound #[b, x, y]) (call ``Budget.Bound #[b, y, x])) neg
    | Budget.ok b x => via ``okTo #[b, x]
    | Ev k =>
      match_expr betaHeads (mkApp k (.bvar 0)) with
      | Not q => via ``ev_not #[wrap q]
      | And x y => via ``ev_and #[wrap x, wrap y]
      | Or x y => via ``ev_or #[wrap x, wrap y]
      | LE.le a _ x y => evBin a x y neg ``EL ``notEL
      | LT.lt a _ x y => evBin a x y neg ``ET ``notET
      | GE.ge a _ x y => evBin a y x neg ``EL ``notEL
      | GT.gt a _ x y => evBin a y x neg ``ET ``notET
      | Eq a x y => evBin a x y neg ``EE ``notEE
      | Ne a x y => evBin a x y neg ``EN ``notEN
      | _ => throwError "ugrow: unsupported proposition {p}"
    | _ => via ``toEv #[p]
  combine (x y : Expr) (a b : Name) : M Expr := do
    let f ← transform x neg
    let g ← transform y neg
    return call (if neg then b else a) #[x, y, ← result f, ← result g, f, g]
  pair (x y : Expr) (a b : Name) : M Expr := do
    return call (if neg then b else a) #[← operand x, ← operand y]
  via (n : Name) (args : Array Expr) : M Expr := do
    let e := call n args
    let q := (← inferType e).appArg!
    let f ← transform q neg
    return call (if neg then ``viaNot else ``Grow.via) #[p, q, ← result f, e, f]

def input (h target : Expr) (neg : Bool) : M Unit := do
  let f ← transform target neg
  let r : Rule := ⟨← result f, mkApp f h, 0⟩
  modify fun s => { s with rules := s.rules.push r }

def tolOf (b : Expr) : Expr := call ``tol #[b]

def hyp (h : Expr) : M Unit := do
  let t ← instantiateMVars (← inferType h)
  unless ← isProp t do throwError "ugrow: expected a proof, not {h}"
  if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Budget then
    let x ← budget (t.getArg! 2)
    let y ← budget (t.getArg! 3)
    let f := call ``sub_tol #[x, y]
    unless ← isDefEqGuarded t (← inferType f).bindingDomain! do
      throwError "ugrow: expected inclusion of budgets"
    let e := (tolOf x, tolOf y, mkApp f h)
    modify fun s => { s with edges := s.edges.push e }
  else input h t false

def comparisons (s : State) : Compare := Id.run do
  let base := tolOf (mkConst ``Budget.base)
  let mut m : _root_.Std.HashMap (Expr × Expr) Expr := {}
  for b in s.budgets do
    m := m.insert (base, tolOf b) (call ``sub_base #[b])
  for (x, y, p) in s.edges do
    m := m.insert (x, y) p
  if !s.edges.isEmpty then
    let vs := s.budgets.map tolOf
    for y in vs do
      for x in vs do
        if let some p := m[(x, y)]? then
          for z in vs do
            if !m.contains (x, z) then
              if let some q := m[(y, z)]? then
                m := m.insert (x, z) (call ``sub_trans #[x, y, z, p, q])
  let map := m
  return fun x y =>
    if x == y then some (call ``Tolerance.sub_self #[x])
    else if x.isConstOf ``Tolerance.exact then some (call ``Tolerance.sub_exact #[y])
    else map[(x, y)]?

def forAtom (hook : Hook) (x : Expr) : MetaM (Array Expr) :=
  withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    let a := x.bindingBody!.instantiate1 i
    let mut ps ← hook a
    if a.isAppOfArity ``Norm.norm 3 then
      if let some p ← observing? (mkAppM ``norm_nonneg #[a.appArg!]) then
        ps := ps.push p
    ps.mapM fun p => do
      let p ← instantiateMVars p
      let t ← instantiateMVars (← inferType p)
      return call ``Ev.of_forall #[← mkLambdaFVars #[i] t, ← mkLambdaFVars #[i] p]

def hooks (hook : Hook) : M Unit := do
  let mut i := 0
  repeat
    let some x := (← get).atoms[i]? | break
    checkSystem "ugrow hook"
    for h in (← forAtom hook x) do hyp h
    i := i+1

/-- Core tactic. Caller passes well-typed, mvar-instantiated target and hypotheses. -/
public def prove (target : Expr) (hs : Array Expr) (hook : Hook := fun _ => pure #[]) :
    MetaM Expr := do
  unless ← isProp target do throwError "ugrow: expected a proposition"
  withLocalDeclD `hn (mkNot target) fun hn => withNewMCtxDepth do
    let (_, s) ← StateRefT'.run (m := MetaM) (s := ({} : State)) do
      unless target.isConstOf ``False do input hn target true
      for h in hs do hyp h
      hooks hook
    if s.budgets.size > 32 then throwError "ugrow: too many budgets"
    let p ← solve (comparisons s) s.rules
    return call ``Classical.byContradiction #[target, ← mkLambdaFVars #[hn] p]

open Elab Tactic

public def evalWith (hook : Hook) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `ugrow fun target _ => do
    let hyps ← hs.mapM fun stx => elabTerm stx none
    prove (← instantiateMVars target) (← hyps.mapM instantiateMVars) hook

/-- Growth-rate reasoning in Ultra with explicit hints. See module doc in Grow.lean. -/
scoped elab "ugrow" "[" hs:term,* "]" : tactic => evalWith (fun _ => pure #[]) hs.getElems

end

/-! ## Examples -/
section
open Ultra

variable (x y z : Hy ℝ)

/- Absorb a small error term, even under another product factor -/

example (b d e : Hy ℝ) (h : x ≲ b * (y+z)) (g : y+z ≲ d+x/(b*e)) (he : 1 ≺ e) :
    x ≲ b*d := by
  ugrow [h,g,he]

/- Signs and cancellation -/

example (h : Ev (0 ≤ y ∧ 0 < z)) (hx : x ≺₀ z) :
    y + z ≐ (z + x) + y ∧ Ev (0 < z + x) := by
  ugrow [h,hx]

/- Exact multiplicative comparisons -/

example (h : Ev (1 < x)) : Ev (x ^ ((y+1)/2) > x ^ (0.5*y)) := by
  ugrow [h]

/- Standard constants -/

example (c : ℝ) (hc : 0 < c) (h : x ≺ 1) : Ev (x < c) := by
  ugrow [hc,h]

/- Mixed budgets -/

example (a b : Budget) (hab : a ≤ b)
    (h : x ≲[a] y^2) (g : y ≺₀[b] z) : Real.sqrt x ≺₀[b] z := by
  ugrow [hab,h,g]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
