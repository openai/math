module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Elim

/-!
# The splash tactic
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Lean Meta

namespace BSD.Modular.Switch.Solver

structure ParseCtx extends G where
  K : Expr
  atoms : Array Expr

structure State where
  db : DB := {}
  cache : Std.HashMap Expr Fraction := {}

/-- May short-circuit with proof of False. -/
abbrev M := ReaderT ParseCtx (StateT State (ExceptT Expr MetaM))

def add (r : Row) : M Unit := do
  match ← DB.ingest (← read).toG (← get).db [r] with
  | .inl e => throwThe Expr e
  | .inr db => modify fun s => {s with db}

def proveNonzero (p : P) (e : Expr) : M Expr := do
  let db := (← get).db
  let g := (← read).toG
  if let some n := db.lookup g p then
    if n.nz then return (n.cast g e).pf
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "request denominator: {p.toBriefString}"
  let pf ← liftM (m := MetaM) do
    withLocalDeclD `zero (Cert.prop g false e) fun h => do
      let proof ← DB.solve g db [⟨⟨false,e,h⟩,p⟩]
      return g.app ``Scene.non #[e,← mkLambdaFVars #[h] proof]
  add ⟨⟨true,e,pf⟩,p⟩
  return pf

def atom? (atoms : Array Expr) (e : Expr) : MetaM (Option Nat) := do
  if let some i := atoms.findIdx? (· == e) then return some i
  atoms.findIdxM? fun a =>
    if sameHead e.getAppFn' a.getAppFn' then withReducible (isDefEq e a)
    else pure false
where
  sameHead
    | .const n _, .const m _ => n == m
    | x,y => x == y

def step (e : Expr) : MetaM Expr := do
  let t ← withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  if t != e then return t
  if let some p ← reduceProj? e.getAppFn then return mkAppN p e.getAppArgs
  if let some x := e.getAppFn.fvarId? then
    if let some v := (← x.getDecl).value? then return mkAppN v e.getAppArgs
  if let some t ← unfoldDefinition? e then return t
  whnfCore e

def boolDefEqCheck (x y : Expr) : MetaM Unit := do
  unless ← isDefEq x y do throwError "splash: mismatch {x} vs {y}"

/-- Ensure reification respected instances. -/
def finish (e : Expr) (f : Fr) (g : G) (cancel : Bool := false) : MetaM Fraction := do
  let t ← inferType f.pf
  let x := t.getArg! 1
  boolDefEqCheck e x
  let h := Fraction.mk f e
  if cancel then h.cancel g else return h

def numeral (e : Expr) : MetaM Nat :=
  match (e.consumeMData.rawNatLit? <|> e.consumeMData.nat?) with
  | some n => pure n
  | none => throwError "splash: expected nat literal, got {e}"

def deeper {α : Type} (x : M α) : M α :=
  fun ctx s => ExceptT.mk (withIncRecDepth ((x ctx s).run))

partial def parse (e : Expr) : M Fraction := do
  let e := e.consumeMData
  if let some f := (← get).cache[e]? then return f
  boolDefEqCheck (← inferType e) (← read).K
  let f ← deeper (go e)
  modify fun s => { s with cache := s.cache.insert e f }
  return f
where
  go (e : Expr) : M Fraction := do
    let g := (← read).toG
    if let some i ← atom? (← read).atoms e then return ⟨Fr.x g i,e⟩
    if e.isAppOfArity ``OfNat.ofNat 3 then
      finish e (.nat g (← numeral (e.getArg! 1)) false) g
    else if e.isAppOfArity ``Zero.zero 2 then finish e (.nat g 0 false) g
    else if e.isAppOfArity ``One.one 2 then finish e (.nat g 1 false) g
    else if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
      finish e (.nat g (← numeral e.appArg!) true) g
    else if e.isAppOfArity ``Neg.neg 3 then
      finish e ((← parse e.appArg!).neg g) g
    else if e.isAppOfArity ``Inv.inv 3 then
      let f ← parse e.appArg!
      finish e (f.inv g (← proveNonzero f.p f.a)) g
    else if e.isAppOfArity ``HPow.hPow 6 || e.isAppOfArity ``Pow.pow 5 then
      let n ← numeral e.appArg!
      if n > 8192 then throwError "splash: large exponent {n}"
      finish e (← (← parse e.appFn!.appArg!).pow g n) g
    else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 then
      let f ← parse e.appFn!.appArg!
      let h ← parse e.appArg!
      finish e (← f.add g h false) g true
    else if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4 then
      let f ← parse e.appFn!.appArg!
      let h ← parse e.appArg!
      finish e (← f.add g h true) g true
    else if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 then
      let f ← parse e.appFn!.appArg!
      let h ← parse e.appArg!
      finish e (← f.mul g h) g true
    else if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Div.div 4 then
      let f ← parse e.appFn!.appArg!
      let h ← parse e.appArg!
      finish e (← f.div g h (← proveNonzero h.p h.a)) g true
    else
      let t ← step e
      if t == e then throwError "splash: cannot parse {e}"
      let f ← parse t
      return { f with x := e }

partial def enter (neg : Bool) (type pf : Expr) : M Unit := deeper do
  let t ← whnf type
  if let some (_,x,y) := t.eq? then
    let g := (← read).toG
    let f ← parse x
    let h ← parse y
    let r ← f.add g h true
    let proof := g.app (if neg then ``Scene.qUnequal else ``Scene.qEqual)
      #[x,y,r.a,r.b,r.pf,pf]
    return ← add ⟨⟨neg,r.a,proof⟩,r.p⟩
  if t.isConstOf ``False then
    if neg then return
    else throwThe Expr pf
  if t.isConstOf ``True then
    if neg then throwThe Expr (mkApp pf (mkConst ``True.intro))
    else return
  if neg then
    if let some (a,b) := t.app2? ``Or then
      let u := mkApp (.proj ``Iff 0 (mkApp2 (mkConst ``not_or) a b)) pf
      enter true a (.proj ``And 0 u)
      return ← enter true b (.proj ``And 1 u)
    if let some (a,b) := t.arrow? then
      if ← isProp a then
        let u := mkApp (.proj ``Iff 0 (mkApp2 (mkConst ``Classical.not_imp) a b)) pf
        enter false a (.proj ``And 0 u)
        return ← enter true b (.proj ``And 1 u)
  else
    if let some (a,b) := t.app2? ``And then
      enter false a (.proj ``And 0 pf)
      return ← enter false b (.proj ``And 1 pf)
    if let some (a,b) := t.arrow? then
      if (← isProp a) && (← whnf b).isConstOf ``False then return ← enter true a pf
  throwError "splash: cannot process {type}"

def proof (ctx : ParseCtx) (facts : Array Expr) (target : Expr) : MetaM Expr := do
  withLocalDeclD `hn (mkNot target) fun hn => do
    let run : M Unit := do
      for h in facts do
        let t ← instantiateMVars (← inferType h)
        unless ← isProp t do throwError "splash: expected proof, got {h}"
        enter false t h
      enter true target hn
    let pf ← match ← (run ctx {}).run with
      | .ok (_,s) => DB.solve ctx.toG s.db []
      | .error pf => pure pf
    return mkApp2 (mkConst ``Classical.byContradiction) target (← mkLambdaFVars #[hn] pf)

open Elab.Tactic

def fixed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "splash: unresolved metavariable in {e}"
  return e

def term (s : Term) : TacticM Expr := do fixed (← elabTerm s none)

def mkCtx (xs : Array Expr) : MetaM ParseCtx := do
  let some x := xs[0]? | throwError "splash: need at least one atom"
  let K ← fixed (← inferType x)
  for a in xs do boolDefEqCheck (← inferType a) K
  let atoms := xs.reverse
  let slots ← mkListLit K atoms.toList
  let scene ← fixed (← mkAppM ``Scene.mk #[K,slots])
  let some u := scene.getAppFn.constLevels!.head? | throwError "splash: unexpected scene"
  return { u, s := scene, K, atoms }

def mkMark (xs : Array Expr) (k t h : Expr) (cs hs : Array Expr) : MetaM ParseCtx := do
  let ctx ← mkCtx (xs.push t ++ cs)
  let s := ctx.s
  let mut i := 0
  let mut pf ← mkAppM ``Scene.const0 #[s,k]
  for q in hs.reverse do
    pf ← mkAppM ``Scene.constStep #[s,k,lit i,pf,q]
    i := i+1
  let proof ← fixed (← mkAppM ``Scene.mark #[s,k,lit i,pf,h])
  return { ctx with mark? := some { k, idx := i, proof } }

/-- A tactic for relatively small systems of polynomial equations
and inequations over a field of characteristic zero, with optional
transcendental slot. Provide the atoms in elimination order; e.g.

* `splash [x,y] using [ha,hb]`.
* `splash [x] marking (k,t,ht) [c := hc,d := hd] using [ha]`.
  Here k : Subfield K, ht : Transcendental k t, hc : c ∈ k, hd : d ∈ k.
  Elimination order x t c d.

Goal can be equality, disequality, disjunction, False.
Expressions with + - * ^(nat literal) / ⁻¹, naturals as constants.
Barring early contradictions, denominators must be provably nonzero
from preceding constraints.
-/
syntax (name := splashTac) &"splash " "[" term,* "]"
  (&" marking " "(" term ", " term ", " term ")" " [" (term " := " term),* "]")?
  (" using " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| splash [$xs,*] $[marking ($k,$t,$h) [$[$cs := $hs],*]]? $[using [$fs,*]]?) =>
  closeMainGoalUsing `splash fun target _ => do
    let target ← fixed target
    unless ← isProp target do throwError "splash: expected a proposition"
    let as ← xs.getElems.mapM term
    let ctx ← match k,t,h,cs,hs with
      | some k,some t,some h,some cs,some hs =>
        liftM (mkMark as (← term k) (← term t) (← term h)
          (← cs.mapM term) (← hs.mapM term))
      | _,_,_,_,_ => liftM (mkCtx as)
    let facts ← (fs.map (·.getElems) |>.getD #[]).mapM term
    let pf ← proof ctx facts target
    let cost ← Heat.check pf
    trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.splash] "estimated cost {repr cost}"
    return pf

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
