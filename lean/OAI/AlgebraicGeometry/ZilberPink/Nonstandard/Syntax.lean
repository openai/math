module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Reification

/-!
# ★ and ☆

Elaborate a native expression in a bubble of native variables, and turn the
result into an internal expression.

Local variable references are discovered by scanning for identifiers; if of
a ★ type, the parse stage builds their dependency context, which provides the
variables. Also explicit external-term splices `⬡(external_term)` (parsed in
the outer scope). The variables used after elaboration determine the signature.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
public section

/-- A type of internal objects. -/
scoped syntax:max (name := stype) "★" term:max : term

/-- Internal term or formula. -/
scoped syntax:max (name := dslValue) "☆" term:max : term

/-- Splice an external term (producing an internal value) as a variable.
Only for use directly under ★ or ☆. -/
scoped syntax:max (name := dslSplice) "⬡" term:max : term

@[reducible, expose] def ascribed (α : Type _) (x : α) : α := x

end
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

@[expose] public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
namespace Reify

open Lean Meta

/-! Build a symbol from native data. -/
namespace Build

structure Pack where
  ar : Ar
  tup : Expr -- generic tuple
  nativeTupleTy : Expr
  xs : Array Atom

structure Spine where
  c : Cell
  tup : Expr
  nativeTy : Expr

def spine (w : Expr) : List Atom → Spine
  | [] => ⟨Cell.emp w, uu, mkConst ``Unit⟩
  | [a] => ⟨a.ty.tag, a.gen, a.ty.nat⟩
  | a::b::xs =>
    let r := spine w (b::xs)
    let p := ProdData.make w a.ty.tag a.gen r.c
    let native := app ``Sigma [p.lhs.u,p.v] #[
      a.ty.nat, lam a.nat a.ty.nat r.nativeTy]
    ⟨p.cell w, p.put w a.gen r.tup, native⟩

structure Support where
  seen : Std.HashSet FVarId := {}
  xs : Array Atom := #[]

abbrev AtomMap := Std.HashMap FVarId Atom

partial def collect (m : AtomMap) (e : Expr) : StateM Support Unit := do
  for id in (collectFVars {} e).fvarIds do
    if let some a := m[id]? then
      let g := a.gen.fvarId!
      unless (← get).seen.contains g do
        collect m a.ty.tag.box
        modify fun s => ⟨s.seen.insert g,s.xs.push a⟩

/-- Context of dependencies, using first-occurrence order (dependencies first). -/
def support (db : DB) (es : List Expr) : Pack :=
  let m : AtomMap := db.atoms.foldl (fun m a =>
      (m.insert a.gen.fvarId! a).insert a.nat.fvarId! a) {}
  let xs := ((es.forM (collect m)).run {}).2.xs
  let s := spine db.gw xs.toList
  ⟨Ar.make db.gw s.c, s.tup, s.nativeTy, xs⟩

def Pack.nativeFn (p : Pack) (e : Expr) : MetaM Expr := do
  let z := mkFVar (← mkFreshFVarId)
  let body := e.replaceFVars (p.xs.map (·.nat)) (projections z p.xs.size)
  return lam z p.nativeTupleTy body `args

def Pack.genericFn (p : Pack) (db : DB) (e : Expr) : MetaM Expr := do
  let z := mkFVar (← mkFreshFVarId)
  let body := e.replaceFVars (p.xs.map (·.gen)) (projections z p.xs.size)
  return p.ar.close db.gw z body

def realize (db : DB) (e : Expr) : Expr :=
  e.replaceFVars ((db.atoms.map (·.gen)).push db.gw) ((db.atoms.map (·.witness)).push db.world)

/-!
Inputs to the builders are fully elaborated; native forms typed in base
context extended with native variables. No bound atoms. Ambient MetaM
context is just the base one.
-/

def sort (db : DB) (u : Level) (e : Expr) : MetaM Cell := do
  let p := support db [e]
  let h ← synthInstance (mkConst ``Core.Fits [u])
  if p.xs.isEmpty then return Cell.simple db.gw u e h
  return SortCode.cell ⟨p.ar,u,← p.nativeFn e,h⟩ db.gw p.tup

def type (db : DB) (u : Level) (e : Expr) : MetaM Expr := do
  let c ← sort db u e
  return realize db (c.type db.gw)

def prop (db : DB) (e : Expr) : MetaM Expr := do
  let p := support db [e]
  return realize db (mkPred p.ar (← p.nativeFn e) db.gw p.tup)

def nonemptyTy (u : Level) (t : Expr) : Expr :=
  mkApp (mkConst ``Nonempty [u.succ]) t

def mkWitness (u : Level) (t x : Expr) : Expr :=
  app ``Nonempty.intro [u.succ] #[t,x]

/--
For issuing a term across the ☆ boundary, we need nonemptiness (pointwise).

* First try syntactically matching variable for this type.
* Closed case: use term itself and nonemptiness preservation.
* Else try global native inhabitance at the underlying sort symbol via TC.
-/
def inhabit (db : DB) (p : Pack) (t : Cell) (e : Expr) : MetaM Expr := do
  for a in p.xs do
    if a.ty.tag.box == t.box then
      return mkWitness t.u (t.type db.gw) a.gen
  match cellView? t.box with
  | some (_, .simple u α h) =>
    let ne ← if p.xs.isEmpty then pure (mkWitness u α e)
      else synthInstance (nonemptyTy u α)
    return app ``Core.simple_ne [u] #[α,h,ne,db.gw]
  | some (_, .sort s x) =>
    -- Scoped at a general native tuple. Try not to rely on FC unfolding
    -- the tuple by using the domain annotation from s.a.
    let dom := if s.a.isLambda then s.a.bindingDomain!
      else (s.d.cell std).type std
    let hn ← withLocalDeclD `z dom fun z => do
      let h ← synthInstance (nonemptyTy s.u (hbeta (mkApp s.a z)))
      mkLambdaFVars #[z] h
    return app ``Core.sort_ne [s.d.u,s.u] #[s.d.e,s.a,s.fit,hn,db.gw,x]
  | _ => throwError "Expected internal sort"

def value (db : DB) (e : Expr) (t : Cell) : MetaM Expr := do
  let p := support db [e,t.box]
  let f ← p.nativeFn e
  let ne ← p.genericFn db (← inhabit db p t e)
  if let some (_, .simple u α h) := cellView? t.box then
    return realize db <| app ``Core.function [p.ar.u,u]
      #[db.gw,p.ar.e,α,h,f,ne,p.tup]
  let o : OpCode := ⟨p.ar,t.u,← p.genericFn db t.box,f,ne⟩
  return realize db <| app ``ascribed [t.u] #[t.type db.gw,o.term db.gw p.tup]

end Build

namespace DSL

open Elab Term

structure Seed where
  name : Name
  witness : Expr

structure Found where
  seen : Std.HashSet Name := {}
  ids : Array Name := #[]
  splices : Array Seed := #[]

/--
Collect identifiers and extract splices using raw syntax (no macro expansion).
`⬡(...)` must be well-formed wherever it occurs in this syntax.
-/
partial def scan (stx : Syntax) : StateRefT Found TermElabM Syntax :=
  withIncRecDepth do
    match stx with
    | .node info k args =>
      if k == ``dslSplice then
        let name ← mkFreshUserName `y
        let witness ← elabTermAndSynthesize stx[1] none
        modify fun s => { s with splices := s.splices.push {name, witness} }
        return (mkIdentFrom stx name).raw
      return .node info k (← args.mapM scan)
    | .ident .. =>
      let n := stx.getId
      if !(← get).seen.contains n then
        modify fun s => { s with seen := s.seen.insert n, ids := s.ids.push n }
      return stx
    | _ => return stx

def findSeeds (f : Found) : TermElabM (Array Seed) := do
  let mut used : Std.HashSet Name := {}
  let mut seeds : Array Seed := #[]
  for id in f.ids do
    if let some (x,_) ← resolveLocalName id then
      if let .fvar v := x then
        let decl ← v.getDecl
        unless used.contains decl.userName do
          used := used.insert decl.userName
          if !decl.isImplementationDetail && (← peekType? decl.type).isSome then
            seeds := seeds.push ⟨decl.userName,x⟩
  (seeds ++ f.splices).mapM fun s => return { s with witness := ← instantiateMVars s.witness }

abbrev Names := Std.HashMap FVarId (List Name)

inductive Expect where
  | none
  | type (u : Level)
  | value (t : Ty)
  | prop

def Expect.type? : Expect → Option Expr
  | .none => Option.none
  | .type u => some (mkSort u.succ)
  | .value t => some t.nat
  | .prop => some (mkSort .zero)

/-- Read expression's local inputs and expected output. -/
def getInputs (w : Expr) (seeds : Array Seed) (isType : Bool) (expected? : Option Expr) :
    MetaM ((Names × Expect) × DB) := do
  -- Native universe metavariable for a ★ type
  let u ← if isType then mkFreshLevelMVar else pure Level.zero
  withNewMCtxDepth do
    let force ← seeds.foldrM (fun s m => do
      let key ← headTerm s.witness false
      return m.insert key s.witness) ({} : Std.HashMap Expr Expr)
    Parse.run w {force, certify := false} do
      let mut names : Names := {}
      for s in seeds do
        let t ← Parse.term s.witness
        let .fvar i := t.nat | throwError "Expected forced variable"
        names := names.insert i (names.getD i [] ++ [s.name])
      if isType then return (names,.type u)
      if let some expected := expected? then
        let t ← instantiateMVars expected
        if t.isProp then return (names, .prop)
        if !t.hasExprMVar then
          if let some b ← peekType? t then
            return (names,.value (← Parse.ty b))
      return (names,.none)

structure Bubble where
  lctx : LocalContext
  aliases : Array Expr
  values : Array Expr

def openBubble (db : DB) (names : Names) : MetaM Bubble := do
  let mut lctx ← getLCtx
  let mut aliases := #[]
  let mut values := #[]
  for a in db.atoms do
    let i := a.nat.fvarId!
    match names.getD i [] with
    | [] =>
      lctx := lctx.mkLocalDecl i (← mkFreshUserName `z) a.ty.nat
    | n :: ns =>
      if let .fvar j := a.witness then
        if (← j.getUserName) == n then
          -- Native avatar; references are uses of the original binder.
          Elab.pushInfoLeaf (.ofFVarAliasInfo { id := i, baseId := j, userName := n })
      lctx := lctx.mkLocalDecl i n a.ty.nat
      for m in ns do
        let j ← mkFreshFVarId
        lctx := lctx.mkLetDecl j m a.ty.nat a.nat
        aliases := aliases.push (.fvar j)
        values := values.push a.nat
  return {lctx, aliases, values}

def Bubble.zeta (b : Bubble) (e : Expr) : Expr :=
  if b.aliases.isEmpty then e else e.replaceFVars b.aliases b.values

inductive Mode where
  | type (u : Level)
  | prop
  | value (t : Cell)
  | inferred (α : Expr) (u : Level)

def resolveNative (b : Bubble) (expected : Expect) (inner : Syntax) :
    TermElabM (Expr × Mode) :=
  withLCtx' b.lctx <| withRef inner do
    let e ← instantiateMVars (← withSynthesize <| elabTermEnsuringType inner expected.type?)
    if e.hasExprMVar then
      throwError "Internal syntax: need fully elaborated native term; still has metavariables:{indentExpr e}"
    let mode ← match expected with
      | .type u => pure (Mode.type u)
      | .value t => pure (.value t.tag)
      | .prop => pure .prop
      | .none =>
        let t ← instantiateMVars (← inferType e)
        if t.hasExprMVar then
          throwError "Internal syntax: need fully elaborated native type:{indentExpr t}"
        if ← withNewMCtxDepth <| isDefEq t (mkSort .zero) then pure .prop
        else do
          let u ← getDecLevel t
          pure (.inferred (b.zeta t) u)
    return (b.zeta e,mode)

def elabStar (inner : Syntax) (isType : Bool) (expected? : Option Expr) :
    TermElabM Expr := do
  let w ← synthInstance worldTy
  let (inner,f) ← (scan inner).run {}
  let seeds ← findSeeds f
  let ((names,expected),db) ← getInputs (← instantiateMVars w) seeds isType expected?
  let (e,mode) ← resolveNative (← openBubble db names) expected inner
  match mode with
  | .type u => Build.type db (← normalizeLevel u) e
  | .prop => Build.prop db e
  | .value t => Build.value db e t
  | .inferred α u => Build.value db e (← Build.sort db u α)

@[term_elab stype] def elabType : TermElab :=
  fun stx => elabStar stx[1] true

@[term_elab dslValue] def elabValue : TermElab :=
  fun stx => elabStar stx[1] false

end DSL
end Reify
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
