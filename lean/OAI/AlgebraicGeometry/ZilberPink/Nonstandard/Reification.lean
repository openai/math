module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Elaboration

/-!
# Reification

This is used both by the ★/☆ languages, and for transfer.
Read back a shallow-embedded expression into a derivation.

Specifically, the reifier keeps track of:
* the **generic** form of the expression: plain Lean term at generic world;
* a clean **native** form, definitionally equal on specializing to the standard world;
* recipe for an **internality certificate** over the context of atoms used.

External expressions of internal type become atoms, like `ring` uses atoms;
similarly for variables for quantifier-bound arguments. Atoms are assigned
new variables for generic and native forms.

Expressions are re-read structurally. Generic form means generalizing in
the semantic judgments: replacing world by a generic variable, replacing
discovered atoms by variables. In the process of parsing we check typing
constraints so this is sensible (e.g. a binder type may depend on terms
syntactically different but defeq, so might have missed that they need to
be abstracted as the same variable!). This is done before using any of
the native or generic forms.

The ★/☆ language can use a fast path skipping recording certificate information.
Internally shared representation for terms and derivations.
-/

@[expose] public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
namespace Reify

open Lean Meta

abbrev Cert := Nat

structure Ty where
  tag : Cell
  nat : Expr
  cert : Cert
  deriving Inhabited

/-- Expression for a proposition or term. -/
structure Payload where
  gen : Expr
  nat : Expr
  cert : Cert
  deriving Inhabited

structure Tm extends Payload where
  tag : Cell
  deriving Inhabited

structure Atom where
  ty : Ty
  witness : Expr
  gen : Expr
  nat : Expr
  bound : Bool
  deriving Inhabited

inductive Param where
  | closed (e : Expr)
  | bind (e : Expr)
  | ctxOK
  | proof (c : Cert)
  deriving Inhabited

inductive Recipe where
  | var (v : FVarId)
  | rule (lemmaName : Name) (levels : List Level) (args : Array Param)
  | quant (lemmaName : Name) (a : Atom) (p : Payload)
  deriving Inhabited

structure DB where
  world : Expr
  gw : Expr
  atoms : Array Atom := #[]
  recipes : Array Recipe := #[]
  deriving Inhabited

/-- Head-reduce a possible ★ type. -/
def peekType? (t : Expr) : MetaM (Option Expr) := do
  if t.isAppOfArity ``Core.Box.T 2 then return some t.appArg!
  match (← withTransparency .implicit <| whnf t).consumeMData with
  | .proj ``Core.Box 0 b => return some b
  | e => return if e.isAppOfArity ``Core.Box.T 2 then some e.appArg! else none

def expectType (t : Expr) : MetaM Expr := do
  let some b ← peekType? t | throwError "Expected a ★ type:{indentExpr t}"
  return b

/-- Reveal operation symbols and canonicalize head of atoms. -/
def headTerm (e : Expr) (zetaDelta : Bool) : MetaM Expr :=
  withConfig (fun _ => {zetaDelta}) do
    let t := (← withTransparency .implicit <| whnf e).consumeMData
    -- Mathlib abs: expose it for transfer of arithmetic, as max x (-x).
    if t.isAppOf `abs then
      if let some body ← unfoldDefinition? t then
        return (← withTransparency .implicit <| whnf body).consumeMData
    return t

namespace Parse

structure Config where
  certify : Bool := true
  zetaDelta : Bool := false
  /-- Also use defeq to merge free atoms. -/
  merge : Bool := false
  /-- Forced atoms for DSL elaboration, with preferred presentation. -/
  force : Std.HashMap Expr Expr := {}

structure Ctxt where
  cfg : Config
  bound : Array FVarId := #[]
  fresh : Expr

structure State where
  db : DB
  /-- Base context extended with gw then generic variables. -/
  glctx : LocalContext
  tyCache : Std.HashMap Expr Ty := {}
  tmCache : Std.HashMap Expr Tm := {}
  formCache : Std.HashMap Expr Payload := {}

abbrev M := ReaderT Ctxt (StateRefT State MetaM)

/--
All parser inputs are assumed well-typed and instantiated. Parser doesn't
solve metavariables. cfg.force pairs must also be instantiated well-typed and
defeq.
-/
def run {α : Type} (w : Expr) (cfg : Config) (m : M α) : MetaM (α × DB) :=
  withNewMCtxDepth <| withConfig (fun _ => {}) do
    let gw ← mkFreshFVarId
    let glctx := (← getLCtx).mkLocalDecl gw `w worldTy
    let (a,s) ← (m {cfg, fresh := .fvar (← mkFreshFVarId)}).run
      { db := { world := w, gw := .fvar gw }, glctx }
    return (a,s.db)

def certify : M Bool := return (← read).cfg.certify
def gw : M Expr := return (← get).db.gw

def inGeneric {α : Type} (x : MetaM α) : M α := do
  liftMetaM <| withLCtx (← get).glctx #[] x

def certifyBy (r : Recipe) : M Cert := do
  if !(← certify) then return 0
  modifyGet fun s =>
    (s.db.recipes.size,{ s with db.recipes := s.db.recipes.push r })

def rule (lemmaName : Name) (levels : List Level) (args : Array Param) : M Cert :=
  certifyBy (.rule lemmaName levels args)

def hasBound (e : Expr) : M Bool := do
  let xs := (← read).bound
  if xs.isEmpty then return false
  return e.hasAnyFVar xs.contains

def static (e : Expr) : M Unit := do
  if ← hasBound e then
    throwError "Internal expression depends non-internally on a binder:{indentExpr e}"

def checkWorld (w : Expr) : M Unit := do
  unless ← isDefEq (← get).db.world w do
    throwError "Wrong world in internal expression"

/-- Fallback when there are uses of the whole tuple. For example, abstraction
of proofs over a tuple argument can lead to occurrences passing it entire.
Supply the actual tuple in such occurrences. Keep the projection optimization
for occurrences that can be unpacked as usual.

`f` is in scope (`args` may also have native variables).
-/
def unpackWhole (z f : Expr) (args : Array Expr) : MetaM Expr := do
  -- Here args.size ≥ 2.
  let dom ← if let .lam _ d _ _ := f.consumeMData then pure d
    else do
      let .forallE _ d _ _ ← whnfD (← inferType f)
        | throwError "Unexpected tuple function type"
      pure d
  let tup ← mkTuple args.size dom #[]
  let body := hbeta (mkApp f z)
  let r := body.replace fun e =>
    if !e.hasFVar then some e else (leaf? z args.size e).bind (args[·]?)
  return r.replaceFVar z tup
where
  mkTuple : Nat → Expr → Array Expr → MetaM Expr
  | 0, _, _ => throwError "Empty tuple"
  | 1, _, xs => pure args[xs.size]!
  | n+2, t, xs => withIncRecDepth do
    let t := (← whnfD t).consumeMData
    unless t.isAppOfArity ``Sigma 2 do throwError "Unexpected tuple type"
    let α := t.appFn!.appArg!
    let β := t.appArg!
    let v ← withLocalDeclD `x α fun x =>
      mkTuple (n+1) (hbeta (mkApp β x)) (xs.push x)
    let vals := args.extract 0 xs.size
    return app ``Sigma.mk t.getAppFn.constLevels! #[
      α.replaceFVars xs vals,
      β.replaceFVars xs vals,
      args[xs.size]!, v]

def unpackNative (f : Expr) (args : Array Expr) : M Expr := do
  let some e := unpack? (← read).fresh f args
    | unpackWhole (← read).fresh f args
  return e

def getView (b : Expr) : MetaM (Expr × CellView) := do
  if let some v := cellView? b then return v
  if let some v := cellView? (← withTransparency .implicit <| whnf b).consumeMData then return v
  throwError "Not a recognized internal type code:{indentExpr b}"

def ensure (a b : Cell) : M Unit := do
  if a.box == b.box then return
  let w ← gw
  inGeneric do
    if ← withTransparency .implicit <| isDefEq a.box b.box then return
    unless ← isDefEq a.box b.box do
      throwError "Internal type mismatch (check that dependent term parameters match syntactically):{indentExpr (a.type w)}\nvs{indentExpr (b.type w)}"

def newAtom (ty : Ty) (witness : Expr) (bound := false) : M (Atom × Tm) := do
  let g ← mkFreshFVarId
  let a : Atom := {ty, witness, bound, gen := .fvar g, nat := .fvar (← mkFreshFVarId)}
  modify fun s => { s with
    db.atoms := s.db.atoms.push a
    glctx := s.glctx.mkLocalDecl g `x (ty.tag.type s.db.gw) }
  return (a,{tag := ty.tag, gen := a.gen, nat := a.nat, cert := ← certifyBy (.var g)})

def getFreeAlias? (e : Expr) : M (Option Tm) := do
  if (← read).cfg.merge then
    let t ← inferType e
    for a in (← get).db.atoms do
      if !a.bound &&
          (← withTransparency .implicit <| isDefEq (← inferType a.witness) t) &&
          (← withTransparency .implicit <| isDefEq a.witness e) then
        let cert ← certifyBy (.var a.gen.fvarId!)
        return some {cert, tag := a.ty.tag, gen := a.gen, nat := a.nat}
  return none

def num? (e : Expr) : M (Option Tm) := do
  if e.isAppOfArity ``Core.znum 2 then
    let z := e.appArg!
    if !z.hasFVar && !z.hasExprMVar then
      checkWorld e.appFn!.appArg!
      let w ← gw
      return some {
        gen := app ``Core.znum [] #[w,z]
        tag := Cell.simple w .zero (mkConst ``Int) (mkConst ``Core.fits0)
        nat := z
        cert := ← rule ``Core.znum_ok [] #[.ctxOK, .closed z] }
  if e.isAppOfArity ``Core.num 2 then
    let n := e.appArg!
    if !n.hasFVar && !n.hasExprMVar then
      checkWorld e.appFn!.appArg!
      let nat :=
        if let .lit (.natVal k) := n then mkNatLit k else n
      let w ← gw
      return some {
        gen := app ``Core.num [] #[w,n]
        tag := Cell.nat w
        nat
        cert := ← rule ``Core.num_ok [] #[.ctxOK, .closed n] }
  return none

structure Tuple where
  gen : Expr
  args : List Expr
  cert : Cert
  deriving Inhabited

mutual

/--
Decode an internal type, input its Box. Its representation in native form
is definitionally its generic form's `.T` at .std (substituting the native
variables); external input definitionally its generic form specialized back.
Similarly in `term`, where we also infer its generic internal type (tag).
-/
partial def ty (b : Expr) : M Ty := withIncRecDepth do
  if let some r := (← get).tyCache[b]? then return r
  let (w,v) ← getView b
  checkWorld w
  let r ← match v with
    | .simple u α h =>
      static α
      static h
      pure {
        tag := Cell.simple (← gw) u α h
        nat := α
        cert := ← rule ``Core.simple_ok [u] #[.closed α, .closed h] }
    | .sort s x =>
      static s.d.e
      static s.a
      static s.fit
      let t ← tuple x (s.d.cell (← gw))
      pure {
        tag := s.cell (← gw) t.gen
        nat := ← unpackNative s.a t.args.toArray
        cert := ← rule ``Core.sort_ok [s.d.u,s.u] #[
          .closed s.d.e, .closed s.a, .closed s.fit, .bind t.gen, .proof t.cert] }
    | _ => throwError "Not a ★ type"
  modify fun s => { s with tyCache := s.tyCache.insert b r }
  return r

partial def term (e : Expr) : M Tm := withIncRecDepth do
  let cfg := (← read).cfg
  let t ← headTerm e cfg.zetaDelta
  if let some r := (← get).tmCache[t]? then return r
  let r ← termCore cfg e t
  modify fun s => { s with tmCache := s.tmCache.insert t r }
  return r

partial def termCore (cfg : Config) (e t : Expr) : M Tm := do
    let forced := cfg.force[t]?
    if forced.isNone then
      if let some (w,o,x) := opView? t then
        checkWorld w
        static o.d.e
        static o.a
        static o.f
        static o.ne
        let ts ← tuple x (o.d.cell (← gw))
        let tag := o.result (← gw) ts.gen
        let cert ← if cfg.certify then do
          let y ← ty (o.result w x).box
          ensure y.tag tag
          rule ``Core.operation_ok [o.d.u,o.u] #[
            .ctxOK, .closed o.d.e, .closed o.a, .closed o.f, .closed o.ne,
            .bind ts.gen, .proof ts.cert, .proof y.cert]
        else pure 0
        return {tag, cert, gen := o.term (← gw) ts.gen, nat := ← unpackNative o.f ts.args.toArray}

      if let some r ← num? t then return r
    -- Remaining terms should be free atoms; bound variables are in cache.
    static t
    if let some r ← getFreeAlias? t then return r
    let y ← ty (← expectType (← instantiateMVars (← inferType t)))
    let witness :=
      forced.getD (if t.isFVar || e.isProj || (← hasBound e) then t else e)
    return (← newAtom y witness).2

/-- Right-associated tuple arguments, no emp tails. -/
partial def tuple (e : Expr) (tag : Cell) : M Tuple := withIncRecDepth do
  match (← inGeneric (getView tag.box)).2 with
  | .emp => return ⟨uu, [], ← rule ``Core.HasVal.unit [] #[]⟩
  | .pair p =>
      let pair? ← if let some v := unpair? (hbeta e) then pure (some v)
        else returnPair e
      let some (x,y) := pair? | throwError "Not a tuple:{indentExpr e}"
      let t ← term x
      ensure t.tag p.lhs
      let r ← tuple y (p.right t.gen)
      if r.args.isEmpty then throwError "Unexpected emp tail"
      let cert ← rule (if p.dep then ``Core.HasVal.depPair else ``Core.HasVal.pair)
        [p.lhs.u,p.v] #[.bind p.lhs.box, .bind p.rhs, .bind t.gen, .bind r.gen,
                         .proof t.cert, .proof r.cert]
      return ⟨p.put (← gw) t.gen r.gen, t.nat :: r.args, cert⟩
  | _ =>
      let t ← term e
      ensure t.tag tag
      return ⟨t.gen, [t.nat], t.cert⟩
where
  returnPair (x : Expr) : M (Option (Expr × Expr)) := do
    return unpair? (← withTransparency .implicit <| whnf x).consumeMData

end

def tyOf (d : Expr) : M Ty := do
  ty (← expectType d)

/-- Introduce the externally-typed bound variable in reifier. -/
def withBound {α : Type} (n : Name) (d : Expr) (k : Atom → M α) : M α := do
  let y ← tyOf d
  withLocalDeclD n d fun x => do
    let (a,t) ← newAtom y x true
    modify fun s => { s with tmCache := s.tmCache.insert x t }
    withReader (fun c => {c with bound := c.bound.push x.fvarId!}) (k a)

def mkQuant (all : Bool) (n : Name) (bi : BinderInfo)
    (a : Atom) (p : Payload) : M Payload := do
  let u := a.ty.tag.u
  let q (x t b : Expr) :=
    if all then mkForall n bi t (b.abstract #[x])
    else app ``Exists [u.succ] #[t, lam x t b n]
  return {
    gen := q a.gen (a.ty.tag.type (← gw)) p.gen
    nat := q a.nat a.ty.nat p.nat
    cert := ← certifyBy (.quant (if all then ``Core.HasForm.all else ``Core.HasForm.ex) a p) }

def mkEq (eq : Bool) (d s t : Expr) : M Payload := do
  let y ← tyOf d
  let s ← term s
  let t ← term t
  ensure s.tag y.tag
  ensure t.tag y.tag
  let f := app (if eq then ``Eq else ``Ne) [y.tag.u.succ]
  return {
    gen := f #[y.tag.type (← gw),s.gen,t.gen]
    nat := f #[y.nat,s.nat,t.nat]
    cert := ← rule (if eq then ``Core.HasForm.eq else ``Core.HasForm.ne) [y.tag.u]
      #[.bind y.tag.box, .bind s.gen, .bind t.gen, .proof s.cert, .proof t.cert] }

def mkBinary (lem : Name) (f : Expr → Expr → Expr) (p q : Payload) : M Payload := do
  return {
    gen := f p.gen q.gen
    nat := f p.nat q.nat
    cert := ← rule lem [] #[.bind p.gen, .bind q.gen, .proof p.cert, .proof q.cert] }

def mkTruth (truth : Bool) : M Payload := do
  let e := mkConst (if truth then ``True else ``False)
  return ⟨e, e, ← rule ``Core.HasForm.const [] #[.closed e]⟩

mutual

partial def form (e : Expr) : M Payload := withIncRecDepth do
  let t := hbeta e
  let t ← if t.isAppOf ``Not || t.isAppOf ``Ne then pure t
    else pure (← withTransparency .implicit <| whnf t).consumeMData
  if let some r := (← get).formCache[t]? then return r
  let r ← formCore t
  modify fun s => { s with formCache := s.formCache.insert t r }
  return r

partial def formCore (t : Expr) : M Payload := do
  if let some (w,d,p,x) := predView? t then
    checkWorld w
    static d.e
    static p
    let a ← tuple x (d.cell (← gw))
    return {
      gen := mkPred d p (← gw) a.gen
      nat := ← unpackNative p a.args.toArray
      cert := ← rule ``Core.predicate_ok [d.u]
        #[.closed d.e, .closed p, .bind a.gen, .proof a.cert] }
  if let .forallE n d body bi := t then
    if body.hasLooseBVars || !(← isProp d) then
      return ← withBound n d fun a => do
        mkQuant true n bi a (← form (body.instantiate1 a.witness))
    else
      return ← mkBinary ``Core.HasForm.imp (mkForall n bi) (← form d) (← form body)
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``Eq, #[d,s,t] => mkEq true d s t
  | some ``Ne, #[d,s,t] => mkEq false d s t
  | some ``And, #[p,q] => mkBinary ``Core.HasForm.and mkAnd (← form p) (← form q)
  | some ``Or, #[p,q] => mkBinary ``Core.HasForm.or mkOr (← form p) (← form q)
  | some ``Iff, #[p,q] => mkBinary ``Core.HasForm.iff (mkApp2 (mkConst ``Iff)) (← form p) (← form q)
  | some ``Not, #[p] =>
    let a ← form p
    return ⟨mkNot a.gen, mkNot a.nat,
      ← rule ``Core.HasForm.not [] #[.bind a.gen,.proof a.cert]⟩
  | some ``Nonempty, #[d] =>
    let y ← tyOf d
    let f := mkApp (mkConst ``Nonempty [y.tag.u.succ])
    return ⟨f (y.tag.type (← gw)), f y.nat,
      ← rule ``Core.HasForm.nonempty [y.tag.u] #[.bind y.tag.box, .proof y.cert]⟩
  | some ``Exists, #[d,p] =>
    let n := if p.isLambda then p.bindingName! else `x
    withBound n d fun a => do
      mkQuant false n .default a (← form (mkApp p a.witness))
  | some ``True, #[] => mkTruth true
  | some ``False, #[] => mkTruth false
  | some ``ExistsUnique, _ =>
    let some t' ← unfoldDefinition? t | throwError "Can't unfold ExistsUnique"
    form t'
  | _, _ => throwError "Not an internal formula:{indentExpr t}"

end

end Parse
end Reify
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
