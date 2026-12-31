module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Optimizer

open Lean Meta Elab

meta section

private def primitives : List Name := [
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.div, ``Nat.mod, ``Nat.gcd,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``Nat.decEq, ``Nat.decLe
]

/-- Reification of a declaration, generalized over the primitive operations, with
an equality proof at the original operations. -/
private structure Reified where
  raw : Expr        -- original expression (usually `.const`)
  type : Expr       -- type (closed)
  poly : Expr       -- reification (over free variables for primitive ops)
  spec : Expr       -- specialization (at original ops)
  proof : Expr      -- proof of spec = raw (modulo defeq)
  deriving Inhabited

private def refl (type e : Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``Eq.refl [← getLevel type]) type e

/-- Given a definition whose value is `body`, and its (already reified) dependencies,
reify the application of `fun deps => body` to the dependencies. -/
private def assemble (raw type body : Expr) (deps : Array Reified) : MetaM Reified := do
  let f ← withLocalDeclsD (deps.map fun d => (`x, fun _ => pure d.type)) fun xs => do
    let subst := Std.HashMap.ofArray <| (deps.map (·.raw)).zip xs
    mkLambdaFVars xs (body.replace fun e => subst[e]?)
  let poly := mkAppN f (deps.map (·.poly))
  let mut spec := f
  let mut back := f
  let mut ty ← mkArrowN (deps.map (·.type)) type
  let mut h ← refl ty f
  for d in deps do
    ty := ty.bindingBody!
    let cong := mkConst ``congr [← getLevel d.type, ← getLevel ty]
    h := mkApp8 cong d.type ty spec back d.spec d.raw h d.proof
    spec := mkApp spec d.spec
    back := mkApp back d.raw
  -- back = raw by one unfolding step. Its deps are no longer generalized.
  return { raw, type, poly, spec, proof := h }

-- Depending on instances in scope, `^` on naturals can go through a
-- structure with proof fields (which would break generalization).
-- Handle the closed operation itself as a dependency, defeq Nat.pow.
private def natPow (e : Expr) : Bool :=
  !e.hasLooseBVars && e.isAppOfArity ``HPow.hPow 4 &&
  (e.getAppArgs.extract 0 3).all (·.isConstOf ``Nat)

private partial def collectDeps (e : Expr) :
    StateRefT (Std.HashSet Expr × Array Expr) MetaM Expr := withIncRecDepth do
  if (← get).1.contains e then return e
  modify fun (s, a) => (s.insert e, a)
  if e.isConst || natPow e then
    modify fun (s, a) => (s, a.push e)
    return e
  e.traverseChildren collectDeps

private def depsOf (e : Expr) : MetaM (Array Expr) :=
  (·.2.2) <$> (collectDeps e).run ({}, #[])

-- Only process dependencies (transitively) using the primitives.
private partial def visit (e : Expr) :
    MonadCacheT Expr (Option Reified) MetaM (Option Reified) :=
  checkCache e fun _ => withIncRecDepth do
    if natPow e then
      return (← visit (mkConst ``Nat.pow)).map fun r => { r with raw := e }
    let info ← getConstInfo e.constName!
    let .defnInfo _ := info | return none
    let body := info.instantiateValueLevelParams! e.constLevels!
    let deps ← (← depsOf body).filterMapM visit
    if deps.isEmpty then return none
    some <$> assemble e (info.instantiateTypeLevelParams e.constLevels!) body deps

private def reify (raw type : Expr) (xs ps : Array Expr) : MetaM Reified :=
  MonadCacheT.run do
    -- Add a tiny redex at primitive heads; helps trigger the kernel
    -- defeq cache between the reification and its normal form.
    for x in xs, p in ps do
      let t ← inferType p
      let wrap := mkApp (mkConst ``id [← getLevel t]) t
      MonadCache.cache p (some ⟨p, t, mkApp wrap x, mkApp wrap p, ← refl t p⟩ : Option Reified)
    if let some r ← visit raw then return r
    return ⟨raw, type, raw, raw, ← refl type raw⟩

-- βδιζ-normalizer for the simple terms of interest here. In particular
-- memoize through recursors (there may be long left-associated && chains).
-- No need for full normalization (e.g., don't try eta or K).
private abbrev NormM := MonadCacheT (Bool × Expr) Expr MetaM

private partial def head (e : Expr) : NormM Expr :=
  checkCache (false, e) fun _ => withIncRecDepth do
    let args := e.getAppArgs
    match e.getAppFn with
    | .lam .. =>
      if args.isEmpty then return e
      head (e.getAppFn.beta args)
    | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) args)
    | .mdata _ b => head (mkAppN b args)
    | .proj _ i s =>
      let s ← head s
      let .const c _ := s.getAppFn | return e
      let .ctorInfo ctor ← getConstInfo c | return e
      let some m := s.getAppArgs[ctor.numParams + i]? | return e
      head (mkAppN m args)
    | .const n us =>
      let info ← getConstInfo n
      match info with
      | .defnInfo _ => head (mkAppN (info.instantiateValueLevelParams! us) args)
      | .recInfo r =>
        let some major := args[r.getMajorIdx]? | return e
        let m ← (← head major).toCtorIfLit
        let .const c _ := m.getAppFn | return e
        let some rule := r.rules.find? (·.ctor == c) | return e
        let ix := r.getMajorIdx
        let ctorArgs := m.getAppArgs
        let supplied := args.take (ix - r.numIndices) ++
          ctorArgs.extract (ctorArgs.size - rule.nfields) ++ args.extract (ix + 1)
        head (mkAppN (rule.rhs.instantiateLevelParams r.levelParams us) supplied)
      | _ => return e
    | _ => return e

private partial def norm (e : Expr) : NormM Expr :=
  checkCache (true, e) fun _ => withIncRecDepth do
    let e ← head e
    match e with
    | .lam n t b bi | .forallE n t b bi =>
      let t' ← norm t
      withLocalDecl n bi t fun x => do
        let b' ← norm (b.instantiate1 x)
        return (if e.isLambda then mkLambda else mkForall) n bi t' (b'.abstract #[x])
    | _ => e.traverseChildren norm

/-- Return (fast, proof that fast = raw). -/
private def optimize (raw type : Expr) (ps : Array Expr) : MetaM (Expr × Expr) :=
  withLocalDeclsD (ps.map fun p => (`op, fun _ => inferType p)) fun xs => do
    let r ← reify raw type xs ps
    let nf ← (norm r.poly).run
    let nf := ShareCommon.shareCommon' nf
    -- Prove equality while still generalized over primitives.
    let fastProg ← mkLambdaFVars xs nf
    let fast := mkAppN fastProg ps
    let srcProg ← mkLambdaFVars xs r.poly
    let progTy ← mkForallFVars xs type
    let pf ← refl progTy fastProg
    -- Specialize, then use that srcProg specializes back to raw.
    let u ← getLevel type
    let cong := mkConst ``congrArg [← getLevel progTy, u]
    let f := mkLambda `f .default progTy (mkAppN (.bvar 0) ps)
    let firstEq := mkApp6 cong progTy type fastProg srcProg f pf
    let proof := mkApp6 (mkConst ``Eq.trans [u]) type fast r.spec raw firstEq r.proof
    return ShareCommon.shareCommon' (fast, proof)

end

open Command

/-- Partial-evaluation optimization for kernel reduction. Generates a fast function
and an equality theorem. See module docs for usage and limitations. -/
syntax "fast_copy " ident " := " ident (" [" ident,* "]")? : command

elab_rules : command
  | `(fast_copy $dst := $src $[[$extra,*]]?) => do
    withExporting (isExporting := (← getScope).isPublic) do liftTermElabM do
      let (name, _) ← mkDeclName (← getCurrNamespace) {} dst.getId
      let (thm, _) ← mkDeclName (← getCurrNamespace) {} (dst.getId.appendAfter "_eq")
      let orig ← realizeGlobalConstNoOverloadWithInfo src
      let extra ← (extra.getD {}).getElems.mapM fun e => realizeGlobalConstNoOverloadWithInfo e
      let ps := (primitives ++ extra.toList).eraseDups
      for n in orig :: ps do
        unless (← getConstInfo n).levelParams.isEmpty do
          throwError "{n}: expected universe monomorphic constant"
      let type := (← getConstInfo orig).type
      let (fast, proof) ← optimize (mkConst orig) type (ps.toArray.map mkConst)
      addDecl (.defnDecl {
        name, levelParams := [], type, value := fast
        hints := .regular (getMaxHeight (← getEnv) fast + 1)
        safety := .safe })
      modifyEnv (addNoncomputable · name)
      addDecl (.thmDecl {
        name := thm, levelParams := []
        type := ← mkEq (mkConst name) (mkConst orig)
        value := proof })

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Optimizer
