module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Rewriting eventually equal sequences

`evrw [h, ←h2]`, where `h : Ev (x = y)`, etc. No premises; no pattern variables.
Use `derive_ev MyPredicate` (optional) to generate & register a congruence
lemma, to avoid recursion into the implementation on each use.

Implementation: To rewrite, we abstract occurrences under pointwise lambdas
in the *displayed* type. Then we prove the resulting predicate respects
`Ev` equality. This uses the same engine as `derive_ev`, i.e. structural
recursion through the outer proposition until reaching registered lemmas
or atoms `Ev _`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW

public section
set_option autoImplicit false

universe u v

-- Lemmas used by the generated proof terms

theorem ev_congr {p q : ℋ Prop} (h : Ev (p = q)) : Ev p ↔ Ev q :=
  Ev.iff_iff.mp (h.mono fun eq => eq ▸ Iff.rfl)

theorem point_refl (α : ℋ (Sort u)) (x : ℋ α) : Ev (x = x) :=
  .all rfl

theorem point_symm (α : ℋ (Sort u)) (x y : ℋ α)
    (h : Ev (x = y)) : Ev (y = x) :=
  h.mono fun h => h.symm

theorem point_app (α : ℋ (Sort u)) (β : ℋ (Sort v))
    (f g : ℋ (α → β)) (x y : ℋ α)
    (h : Ev (f = g)) (h' : Ev (x = y)) : Ev (f x = g y) := by
  evt [h, h']
  rw [h, h']

end

meta section
set_option autoImplicit false

open Lean Meta

/-! ## Registry of congruence lemmas -/

initialize registry : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (p, c) => st.insert p (c :: (st.find? p).getD [])
  }

/-- Mark a congruence lemma for `evrw` to apply on a given predicate.
Conclusion `P ... ↔ P ...`; premises of form `Ev (x = y)`.
Useful if opaque or not defined purely compositionally, or if the
automatic structural descent would be expensive. See `derive_ev`. -/
scoped syntax (name := ev_congr_tag) &"ev_congr" : attr
attribute [macro ev_congr_tag] Attributes.qualified

initialize Attributes.register {
  name := ``ev_congr_tag
  descr := "congruence lemma for evrw"
  add := fun c _stx kind => do
    let some (lhs, _) := (← getConstInfo c).type.getForallBody.iff? |
      throwError "expected iff conclusion"
    let some p := lhs.getAppFn.constName? | throwError "expected head constant"
    registry.add (p, c) kind
}

def congrLemmas (p : Name) : CoreM (List Name) := do
  let builtins :=
    if p == ``Ev then [``ev_congr]
    else if p == ``And then [``and_congr]
    else if p == ``Or then [``or_congr]
    else if p == ``Iff then [``iff_congr]
    else if p == ``Exists then [``exists_congr]
    else []
  return ((registry.getState (← getEnv)).find? p).getD [] ++ builtins

/-! ## Eventual congruence through pointwise expressions -/

def cur := mkConst ``Cur

def current {α : Type} (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl `i .instImplicit cur k

def atI (f i : Expr) : Expr :=
  (mkApp f i).headBeta

def seqTy (x : Expr) : MetaM (Expr × Level) :=
  current fun i => do
    let t ← inferType (atI x i)
    return (← mkLambdaFVars #[i] t, ← getLevel t)

def curDot (t : Expr) : MetaM Bool := withReducible do
  if let .forallE _ d _ _ ← whnf t then return ← isDefEq d cur
  return false

structure Pair where
  x : Expr  -- sequence variable 1
  y : Expr  -- sequence variable 2
  h : Expr -- Ev (x = y)

def mkEvEq (x y : Expr) : MetaM Expr :=
  current fun i => do
    let e ← mkEq (atI x i) (atI y i)
    return mkApp (mkConst ``Ev) (← mkLambdaFVars #[i] e)

/-- Abstract `x i` throughout `s i`. -/
def abstractPoint (s x : Expr) : MetaM Expr :=
  current fun i => do
    let xi := atI x i
    let si ← Core.betaReduce (atI s i)
    let core ← withReducible <| kabstract si xi
    let t ← inferType xi
    mkLambdaFVars #[i] (mkLambda `x .default t core)

def quickEq (p q : Expr) : MetaM Bool :=
  if p == q then pure true else withReducible <| isDefEqGuarded p q

/-- Lift a context of eventual equalities of sequence variables
to an eventual equality of sequence expressions. -/
def closeEv (hs : List Pair) (s t : Expr) : MetaM Expr := do
  match hs with
  | [] =>
    unless ← quickEq s t do
      throwError "couldn't identify sequences pointwise:{indentExpr s}{indentExpr t}\n\
        Occurrences of the varying sequences should be visibly applied at the current index."
    let (α, u) ← seqTy s
    return mkApp2 (mkConst ``point_refl [u]) α s
  | h :: hs' =>
    if !s.hasAnyFVar (· == h.x.fvarId!) then
      return ← closeEv hs' s t
    if (← quickEq s h.x) && (← quickEq t h.y) then return h.h
    let f ← abstractPoint s h.x
    let g ← abstractPoint t h.y
    -- May not stay well typed, e.g. hidden dependencies
    check f
    check g
    let cfg ← closeEv hs' f g
    let (α, u) ← seqTy h.x
    let (β, v) ← seqTy s
    return mkAppN (mkConst ``point_app [u, v]) #[α, β, f, g, h.x, h.y, cfg, h.h]

/-! ## Recursive congruence obligations -/

-- Compare conclusions without unfolding predicate at head if possible.

def prepareCongr? (p q : Expr) (n : Name) :
    MetaM (Option (Expr × Array Expr)) := do
  observing? <| withReducible do
    let c ← mkConstWithFreshMVarLevels n
    let (xs, _, ty) ← forallMetaTelescope (← inferType c)
    unless ← isDefEq ty (mkIff p q) do failure
    return (c, xs)

/-- Constructor partially applied at the parameters; nondependent proposition fields only. -/
def structFields (ctor : ConstructorVal) (p : Expr) : MetaM (Expr × Array Expr) := do
  let ctor := mkConst ctor.name p.getAppFn.constLevels!
  let mut t ← instantiateForall (← inferType ctor) p.getAppArgs
  let mut fields := #[]
  while let .forallE _ d b _ := t do
    unless !b.hasLooseBVars && (← isProp d) do
      throwError "evrw: expected Prop structure without field dependencies"
    fields := fields.push d
    t := b
  return (mkAppN ctor p.getAppArgs, fields)

def structCongr (recur : Expr → Expr → MetaM Expr) (s : Name) (p q : Expr) : MetaM Expr := do
  let ind ← getConstInfoInduct s
  let [ctor] := ind.ctors | throwError "expected structure"
  if ind.numIndices != 0 then throwError "expected structure"
  let ctor ← getConstInfoCtor ctor
  let (pc, ps) ← structFields ctor p
  let (qc, qs) ← structFields ctor q
  let fields := ps.zip qs
  let proofs ← fields.mapM fun (a, b) => recur a b
  let pf ← withLocalDeclsD (fields.map fun (a, b) => (`h, fun _ => pure (mkIff a b))) fun hyps => do
    let side (src ctor : Expr) (op : Name) := withLocalDeclD `h src fun x => do
      let fs := fields.mapIdx fun i (a, b) =>
        mkApp4 (mkConst op) a b hyps[i]! (mkProj s i x)
      mkLambdaFVars #[x] (mkAppN ctor fs)
    let fwd ← side p qc ``Iff.mp
    let bak ← side q pc ``Iff.mpr
    mkLambdaFVars hyps (mkApp4 (mkConst ``Iff.intro) p q fwd bak)
  return mkAppN pf proofs

/-- Prove congruence obligations. Inputs have no expression metavariables. -/
partial def prove (hs : List Pair) (ty : Expr) : MetaM Expr := withIncRecDepth do
  let recIff := fun p q => prove hs (mkIff p q)
  let ty ← whnfCore ty
  -- Under binders of e.g. Exists congruence.
  if let .forallE n d b bi := ty then
    return ← withLocalDecl n bi d fun x => do
      mkLambdaFVars #[x] (← prove hs (b.instantiate1 x))
  -- At registered leaves
  if ty.isAppOfArity ``Ev 1 then
    let (s, t) ← current fun i => do
      let some (_, s, t) := (atI ty.appArg! i).eq? |
        throwError "evrw: expected Ev equality, got {ty}"
      return (← mkLambdaFVars #[i] s, ← mkLambdaFVars #[i] t)
    return ← closeEv hs s t
  let some (p, q) := ty.iff? |
    throwError "evrw: unexpected obligation {ty}"
  if ← quickEq p q then
    return mkApp (mkConst ``Iff.refl) p
  let p ← whnfCore p
  let q ← whnfCore q
  -- ∀ and →
  if let .forallE n d b bi := p then
    let .forallE n' d' b' bi' := q |
      throwError "evrw: expected matching binder: {q}"
    if ← quickEq d d' then
      let pf ← withLocalDecl n bi d fun x => do
        mkLambdaFVars #[x] (← recIff (b.instantiate1 x) (b'.instantiate1 x))
      return mkApp4 (mkConst ``forall_congr' [← getLevel d]) d
        (mkLambda n bi d b) (mkLambda n' bi' d' b') pf
    unless p.isArrow && q.isArrow && (← isProp d) do
      throwError "evrw: varying dependent domain: {d}"
    return mkApp6 (mkConst ``imp_congr) d b d' b' (← recIff d d') (← recIff b b')
  if let some name := p.getAppFn.constName? then
    -- Registered lemma or logical connective.
    for lem in ← congrLemmas name do
      if !(← getEnv).contains lem then continue
      let some (c, xs) ← prepareCongr? p q lem | continue
      let mut app := c
      for x in xs do
        let x ← instantiateMVars x
        if x.hasExprMVar then
          let target ← instantiateMVars (← inferType x)
          if target.hasExprMVar then throwError "evrw: unresolved subgoal {target}"
          unless ← isDefEq x (← prove hs target) do
            throwError "evrw: couldn't assign proof of {target}"
        app := mkApp app x
      return ← instantiateMVars app
    -- Structure.
    if q.isAppOf name && isStructure (← getEnv) name then
      return ← structCongr recIff name p q
  -- Unfold one layer.
  if let some p ← unfoldDefinition? p then
    if let some q ← unfoldDefinition? q then
      return ← recIff p q
  throwError "evrw: cannot descend to prove {ty}\nconsider registering an ev_congr lemma"

/-! ## Main engines -/

/-- Derive congruence for the proposition `p`, depending on varying sequence
free variables `xs`. -/
def derive (xs : Array Expr) (p : Expr) (theoremProof := false) : MetaM (Expr × Expr) :=
  withLocalDeclsD (xs.map fun x => (`y, fun _ => inferType x)) fun ys =>
    withLocalDeclsD ((xs.zip ys).map fun (x, y) => (`h, fun _ => mkEvEq x y)) fun hs => do
      let q := p.replaceFVars xs ys
      let pairs := ((xs.zip ys).zip hs).toList.map fun ((x, y), h) => Pair.mk x y h
      let pf ← if theoremProof then
        -- The type is public (if in public section), proof need not be.
        withoutExporting <| withFreshCache <| prove pairs (mkIff p q)
      else prove pairs (mkIff p q)
      return (← mkForallFVars (ys ++ hs) (mkIff p q), ← mkLambdaFVars (ys ++ hs) pf)

/-- Replace occurrences of `pat i` by `x i` in sequence arguments of
outer predicates (beta-reducing; keyed matching as in `rw`). -/
partial def outer (x pat p : Expr) : MetaM Expr := withIncRecDepth do
  let recur := outer x pat
  match p.consumeMData.headBeta with
  | .forallE n d b bi =>
      let d' ← if ← isProp d then recur d else pure d
      withLocalDecl n bi d fun v => do
        let b' ← recur (b.instantiate1 v)
        return .forallE n d' (b'.abstract #[v]) bi
  | .lam n d b bi =>
      withLocalDecl n bi d fun v => do
        mkLambdaFVars #[v] (← recur (b.instantiate1 v))
  | .letE _ _ v b _ => recur (b.instantiate1 v)
  | p =>
      let args ← p.getAppArgs.mapM fun a => do
        let ty ← inferType a
        if ← curDot ty then
          current fun i => do
            let core ← withReducible <| kabstract (← Core.betaReduce (atI a i))
              (← Core.betaReduce (atI pat i))
            if !core.hasLooseBVars then return a
            mkLambdaFVars #[i] (core.instantiate1 (atI x i))
        else if ty.getForallBody.isProp then recur a
        else pure a
      return mkAppN p.getAppFn args

/-- Rewrite a proposition and prove equality using one rule `h : Ev (lhs = rhs)`. -/
def rewrite (p h : Expr) (symm : Bool) : MetaM (Expr × Expr) := do
  let ht ← instantiateMVars (← inferType h)
  unless ht.isAppOfArity ``Ev 1 do
    throwError "evrw: expected Ev equality, got {ht}"
  let (lhs, rhs, h) ← current fun i => do
    let some (t, l, r) := (atI ht.appArg! i).eq? |
      throwError "evrw: expected Ev equality, got {ht}"
    let l ← mkLambdaFVars #[i] l
    let r ← mkLambdaFVars #[i] r
    if symm then
      let c := mkConst ``point_symm [← getLevel t]
      return (r, l, mkApp4 c (← mkLambdaFVars #[i] t) l r h)
    return (l, r, h)
  unless ← isProp p do throwError "evrw: expected proposition, got {p}"
  withLocalDeclD `x (← inferType lhs) fun x => do
    let abs ← outer x lhs p
    unless abs.hasAnyFVar (· == x.fvarId!) do
      throwError "evrw: no match for {lhs} in {p}"
    check abs
    let pf ← mkLambdaFVars #[x] (← derive #[x] abs).2
    let q ← Core.betaReduce (abs.replaceFVar x rhs)
    return (q, mkApp3 (mkConst ``propext) p q (mkApp3 pf lhs rhs h))

/-! ## Elaborators -/

open Elab Tactic

/--
Rewrite a proposition by eventual equalities. `evrw [h1, ←h2]`
or `evrw [h1, ←h2] at hyp`.

* Rules are `Ev (x = y)`; supply fully applied, no holes or premises.
* Matches as in `rw` inside `ℋ` arguments. Requires the outer predicate
  to respect eventual equality; descends automatically through definitions
  and Prop-structures; can register lemmas.
* No closing `rfl`, like `rewrite`. No expression metavariables.
-/
scoped elab "evrw " "[" rules:Parser.Tactic.rwRule,+ "]"
    where_:(group(" at " ident))? : tactic => do
  for rule in rules.getElems do
    withRef rule <| withMainContext do
      let symm := !rule.raw[0].isNone
      let h ← instantiateMVars (← elabTermEnsuringType rule.raw[1] none)
      let fvar? ← where_.mapM fun l => getFVarId l.raw[1]
      let goal ← getMainGoal
      let p ← instantiateMVars (← match fvar? with
        | some f => f.getType
        | none => goal.getType)
      if h.hasExprMVar || p.hasExprMVar then
        throwError "evrw: expression metavariables"
      let (q, pf) ← StableAttractors.EvRW.rewrite p h symm
      if let some f := fvar? then
        replaceMainGoal [(← goal.replaceLocalDecl f q pf).mvarId]
      else
        replaceMainGoal [← goal.replaceTargetEq q pf]

def register (pred : Name) : MetaM Unit := withLCtx {} #[] do
  let c ← getConstInfo pred
  let univs := c.levelParams.map Level.param
  let (type, value) ← forallTelescope c.type fun xs t => do
    unless t.isProp do throwError "expected predicate"
    let tys ← xs.mapM inferType
    let vary ← xs.filterM fun x => do
      if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then return false
      if tys.any (·.hasAnyFVar (· == x.fvarId!)) then return false
      curDot (← inferType x)
    if vary.isEmpty then throwError "no non-dependent sequence parameters"
    let (t, p) ← derive vary (mkAppN (mkConst pred univs) xs) (theoremProof := true)
    return (← mkForallFVars xs t, ← mkLambdaFVars xs p)
  let env ← getEnv
  let mut name := (env.mainModule ++ `_evRW).str pred.toString
  if env.header.isModule && !env.isExporting then
    name := mkPrivateName env name
  addDecl (.thmDecl {name, levelParams := c.levelParams, type, value := ← instantiateMVars value})
  registry.add (pred, name) .global

open Command

/-- Prove & register congruence lemmas for `evrw`. Example: `derive_ev Foo, Bar`. -/
scoped elab "derive_ev " ids:ident,+ : command => do
  withExporting (isExporting := (← getScope).isPublic) do
    liftTermElabM do
      for id in ids.getElems do
        withRef id do
          register (← realizeGlobalConstNoOverloadWithInfo id)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW
