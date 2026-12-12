module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Formulas
public import OAI.NumberTheory.EffectiveVojta.GenericModel
public meta import OAI.NumberTheory.EffectiveVojta.GenericModel

/-!
# Translation of transfer goals into first-order formulas
-/

open Lean Meta Elab Tactic
namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translate

meta section
open Shallow

/-- Context space `C : Type u` -/
private structure Space where
  u : Level
  C : Expr
deriving Inhabited

private def Space.sort (s : Space) : Expr :=
  mkApp (mkConst ``Fam [s.u]) s.C

private def Space.level (s : Space) : Level := mkLevelMax s.u 1

/-! ## Output

Given a list of active object variables, build
1) closed code for a formula/term, and
2) its meaning in the standard structure (the goal we leave for the user).
The latter has bound vars for the active object variables and an outermost
bound var for `c : C`.
-/

private structure Env extends Space where
  Γ : Expr
  size : Nat

private def Space.empty (s : Space) : Env :=
  ⟨s, mkApp (mkConst ``List.nil [s.level]) s.sort, 0⟩

private def Env.cons (e : Env) (A : Expr) : Env :=
  ⟨e.toSpace, mkApp3 (mkConst ``List.cons [e.level]) e.sort A e.Γ, e.size + 1⟩

private def Env.base (e : Env) (n : Name) : Expr :=
  mkApp2 (mkConst n [e.u]) e.C e.Γ

/-- Standardize a sort `A`. -/
private def Env.here (e : Env) (A : Expr) : Expr :=
  mkApp3 (mkConst ``Fam.ty [e.u]) e.C A (.bvar e.size)

private abbrev Output := Env → Expr × Expr

private def Env.varAux (e : Env) (i : Nat) : Expr × Expr :=
  match i with
  | 0 =>
    let A := e.Γ.appFn!.appArg!
    (A, mkApp3 (mkConst ``V.zero [e.u]) e.C e.Γ.appArg! A)
  | i+1 =>
    let B := e.Γ.appFn!.appArg!
    let tail := {e with Γ := e.Γ.appArg!, size := e.size - 1}
    let (A, v) := tail.varAux i
    (A, mkApp3 (tail.base ``V.succ) A B v)

private def Env.var (e : Env) (i : Nat) : Expr × Expr :=
  let (A, v) := e.varAux i
  (mkApp2 (e.base ``T.var) A v, .bvar i)

private def outFn (A t f : Expr) : Output := fun e =>
  (mkApp3 (e.base ``T.fn) A t f, mkApp f (.bvar e.size))

private def outApp (A B : Expr) (f x : Output) : Output := fun e =>
  let (g, g') := f e
  let (y, y') := x e
  (mkApp4 (e.base ``T.app) A B g y, mkApp g' y')

private def outTruth (t : Output) : Output := fun e =>
  let (x, x') := t e
  (mkApp (e.base ``F.truth) x, x')

private def outEq (A : Expr) (t u : Output) : Output := fun e =>
  let (x, x') := t e
  let (y, y') := u e
  (mkApp3 (e.base ``F.eq) A x y, mkApp3 (mkConst ``Eq [1]) (e.here A) x' y')

private def outBin (n op : Name) (p q : Output) : Output := fun e =>
  let (a, a') := p e
  let (b, b') := q e
  (mkApp2 (e.base n) a b, mkApp2 (mkConst op) a' b')

private def outImp (n : Name) (bi : BinderInfo) (p q : Output) : Output := fun e =>
  let (a, a') := p e
  let (b, b') := q e
  let rhs :=
    if b'.isConstOf ``False && bi.isExplicit then
      match a'.getAppFnArgs with
      | (``Eq, #[d, x, y]) => mkApp3 (mkConst ``Ne a'.getAppFn.constLevels!) d x y
      | _ => mkApp (mkConst ``Not) a'
    else .forallE n a' (b'.liftLooseBVars 0 1) bi
  (mkApp2 (e.base ``F.imp) a b, rhs)

private def outAll (n : Name) (bi : BinderInfo) (A : Expr) (p : Output) : Output := fun e =>
  let (a, a') := p (e.cons A)
  (mkApp2 (e.base ``F.all) A a, .forallE n (e.here A) a' bi)

private def outEx (n : Name) (A : Expr) (p : Output) : Output := fun e =>
  let (a, a') := p (e.cons A)
  (mkApp2 (e.base ``F.ex) A a,
   mkApp2 (mkConst ``Exists [1]) (e.here A) (.lam n (e.here A) a' .default))

/-! ## Parsing -/

private structure Config extends Space where
  M : Expr
  /-- Local context before parsing under object binders -/
  locals : LocalContext
  /-- Index cutoff for things fixed before `M` -/
  cut : Nat
  allowAtoms : Bool

private structure Atom where
  val : Expr
  sort : Expr
  name : Name
deriving Inhabited

private abbrev Parser := StateT (Array Atom) MetaM

private def Config.fixed (cfg : Config) (e : Expr) : MetaM Expr := do
  let some e ← Generic.trim? cfg.cut e
    | throwError "sort not fixed before model:{indentExpr e}"
  return e

/-- Require `m` defeq to our model. -/
private def Config.check (cfg : Config) (m : Expr) : MetaM Unit := do
  unless ← isDefEq m cfg.M do
    throwError "unexpected model:{indentExpr m}"

private def Config.sortOf (cfg : Config) (domain : Expr) : MetaM Expr := do
  let d ← whnf domain
  match d.getAppFn, d.getAppArgs with
  | .proj ``ManySortedModel 0 m, #[A] =>
    cfg.check m
    cfg.fixed A
  | _, _ => throwError "expected internal type, got:{indentExpr domain}"

/-- Normalize head of an object term. Disable ζδ here:
internal let variables become atoms rather than getting unfolded.
The user can selectively unfold first if needed. -/
private def termHead (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => {cfg with zetaDelta := false}) (whnf e)

private def addAtom (cfg : Config) (val : Expr) : Parser Output := do
  let val ← instantiateMVars val
  unless cfg.allowAtoms && !val.hasExprMVar &&
      !val.hasAnyFVar (fun i => !cfg.locals.contains i) do
    throwError "unsupported term:{indentExpr val}"
  let i ← match (← get).findIdx? (·.val == val) with
    | some i => pure i
    | none =>
      let i := (← get).size
      let name ← match val with
        | .fvar id => id.getUserName
        | _ => pure `arg
      let sort ← cfg.sortOf (← inferType val)
      modify (·.push ⟨val, sort, name⟩)
      pure i
  return fun e => e.var (e.size - 1 - i)

private def deeper (k : Parser Output) : Parser Output := fun st => withIncRecDepth (k st)

private partial def object (cfg : Config) (xs : List Expr) (o : Expr) : Parser Output :=
    deeper do
  let t ← termHead o
  if let some i := xs.idxOf? t then
    return fun e => e.var i
  match t.getAppFn, t.getAppArgs with
  | .proj ``ManySortedModel 1 m, #[A, tag, f] =>
    cfg.check m
    let some tag ← Generic.trim? cfg.cut tag | addAtom cfg t
    let some f ← Generic.trim? cfg.cut f | addAtom cfg t
    return outFn (← cfg.fixed A) tag f
  | .proj ``ManySortedModel 2 m, #[A, B, f, x] =>
    cfg.check m
    return outApp (← cfg.fixed A) (← cfg.fixed B)
      (← object cfg xs f) (← object cfg xs x)
  | _, _ => addAtom cfg t

private partial def formula (cfg : Config) (xs : List Expr) (p : Expr) : Parser Output :=
    deeper do
  let f ← whnf p
  if let .forallE n d b bi := f then
    if ← isProp d then
      let lhs ← formula cfg xs d
      return outImp n bi lhs
        (← withLocalDeclD n d fun x => formula cfg xs (b.instantiate1 x))
    let A ← cfg.sortOf d
    return outAll n bi A
      (← withLocalDeclD n d fun x => formula cfg (x :: xs) (b.instantiate1 x))
  if let .proj ``ManySortedModel 3 m := f.getAppFn then
    if let #[t] := f.getAppArgs then
      cfg.check m
      return outTruth (← object cfg xs t)
  match f.getAppFnArgs with
  | (``False, #[]) => return fun e => (e.base ``F.false, mkConst ``False)
  | (``True, #[]) => return fun e => (e.base ``F.true, mkConst ``True)
  | (``And, #[a, b]) => return outBin ``F.and ``And (← formula cfg xs a) (← formula cfg xs b)
  | (``Or, #[a, b]) => return outBin ``F.or ``Or (← formula cfg xs a) (← formula cfg xs b)
  | (``Iff, #[a, b]) => return outBin ``F.iff ``Iff (← formula cfg xs a) (← formula cfg xs b)
  | (``Eq, #[d, x, y]) =>
    return outEq (← cfg.sortOf d) (← object cfg xs x) (← object cfg xs y)
  | (``Exists, #[d, b]) =>
    let A ← cfg.sortOf d
    let n := if b.isLambda then b.bindingName! else `x
    return outEx n A (← withLocalDeclD n d fun x => formula cfg (x :: xs) (mkApp b x))
  | _ => throwError "unsupported formula:{indentExpr p}"

/-! ## Tactic -/

private structure Recipe extends Space where
  shallow : Expr
  standard : Expr
  args : Array Expr

private def recipe (g : Generic.Ground) (M p : Expr) (allowAtoms : Bool) : MetaM Recipe := do
  let d ← M.fvarId!.getDecl
  if d.isLet then
    throwError "expected free model variable"
  let some C ← Generic.trim? d.index g.C | throwError "late context"
  let cfg : Config := ⟨⟨g.u, C⟩, M, ← getLCtx, d.index, allowAtoms⟩
  let (base, atoms) ← (formula cfg [] p).run #[]
  let out := atoms.foldr (fun a => outAll a.name .default a.sort) base
  let (shallow, rhs) := out cfg.toSpace.empty
  let standard ← Core.betaReduce (.forallE `c C rhs .default)
  return ⟨cfg.toSpace, shallow, standard, atoms.map (·.val)⟩

/-- Reduce `Fam.ty` projections for standard goal readability. -/
private def clean (e : Expr) : MetaM Expr :=
  withTransparency .default <| Meta.transform e (pre := fun t => do
    let (``Fam.ty, #[_, a, c]) := t.getAppFnArgs | return .continue
    let some view ← project? a 1 | return .continue
    return .visit (mkApp view c).headBeta)

/-- In `at_generic`, create the proof subgoal already in the context
before the model. Indeed, for explicit finite theory extraction we
need a proof that is independent of the model and grant. -/
private def mkSubgoal (here : Option Generic.Point) (standard : Expr) (tag : Name) :
    MetaM Expr := do
  let build := do mkFreshExprSyntheticOpaqueMVar (← clean standard) tag
  let some h := here | build
  let cut := (← h.x.fvarId!.getDecl).index
  let lctx ← getLCtx
  let late := lctx.getFVarIds.reverse.filter fun i => (lctx.get! i).index >= cut
  withErasedFVars late build

private def run (mvar : MVarId) : MetaM MVarId := mvar.withContext do
  let type ← instantiateMVars (← mvar.getType)
  if type.hasExprMVar then throwError "transfer: metavariables in goal"
  let (here, r) ← withConfig (fun c => { c with transparency := .default, proj := .yesWithDelta }) do
    if let some (g, p) := Generic.Ground.match? type then
      return (none, ← withLocalDeclD `M g.models fun m => recipe g m (mkApp p m) false)
    else
      let h ← Generic.Point.find
      return (some h, ← recipe h.toGround h.x type true)
  let sub ← mkSubgoal here r.standard (← mvar.getTag)
  let all := mkApp3 (mkConst ``Shallow.transfer [r.u]) r.C r.shallow sub
  let proof := match here with
    | none => all
    | some h =>
      let p := mkApp2 (mkConst ``Shallow.pred [r.u]) r.C r.shallow
      mkAppN (h.claim p all) r.args
  unless ← mvar.checkedAssign proof do
    throwError "transfer: assignment failed"
  return sub.mvarId!

end

public meta section

/-- Reduce a first-order assertion about a many-sorted model to an assertion
in each standard context. The goal can give an event directly.

```
example : Event fun M : ManySortedModel C => ∀ x : M.R, x + 0 = x := by
  transfer
  intro c x
  exact add_zero x
```

Inside `at_generic M`, the tactic generalizes free internal objects.

```
example : Event fun M : ManySortedModel C => ∀ x : M.R, x + 0 = x := by
  at_generic M =>
  intro x
  transfer
  intro c x
  exact add_zero x
```

Terms may use `M.fn`, `M.app` and variables. Formulas may use equality,
`M.truth`, logical connectives and quantification over sorts `M.ty A`.
Fix sorts and symbols before introducing `M`. Arithmetic operations
unfold into this language. Express other operations within an `M.fn`.

Use `revert` to include hypotheses and control binder order. Free objects
are identified syntactically after weak head reduction, from left to right.
Local definitions remain free objects unless unfolded. An external function
of a bound variable cannot be generalized this way.

The standard subgoal is posed in the context preceding `M`. As with
`here%`, auxiliary lemmas may need to be proved outside that context.
The goal must have no unresolved metavariables. -/
elab &"transfer" : tactic => liftMetaTactic' run

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translate
