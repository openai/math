module

public import OAI.Analysis.AsymptoticField.SequenceGrowth.Match
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Growth tactic engine

The tactic proves comparisons at a selected precision, given by a *loss cone*
(see `AsymptoticField.SequenceGrowth.TropicalComparison`). Each term has a "value" at this precision: a
nonnegative-real sequence. The values are treated as atoms by a tropical
inequality solver. Comparison statements provide order relations between
values (holding at almost all indices). Sometimes we only have statements
at a different precision: `LossCone.Refines` is used to get (partial)
information in the selected one. We also provide the algebraic relations
between values: e.g., the value of a product is the product of the values
(again, at almost all indices).

Algorithm:

* Normalize the assumptions + negated goal to a list of facts; choose
  precision (mode).
* Map facts to `Ev` statements about values, using a few rules for
  recognized comparison predicates and the change-of-precision lemmas.
* Saturation step. For each "node" (`c.val x`) occurring, add the relevant
  algebraic relations. These can introduce new nodes (e.g., for subterms).
  Some rules have side conditions: use a separate simple search (mostly for
  nonnegativity).
* All the resulting facts hold simultaneously at some index; discharge
  by the tropical solver `Trop.prove` treating the nodes as arbitrary unknowns.

Here we implement the shared part of the `growth` and `ctrop` tactics. They
just use different rules.
-/

open OAI.Analysis.AsymptoticField.Tropical

namespace OAI.Analysis.AsymptoticField

public meta section

namespace SequenceGrowth.GrowthTac

open Lean Meta

/-! ## Configuration -/

/-- Specifies a precision mode. Constant names can take a `Scale` binder. -/
structure Precision where
  mode : Name
  /-- Name of loss cone. -/
  cone : Name
  /-- Basic facts at this loss cone, for solving side conditions. -/
  facts : List Name := []
  /-- Proof this mode refines the next. -/
  refinesNext : Name := .anonymous

structure Bridge where
  predicate : Name
  mode : Name
  /-- Rule (kind `bridge`) translating to a `Below` literal
  (i.e. the predicate or its negation). -/
  lemmaName : Name

/-- Information for choosing rules. -/
structure Op where
  mode : Name
  head : Name
  /-- For the sequence tactic: syntactically constant in the sequence index. -/
  constant : Bool
  /-- For selected operations in the Colombeau tactic: the operation
  at the head of the last argument. -/
  inner : Name

/-- Configuration of the growth tactic. -/
structure Kit where
  /-- Chain of precisions, finest first. -/
  chain : Array Precision
  bridges : List Bridge
  defaultMode : Name
  /-- None for the sequence tactic; for the Colombeau tactic, the name
  of the function giving the representative sequence of a term. -/
  rep? : Option Name
  /-- Forward rules for ≤, <, =, ≠ inputs (in the sequence case, under
  `Ev`). Should produce a `Below` literal or `Ev` fact about values. -/
  leRule : Name
  ltRule : Name
  eqRules : List Name
  neRules : List Name
  /-- Node rules. We take the first successful match in each group. -/
  rules : Op → List (List Name)
  /-- Backward rules for nonnegativity indexed by head symbol. -/
  nnRules : Name → List Name
  /-- Transitivity to propagate nonnegativity using ≤ or < hypotheses.
  Forward rules. -/
  nnStepLe : Name
  nnStepLt : Name
  /-- Which operations to inspect one level further (Colombeau tactic). -/
  inspectArg : Name → Bool := fun _ => false
  /-- Use instances transparency for matching and deduplication. -/
  matchInstances : Bool := false

def atom (prop : Expr) : Expr :=
  if prop.isAppOf ``Not then prop.appArg! else prop

def Kit.bridge? (kit : Kit) (prop : Expr) : Option Bridge :=
  kit.bridges.find? (·.predicate == head (atom prop))

/-! ## Context and state -/

/-- A hint allows NN propagation along an order fact. -/
structure Hint where
  step : Step
  last : Expr

structure Context where
  kit : Kit
  mode : Name
  cone : Expr
  /-- Basic facts on the loss cone. -/
  basic : Array Fact
  hints : NameMap (List Hint) := {}

structure Node where
  /-- Value (`c.val x`). -/
  value : Expr
  op : Op

/--
Fact for the tropical solver.
The pattern uses loose bvars for the node values at the current index.
The proof is that this proposition (with actual node values substituted) holds almost everywhere.
-/
structure Terminal where
  pattern : Expr
  proof : Expr

structure State where
  sideCache : Std.HashMap Expr (Option Expr) := {}
  nodes : Array Node := #[]
  known : Std.HashMap Expr Nat := {}
  buckets : Std.HashMap (Name × Name) (List (Expr × Nat)) := {}
  facts : Array Terminal := #[]

abbrev M := ReaderT Context (StateRefT State MetaM)

/-! ## Setup -/

/-- Instantiate a cone or lemma, with optional `Scale` binder (only binder). -/
private def atScale (s : Expr) (n : Name) : MetaM Expr := do
  let e := mkConst n
  if (← inferType e).isForall then return mkApp e s
  return e

/-- Choose a mode, then make available all refinement facts to/from that mode. -/
def Kit.context (kit : Kit) (requested : Name) (negGoal : Array Fact) : MetaM Context := do
  let inferred? := negGoal.findSome? fun f => (kit.bridge? f.type).map (·.mode)
  let mode := if requested == `auto then inferred?.getD kit.defaultMode else requested
  trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search] "mode: {mode}"
  let before := (kit.chain.takeWhile (·.mode != mode)).reverse
  let some current := kit.chain[before.size]? | throwError "unknown growth mode {mode}"
  let s ← synthInstance (mkConst ``Scale)
  let cone ← atScale s current.cone
  let refl := mkApp (mkConst ``LossCone.Refines.refl) cone
  let trans := mkConst ``LossCone.Refines.trans
  let mut facts := (← current.facts.toArray.mapM (atScale s)).push refl

  let mut mid := cone
  let mut link := refl
  for p in before do
    let c ← atScale s p.cone
    link := mkApp5 trans c mid cone (← atScale s p.refinesNext) link
    facts := facts.push link
    mid := c
  mid := cone
  link := refl
  let mut prev := current
  for p in kit.chain.extract (before.size + 1) do
    let c ← atScale s p.cone
    link := mkApp5 trans cone mid c link (← atScale s prev.refinesNext)
    facts := facts.push link
    mid := c
    prev := p
  return { kit, mode, cone, basic := ← facts.mapM inferFact }

/-- For the sequence tactic we look under a `Holds` when processing exact
order facts. (Here `prop` is from `normalize` so the argument is a lambda.) -/
def Kit.local? (kit : Kit) (prop : Expr) : Option Expr :=
  if kit.rep?.isSome then some prop
  else if head prop == ``Holds && prop.appArg!.isLambda then
    some prop.appArg!.bindingBody!.consumeMData
  else none

def Context.step (ctx : Context) (lemmaName : Name) (kind : RuleKind) (target : Expr) :
    MetaM (Option Step) :=
  if ctx.kit.matchInstances then
    withReducibleAndInstances <| step? lemmaName kind ctx.cone target
  else
    step? lemmaName kind ctx.cone target

def Context.addHints (ctx : Context) (facts : Array Fact) : MetaM Context := do
  let mut hints : NameMap (List Hint) := {}
  for f in facts do
    let some p := ctx.kit.local? f.type | continue
    let lemmaName ← match head p with
      | ``LE.le => pure ctx.kit.nnStepLe
      | ``LT.lt => pure ctx.kit.nnStepLt
      | _ => continue
    if let some step ← ctx.step lemmaName .forward f.type then
      let key := head p.appArg!
      let rest := (hints.find? key).getD []
      hints := hints.insert key (⟨step, f.proof⟩ :: rest)
  return { ctx with hints }

/-! ## Applying rules -/

/-- When working on sequences, we allow instance transparency during
deduplication. In particular this helps identify the two ways of writing
pointwise Pi operations. -/
private def Context.same (ctx : Context) (a b : Expr) : MetaM Bool :=
  if ctx.kit.matchInstances || ctx.kit.rep?.isNone then isDefEqI a b else isDefEq a b

/-- Try to prove a side condition on the loss cone. -/
def Context.lookup? (ctx : Context) (goal : Expr) : MetaM (Option Expr) := do
  for f in ctx.basic do
    if head f.type == head goal && (← isDefEq f.type goal) then return some f.proof
  return none

private def exposeSide (g : Expr) : MetaM Expr := do
  let g := g.consumeMData
  if head g == ``Holds then
    withIndex fun i => do
      let p ← exposeProp (mkApp g.appArg! i)
      return holds (← mkLambdaFVars #[i] (← exposeArgs p))
  else
    exposeArgs g

/-- Side-condition solver. Besides facts about the loss cone, this does a
simple best-effort search for nonnegativity proofs, using structural
rules, then falling back to order facts as hints.
Failures are cached too (not complete for cyclic dependencies). -/
partial def side? (goal : Expr) : M (Option Expr) := withIncRecDepth do
  Core.checkSystem "growth"
  if let some hit := (← get).sideCache[goal]? then return hit
  let exposed ← exposeSide goal
  if let some hit := (← get).sideCache[exposed]? then return hit
  modify fun s => { s with sideCache := s.sideCache.insert exposed none }
  let proof? ← go (← read) exposed
  if proof?.isNone then
    trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search.rules]
      "side condition not solved: {exposed}"
  modify fun s => { s with sideCache := (s.sideCache.insert goal proof?).insert exposed proof? }
  return proof?
where
  go (ctx : Context) (p : Expr) : M (Option Expr) := do
    let some localProp := ctx.kit.local? p | return ← ctx.lookup? p
    if head localProp != ``LE.le then return ← ctx.lookup? p
    let key := head localProp.appArg!
    for rule in ctx.kit.nnRules key do
      let some step ← ctx.step rule .backward p | continue
      if let some f ← step.apply? side? then return some f.proof
    for hint in (ctx.hints.find? key).getD [] do
      unless ← ctx.same p hint.step.conclusion do continue
      if let some f ← hint.step.apply? side? (some hint.last) then return some f.proof
    return none

def tryRules? (rules : List Name) (kind : RuleKind) (target : Expr) (last? : Option Expr := none) :
    M (Option Fact) := do
  for rule in rules do
    let some step ← (← read).step rule kind target | continue
    if let some f ← step.apply? side? last? then return some f
  return none

/-! ## Collect nodes and terminal facts -/

/-- Expose the operation in a node. -/
def viewNode (ctx : Context) (value : Expr) : MetaM Node := do
  let u := value.appArg!
  let mk u h c inner := Node.mk (mkApp value.appFn! u) ⟨ctx.mode, h, c, inner⟩
  if let some rep := ctx.kit.rep? then
    if head u != rep then throwError "expected {rep} in value {value}"
    let x ← exposeOp u.appArg!
    if x.isApp && ctx.kit.inspectArg (head x) then
      let a ← exposeOp x.appArg!
      return mk (mkApp u.appFn! (mkApp x.appFn! a)) (head x) false (head a)
    return mk (mkApp u.appFn! x) (head x) false .anonymous
  else
    withIndex fun i => do
      let x ← exposeOp (mkApp u i)
      return mk (← mkLambdaFVars #[i] x) (head x) (!x.containsFVar i.fvarId!) .anonymous

def intern (raw : Expr) : M Nat := do
  if let some id := (← get).known[raw]? then return id
  let node ← viewNode (← read) raw
  let id ← internView node
  modify fun s => { s with known := (s.known.insert raw id).insert node.value id }
  return id
where
  internView (node : Node) : M Nat := do
    if let some id := (← get).known[node.value]? then return id
    let key := (node.op.head, node.op.inner)
    let bucket := (← get).buckets.getD key []
    for (e, id) in bucket do
      if ← (← read).same e node.value then return id
    let id := (← get).nodes.size
    if id ≥ 512 then throwError "growth: too many terms"
    trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search] "v_{id} := {node.value}"
    modify fun s => {
      s with
      nodes := s.nodes.push node
      buckets := s.buckets.insert key ((node.value, id) :: bucket)
    }
    return id

/--
Replace each occurrence `c.val u i` by a loose bvar for the corresponding node.
Applied to bodies of lambdas in `Ev` facts; all dependencies on the index
must be through such terms (not nested below any binders).
-/
private partial def abstractNodes (e : Expr) : M Expr := withIncRecDepth do
  Core.checkSystem "growth"
  if !e.hasLooseBVars then return e
  let e := e.consumeMData
  if e.isAppOfArity ``LossCone.val 6 && e.appArg!.consumeMData == .bvar 0 &&
      !e.appFn!.hasLooseBVars then
    return .bvar (← intern e.appFn!)
  if let .app f a := e then
    return mkApp (← abstractNodes f) (← abstractNodes a)
  throwError "invalid growth rule: expected dependence on index only through values"

def add (f : Fact) : M Unit := do
  let type := f.type.consumeMData
  unless type.isAppOfArity ``Holds 1 && type.appArg!.isLambda do
    throwError "expected Ev fact, got {type}"
  let pattern ← abstractNodes type.appArg!.bindingBody!
  modify fun s => { s with facts := s.facts.push ⟨pattern, f.proof⟩ }

def lambda (body : Expr) : Expr :=
  mkLambda `i .default (mkConst ``Nat) body

/-- Ordinary real fact sent unchanged to the tropical solver. -/
def addReal (f : Fact) : M Unit := do
  let proof := mkApp2 (mkConst ``holds_of_all) (lambda f.type) (lambda f.proof)
  modify fun s => { s with facts := s.facts.push ⟨f.type, proof⟩ }

/-! ## Process input and saturate -/

/-- Rewrite along a bridge lemma in either polarity. -/
def cross (f iffProof : Fact) : Fact := Id.run do
  let p := atom f.type
  let q := iffProof.type.consumeMData.appArg!.consumeMData
  if head f.type != ``Not then
    return ⟨q, mkApp4 (mkConst ``Iff.mp) p q iffProof.proof f.proof⟩
  let proof := mkApp4 (mkConst ``bridge_not) p q iffProof.proof f.proof
  if head q == ``Not then
    return ⟨q.appArg!, mkApp2 (mkConst ``of_not_not) q.appArg! proof⟩
  return ⟨mkNot q, proof⟩

/-- Convert to a `Below` literal, or directly to a terminal fact. -/
def convert? (f : Fact) : M (Option Fact) := do
  let kit := (← read).kit
  if let some b := kit.bridge? f.type then
    let lemma? ← tryRules? [b.lemmaName] .bridge (atom f.type)
    return lemma?.map (cross f)
  let some prop := kit.local? f.type | return none
  let rules := match head prop with
    | ``LE.le => [kit.leRule]
    | ``LT.lt => [kit.ltRule]
    | ``Eq => kit.eqRules
    | ``Not => if head (atom prop) == ``Eq then kit.neRules else []
    | _ => []
  tryRules? rules .forward f.type (some f.proof)

/-- Transport information to the current mode. -/
def transport? (f : Fact) : M (Option Fact) := do
  let t := f.type.consumeMData
  if head t == ``Holds then return some f
  let rules := if head t == ``Not then
      [``LossCone.export_lt, ``LossCone.export_lt_weak]
    else [``LossCone.export_le]
  tryRules? rules .forward t (some f.proof)

def process (f : Fact) : M Unit := do
  let some f ← convert? f | trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search]
    "ignored input: {f.type}"
  let some t ← transport? f | trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search]
    "no transport for {f.type}"
  add t

def processNode (node : Node) : M Unit := do
  -- Nonnegativity of the value.
  let lemmaExpr := mkConst ``LossCone.holds_nonneg node.value.getAppFn.constLevels!
  add (← inferFact (mkAppN lemmaExpr node.value.getAppArgs))
  -- Supported operations.
  for group in (← read).kit.rules node.op do
    if let some f ← tryRules? group .node node.value then add f

def saturate (facts realFacts : Array Fact) : M Unit := do
  for f in facts do process f
  for f in realFacts do addReal f
  let mut i := 0
  repeat
    Core.checkSystem "growth"
    let some node := (← get).nodes[i]? | break
    processNode node
    i := i + 1

def real (f : Fact) : MetaM Bool := do
  let p := atom f.type
  if [``LE.le, ``LT.lt, ``Eq].contains (head p) then
    isDefEq (p.getArg! 0) (mkConst ``Real)
  else return false

/-! ## Closing the proof -/

structure Bundle where
  /-- Conjunction of terminal fact patterns. -/
  pattern : Expr
  /-- With actual values substituted; loose bvar is the index. -/
  body : Expr
  proof : Expr
  /-- Project a conjunction proof into individual facts;
  append to the accumulating array. -/
  unpack : Expr → Array Expr → Array Expr

def Bundle.leaf (t : Terminal) (values : Array Expr) : Bundle :=
  ⟨t.pattern, t.pattern.instantiate values, t.proof, fun h out => out.push h⟩

def Bundle.join (a b : Bundle) : Bundle where
  unpack h out := b.unpack (.proj ``And 1 h) (a.unpack (.proj ``And 0 h) out)
  pattern := mkAnd a.pattern b.pattern
  body := mkAnd a.body b.body
  proof := mkApp4 (mkConst ``holds_pair) (lambda a.body) (lambda b.body) a.proof b.proof

/-- Package into one (balanced) conjunction. -/
def bundle? (facts : Array Terminal) (values : Array Expr) : Option Bundle :=
  go facts.size 0 facts.size
where
  go : Nat → Nat → Nat → Option Bundle
    | 0, _, _ => none
    | fuel+1, i, j =>
      if i+1 == j then
        facts[i]?.map fun t => Bundle.leaf t values
      else
        let k := (i + j) / 2
        do return (← go fuel i k).join (← go fuel k j)

/--
We have a proof of one `Ev` fact (the bundle) with the actual values.
Call the tropical solver to prove pointwise impossibility of the pattern
even with arbitrary values in place of these. -/
def close (s : State) : MetaM Expr := do
  let values := s.nodes.map fun node => mkApp node.value (.bvar 0)
  let some bundle := bundle? s.facts values | throwError "no facts"
  let decls := (Array.range values.size).map fun i =>
    ((`v).appendIndexAfter i, fun _ => pure (mkConst ``Real))
  let lemmaExpr ← withLocalDeclsD decls fun xs => do
    let p := bundle.pattern.instantiate xs
    trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search]
      "sending facts to trop:{indentExpr p}"
    let body ← withLocalDeclD `h p fun h => do
      let pf ← Trop.prove (mkConst ``False) (bundle.unpack h #[])
      mkLambdaFVars #[h] pf
    mkLambdaFVars xs body
  return mkApp3 (mkConst ``finish) (lambda bundle.body) bundle.proof
    (lambda (mkAppN lemmaExpr values))

private def refute (kit : Kit) (mode : Name) (hypotheses : Array Fact) (neg : Fact) :
    MetaM Expr := do
  let negGoal ← normalize neg
  let ctx ← kit.context mode negGoal
  let mut facts := #[]
  let mut realFacts := #[]
  for f in (← hypotheses.flatMapM normalize) ++ negGoal do
    if ← real f then
      realFacts := realFacts.push f
    else
      facts := facts.push f
  let ctx ← ctx.addHints facts
  let (_, s) ← (saturate facts realFacts ctx).run {}
  close s

/-- Prove a comparison. The `hypotheses` arguments are proofs of input
facts. Arguments should be free of metavariables. -/
def Kit.prove (kit : Kit) (goal : Expr) (hypotheses : Array Expr)
    (mode : Name := `auto) : MetaM Expr := withNewMCtxDepth do
  let goal ← checkProp goal
  let hypotheses ← hypotheses.mapM fun h => do
    let h ← ground h
    return Fact.mk (← checkProp (← inferType h)) h
  let neg := mkNot goal
  let pf ← withReducible <| withLocalDeclD `h neg fun h => do
    mkLambdaFVars #[h] (← refute kit mode hypotheses ⟨neg, h⟩)
  unless ← processPostponed false do
    throwError "unsolved universe constraints"
  return mkApp2 (mkConst ``Classical.byContradiction) goal (← ground pf)
where
  ground e := do
    let e ← instantiateMVars e
    if e.hasMVar then throwError "growth: unexpected metavariables in{indentExpr e}"
    return e
  checkProp p := do
    let p ← ground p
    unless ← isProp p do throwError "not a proposition:{indentExpr p}"
    return p

open Elab Tactic

syntax growthArgs := (" (" &"mode" " := " ident ")")? (" [" term,* "]")?

def Kit.tactic (kit : Kit) (name : Name) (args : TSyntax ``growthArgs) : TacticM Unit :=
  closeMainGoalUsing name fun goal _ => do
    let `(growthArgs| $[(mode := $m)]? $[[$facts,*]]?) := args | throwUnsupportedSyntax
    let mode := (m.map (·.getId.eraseMacroScopes)).getD `auto
    let hs ← ((facts.map (·.getElems)).getD #[]).mapM fun stx => elabTerm stx none
    kit.prove goal hs mode

end SequenceGrowth.GrowthTac

end

end OAI.Analysis.AsymptoticField
