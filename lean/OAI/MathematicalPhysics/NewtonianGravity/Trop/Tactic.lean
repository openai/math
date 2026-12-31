module

public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Rules

/-!
# The `trop` tactic

Arithmetic with orders of growth, including gauge comparisons
`x ≼⟦g⟧ y` (`open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge`). Also useful for "ordinary"
monomial inequalities. See tactic docstring.

Files in this directory:

* `Gauge`: the math definitions (convex subrings of ordered fields)
* `Search`: SAT + LP, proofs of LP infeasibility from dual certificates
* `Rules`: encoding of arithmetic in the above
* `Tactic` (this file): frontend for users and other tactics;
  extension rules; translation of the input facts

This is proof-producing search. SAT and LP solving and input recognition
are untrusted; all deductions go through the kernel.
-/

/-!
## Translating `trop` problems for the solver

We use a queue to visit:

* **terms**: arithmetic expressions. Allocate one node (sign, LP variable)
  per subexpression.
* **props**: expressions in Prop, *with polarity*. Allocate a SAT variable
  each time we need the positive (or negative) direction. When such an
  atom is true, we require the corresponding proposition's consequences.
* **gauges**: give the solver a total preorder on the finite set of gauges
  seen in the problem (variables for the pairwise comparisons).

Extension rules can generate extra facts during this process.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Trop

/-! ## Logic glue -/

namespace Glue

variable (p q : Prop)

lemma ofNotNot (h : ¬¬p) : p := not_not.mp h

lemma negAnd (h : ¬ (p ∧ q)) : ¬p ∨ ¬q :=
  (em p).elim (fun hp => .inr (fun hq => h ⟨hp,hq⟩)) .inl

lemma negOr (h : ¬ (p ∨ q)) : ¬p ∧ ¬q :=
  ⟨fun hp => h (.inl hp), fun hq => h (.inr hq)⟩

lemma posImp (h : p → q) : ¬p ∨ q := (em p).symm.imp_right h

lemma negImp (h : ¬ (p → q)) : p ∧ ¬q := Classical.not_imp.mp h

lemma posIff (h : p ↔ q) : (¬p ∨ q) ∧ (p ∨ ¬q) :=
  ⟨posImp p q h.mp, (posImp q p h.mpr).symm⟩

lemma negIff (h : ¬ (p ↔ q)) : (¬p ∨ ¬q) ∧ (p ∨ q) := by
  constructor
  · exact negAnd _ _ fun ⟨hp,hq⟩ => h ⟨fun _ => hq, fun _ => hp⟩
  · by_cases hp : p
    · exact .inl hp
    · exact .inr (by_contradiction fun hq => h (iff_of_false hp hq))

open scoped Gauge

variable {K : Ground}

@[expose] def ltAtom (x y : K) : Prop := x < y
@[expose] def ltGauge (g : Gauge K) (x y : K) : Prop := x ≺⟦g⟧ y

lemma diseq (x y : K) (h : x ≠ y) : ltAtom x y ∨ ltAtom y x :=
  lt_or_gt_of_ne h

lemma nzLeft (x : K) (h : 0 ≠ x) : Rules.NZ x := h.symm

lemma notLe (x y : K) (h : ¬ x ≤ y) : y < x := not_le.mp h

lemma notLt (x y : K) (h : ¬ x < y) : y ≤ x := not_lt.mp h

lemma notGaugeLt (g : Gauge K) (x y : K) (h : ¬ x ≺⟦g⟧ y) : y ≼⟦g⟧ x :=
  Gauge.not_lt.mp h

lemma notEqv (g : Gauge K) (x y : K) (h : ¬ x ≍⟦g⟧ y) :
    ltGauge g y x ∨ ltGauge g x y :=
  negAnd _ _ h

@[expose] def finer (g g' : Gauge K) : Prop := g ≤ g'

lemma refl (g : Gauge K) : finer g g := le_rfl

lemma bot (g : Gauge K) : finer ⊥ g := bot_le

lemma total (g g' : Gauge K) : finer g g' ∨ finer g' g := g.compare g'

lemma trans (g g' g'' : Gauge K) : finer g g' → finer g' g'' → finer g g'' := le_trans

lemma selfEq (x : K) : x = x := Eq.refl x

end Glue

meta section

open Lean Meta

structure InputFact where
  prop : Expr
  proof : Expr

structure Hooks where
  /-- For each arithmetic term. -/
  term : Expr → MetaM (Array InputFact) := fun _ => return #[]
  /-- For each ordered pair of gauges. -/
  gauges : Expr → Expr → MetaM (Array InputFact) := fun _ _ => return #[]
  /-- For an unrecognized proposition. -/
  other : Expr → MetaM (Array InputFact) := fun _ => return #[]

namespace Encode

open Rules

/-! ## Syntax matching -/

/-- Simple head reduction; no unfolding definitions or local context. -/
partial def head (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  match e.getAppFn with
  | .lam .. => if e.isApp then head e.headBeta else e
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | _ => if e.isAppOfArity ``id 2 then head e.appArg! else e

-- Similar idea to Lean.Meta.Canonicalizer: hash explicit arguments
-- (to accommodate e.g. differences in paths through instance diamonds).
-- We only consult syntactic binder information.
private abbrev Keys := Std.HashMap Expr UInt64

private partial def key (env : Environment) (e : Expr) : StateM Keys UInt64 := do
  if let some h := (← get)[e]? then return h
  let e' := head e
  let h ← match e' with
    | .app .. =>
      let f := e'.getAppFn
      let mut type := (f.constName?.bind (env.find? ·) |>.map (·.type)).getD (.sort .zero)
      let mut h ← key env f
      for a in e'.getAppArgs do
        if let .forallE _ _ b bi := type then
          type := b
          if !bi.isExplicit then continue
        h := mixHash h (← key env a)
      pure h
    | .const n _ => pure (hash n)
    | .lam _ _ b _ => pure (mixHash 1 (← key env b))
    | .forallE _ d b _ => pure (mixHash (← key env d) (← key env b))
    | .proj _ i b => pure (mixHash (hash i) (← key env b))
    | _ => pure (hash e')
  modify (·.insert e h)
  return h

/-! ## Queue and parser state -/

private inductive Job
  | term (x : Node)
  | prop (p : Expr) (positive : Bool) (lit : Lit)
  | gauges (g g' : Expr)
  deriving Inhabited

private structure Ctx where
  field : Expr
  k : GroundExpr
  hooks : Hooks

private structure Data where
  b : Builder := {}
  jobs : Array Job := #[]
  keys : Keys := {}
  canon : Std.HashMap UInt64 (List Expr) := {}
  terms : Std.HashMap Expr Node := {}
  props : Std.HashMap (Expr × Bool) Lit := {}
  pairs : Std.HashMap (Expr × Expr) Lit := {}
  nodes : Array Node := #[]
  gauges : List Expr := []
  two? : Option Node := none
  unknown : Array (Expr × Bool × Lit) := #[]

private abbrev M := ReaderT Ctx (StateT Data MetaM)

private def canon (e : Expr) : M Expr := do
  let e := head e
  let env ← getEnv
  let h ← modifyGet fun s =>
    let (h, keys) := key env e s.keys
    (h, { s with keys })
  let es := (← get).canon.getD h []
  for e' in es do
    if e == e' || (← withReducibleAndInstances (isDefEq e e')) then return e'
  modify fun s => { s with canon := s.canon.insert h (e :: es) }
  return e

private def build {α} (x : Build α) : M α :=
  modifyGet fun s => let (a,b) := x s.b; (a, { s with b })

private def term (e : Expr) : M Node := do
  let e ← canon e
  if let some x := (← get).terms[e]? then return x
  let two := e.nat? == some 2
  if two then
    if let some x := (← get).two? then return x
  let x ← build (fresh (← read).k e (← get).nodes.size)
  modify fun s => { s with
    jobs := s.jobs.push (.term x)
    nodes := s.nodes.push x
    terms := s.terms.insert e x
    two? := if two then some x else s.two? }
  return x

private def getTwo : M Node := do
  if let some two := (← get).two? then return two
  let x ← term (← mkNumeral (← read).field 2)
  if (← get).two?.isNone then throwError "trop: could not recognize internal numeral"
  return x

private def prop (p : Expr) (pos : Bool := true) : M Lit := do
  let p ← canon p
  if let some i := (← get).props[(p,pos)]? then return i
  let i ← build (atom (if pos then p else mkNot p))
  if let some j := (← get).props[(p,!pos)]? then
    let (u,v) := if pos then (i,j) else (j,i)
    build (((assumeLit v).atLit u).deny)
  modify fun s => { s with jobs := s.jobs.push (.prop p pos i), props := s.props.insert (p,pos) i }
  return i

private def assertFacts (facts : Array InputFact) : M Unit := do
  for f in facts do build ((pureSrc f.proof).give (← prop f.prop))

private def addPair (g g' : Expr) : M Unit := do
  let i ← build (atom (mkApp2 ((← read).k.mkApp ``Glue.finer) g g'))
  modify fun s =>
    { s with pairs := s.pairs.insert (g,g') i, jobs := s.jobs.push (.gauges g g') }

private def gauge (g : Expr) : M Expr := do
  let g ← canon g
  let gs := (← get).gauges
  unless gs.contains g do
    if gs.length >= 12 then throwError "trop: too many gauges"
    addPair g g
    for g' in gs do
      addPair g g'
      addPair g' g
    modify fun s => { s with gauges := g :: gs }
  return g

/-! ## Terms -/

private def isField (type : Expr) : M Bool := do
  let field := (← read).field
  if field == type then return true
  withReducibleAndInstances (isDefEq type field)

private def nat? (e : Expr) : Option Nat :=
  let e := head e
  e.rawNatLit? <|> e.nat?

-- Restricted rational evaluator, for exponents in a Gauge.Scale.
-- Only designed for small literals and short expressions.
private partial def rational? (e : Expr) (fuel : Nat := 10) : MetaM (Option Rat) := do
  if fuel == 0 then return none
  let e := head e
  if let some n := e.nat? then return some n
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    if let some n := nat? (e.getArg! 2) then
      if let some k := nat? e.appArg! then
        if k ≤ 128 then
          for (name, neg) in [(``Bool.true,true), (``Bool.false,false)] do
            if (head (e.getArg! 3)).isConstOf name then return some (Rat.ofScientific n neg k)
    return none
  if e.isAppOfArity ``Neg.neg 3 then
    return (← rational? e.appArg! (fuel-1)).map (-·)
  let rat := mkConst ``Rat
  let binops : List (Name × (Rat → Rat → Rat)) :=
    [(``HAdd.hAdd,(·+·)), (``HSub.hSub,(·-·)), (``HMul.hMul,(·*·)), (``HDiv.hDiv,(·/·))]
  for (name, op) in binops do
    if e.isAppOfArity name 6 then
      return ← withReducible do
        unless (← isDefEq (e.getArg! 0) rat) && (← isDefEq (e.getArg! 1) rat) do return none
        let some a ← rational? (e.getArg! 4) (fuel-1) | return none
        let some b ← rational? e.appArg! (fuel-1) | return none
        return some (op a b)
  if let some e' ← withReducible (unfoldDefinition? e) then
    rational? e' (fuel-1)
  else return none

private def encodeScale (x : Node) (s q : Expr) : M Unit := do
  let mut data := none
  if let some r ← rational? q then
    let anchor ← term (mkApp x.expr.appFn! (← mkNumeral (mkConst ``Rat) 1))
    if anchor.idx != x.idx then data := some (r, anchor)
  build (onScale (← read).k s q x data)

private def encodeTerm (z : Node) : M Unit := do
  let k := (← read).k
  let h := pureSrc (mkApp (k.mkApp ``Glue.selfEq) z.expr)
  if let some n := z.expr.nat? then
    match n with
    | 0 => build (onZero k z)
    | 1 => build (onOne k z)
    | 2 => build (onTwo k z)
    | _ => build (onNumeral k (← getTwo) z n h)
    return
  let hom (a b : Expr) : M Bool := do return (← isField a) && (← isField b)
  match_expr z.expr with
  | HAdd.hAdd a b _ _ x y =>
    if ← hom a b then build (onAdd k (← getTwo) (← term x) (← term y) z h)
  | HSub.hSub a b _ _ x y =>
    if ← hom a b then build (onSub k (← getTwo) (← term x) (← term y) z h)
  | HMul.hMul a b _ _ x y =>
    if ← hom a b then build (onProduct k false (← term x) (← term y) z h)
  | HDiv.hDiv a b _ _ x y =>
    if ← hom a b then build (onProduct k true (← term x) (← term y) z h)
  | HPow.hPow a b _ _ x n =>
    if (head b).isConstOf ``Nat && (← isField a) then
      if let some n := nat? n then build (onPow k (← term x) z n h)
  | Neg.neg _ _ x => build (onNeg k (← term x) z h)
  | Inv.inv _ _ x => build (onInv k (← term x) z h)
  | abs _ _ _ x => build (onAbs k (← term x) z h)
  | Max.max _ _ x y => build (onMaxMin k false (← term x) (← term y) z h)
  | Min.min _ _ x y => build (onMaxMin k true (← term x) (← term y) z h)
  | Gauge.Scale.toFun _ _ _ s q => encodeScale z s q
  | _ => return

/-! ## Propositions -/

inductive Rel where
  | le
  | lt
  | eq
  | gaugeLe (g : Expr)
  | gaugeLt (g : Expr)
  | eqv (g : Expr)

inductive Bin where
  | and | or | iff | imp

inductive View where
  | truth
  | falsity
  | not (p : Expr)
  | bin (op : Bin) (p q : Expr)
  | rel (op : Rel) (field x y : Expr)
  | triangle (field x y z : Expr)
  | finer (field g g' : Expr)
  | other

private def leView (a x y : Expr) : View :=
  match_expr (head a) with
  | Gauge k _ _ _ => .finer k x y
  | _ => .rel .le a x y

/-- Input is already head-reduced and known to be a prop. -/
def view (p : Expr) : MetaM View := do
  match_expr p with
  | True => return .truth
  | False => return .falsity
  | Not p => return .not p
  | And p q => return .bin .and p q
  | Or p q => return .bin .or p q
  | Iff p q => return .bin .iff p q
  | LE.le a _ x y => return leView a x y
  | GE.ge a _ x y => return leView a y x
  | LT.lt a _ x y => return .rel .lt a x y
  | GT.gt a _ x y => return .rel .lt a y x
  | Eq a x y => return .rel .eq a x y
  | Ne a x y =>
    let levels := p.getAppFn.constLevels!
    return .not (mkApp3 (mkConst ``Eq levels) a x y)
  | Triangle a _ _ x y z => return .triangle a x y z
  | Gauge.LE a _ _ _ g x y => return .rel (.gaugeLe g) a x y
  | Gauge.LT a _ _ _ g x y => return .rel (.gaugeLt g) a x y
  | Gauge.Eqv a _ _ _ g x y => return .rel (.eqv g) a x y
  | _ =>
    if let .forallE _ a b _ := p then
      if !b.hasLooseBVars && (← isProp a) then return .bin .imp a b
    return .other

private def encodeBin (op : Bin) (p q : Expr) (h : Source) (pos : Bool) : M Unit := do
  let useLemma name := (pureSrc (mkApp2 (mkConst name) p q)).mp h
  let both (s : Source) (i j : Bool) : M Unit := do
    build (s.left.give (← prop p i))
    build (s.right.give (← prop q j))
  let either (s : Source) (i j : Bool) : M Unit := do
    build (s.split (← prop p i) (← prop q j))
  match op with
  | .and => if pos then both h true true else either (useLemma ``Glue.negAnd) false false
  | .or => if pos then either h true true else both (useLemma ``Glue.negOr) false false
  | .imp =>
    if pos then either (useLemma ``Glue.posImp) false true
    else both (useLemma ``Glue.negImp) true false
  | .iff =>
    let s := useLemma (if pos then ``Glue.posIff else ``Glue.negIff)
    either s.left false pos
    either s.right true (!pos)

private def diseq (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  if y.expr.nat? == some 0 then
    h.give x.nz
  else if x.expr.nat? == some 0 then
    ((pureSrc (mkApp (k.mkApp ``Glue.nzLeft) y.expr)).mp h).give y.nz
  else
    let i ← atom (mkApp2 (k.mkApp ``Glue.ltAtom) x.expr y.expr)
    let j ← atom (mkApp2 (k.mkApp ``Glue.ltAtom) y.expr x.expr)
    let rule := mkApp2 (k.mkApp ``Glue.diseq) x.expr y.expr
    ((pureSrc rule).mp h).split i j
    onLt k x y (assumeLit i)
    onLt k y x (assumeLit j)

private def eqv (k : GroundExpr) (g : Expr) (x y : Node) (h : Source) (pos : Bool) :
    Build Unit := do
  if pos then
    onGaugeLe k g x y h.left
    onGaugeLe k g y x h.right
  else
    let i ← atom (mkApp3 (k.mkApp ``Glue.ltGauge) g y.expr x.expr)
    let j ← atom (mkApp3 (k.mkApp ``Glue.ltGauge) g x.expr y.expr)
    let rule := mkApp3 (k.mkApp ``Glue.notEqv) g x.expr y.expr
    ((pureSrc rule).mp h).split i j
    onGaugeLt k g y x (assumeLit i)
    onGaugeLt k g x y (assumeLit j)

private def encodeRel (op : Rel) (x y : Expr) (h : Source) (pos : Bool) : M Unit := do
  let k := (← read).k
  let x ← term x
  let y ← term y
  let useLemma f := (pureSrc (mkApp2 f x.expr y.expr)).mp h
  match op with
  | .le =>
    if pos then build (onLe k x y h)
    else build (onLt k y x (useLemma (k.mkApp ``Glue.notLe)))
  | .lt =>
    if pos then build (onLt k x y h)
    else build (onLe k y x (useLemma (k.mkApp ``Glue.notLt)))
  | .eq => if pos then build (onEq k x y h) else build (diseq k x y h)
  | .gaugeLe g =>
    let g ← gauge g
    if pos then build (onGaugeLe k g x y h)
    else build (onGaugeLt k g y x h)
  | .gaugeLt g =>
    let g ← gauge g
    if pos then build (onGaugeLt k g x y h)
    else build (onGaugeLe k g y x (useLemma (mkApp (k.mkApp ``Glue.notGaugeLt) g)))
  | .eqv g => build (eqv k (← gauge g) x y h pos)

private def encodeFiner (g g' : Expr) (h : Source) (pos : Bool) : M Unit := do
  let g ← gauge g
  let g' ← gauge g'
  let i := (← get).pairs[(g,g')]!
  build (h.give (if pos then i else flipLit i))

private def unsupported (p : Expr) (pos : Bool) (i : Lit) : M Unit := do
  modify fun s => { s with unknown := s.unknown.push (p,pos,i) }
  assertFacts (← (← read).hooks.other p)

private def encodeProp (p : Expr) (pos : Bool) (i : Lit) : M Unit := do
  let h := assumeLit i
  match ← view p with
  | .truth =>
    if !pos then build ((h.mp (pureSrc (mkConst ``True.intro))).deny)
  | .falsity =>
    if pos then build h.deny
  | .not q =>
    let j ← prop q (!pos)
    if pos then build (h.give j)
    else build (((pureSrc (mkApp (mkConst ``Glue.ofNotNot) q)).mp h).give j)
  | .bin op q r => encodeBin op q r h pos
  | .rel op a x y =>
    if ← isField a then encodeRel op x y h pos
    else unsupported p pos i
  | .triangle a x y z =>
    if pos && (← isField a) then
      build (onTriangle (← read).k (← getTwo) (← term x) (← term y) (← term z) h)
    else unsupported p pos i
  | .finer a g g' =>
    if ← isField a then encodeFiner g g' h pos
    else unsupported p pos i
  | .other => unsupported p pos i

/-! ## Solver invocation -/

private def process : M Unit := do
  let hooks := (← read).hooks
  for i in [:2048] do
    let some job := (← get).jobs[i]? | return
    match job with
    | .term x =>
      encodeTerm x
      assertFacts (← hooks.term x.expr)
    | .prop p pos lit => encodeProp p pos lit
    | .gauges g g' => assertFacts (← hooks.gauges g g')
  throwError "trop: too many terms (possible loop in trop_rule extensions)"

-- Gauge order. Decide totality only as a last resort after other decisions.
private def finalize (k : GroundExpr) (s : Data) : Problem :=
  let nodes := s.nodes
  let gauges := s.gauges
  let pairs := s.pairs
  let two? := s.two?
  let idx (g g' : Expr) := pairs[(g,g')]!
  let edge g g' := some (((pureSrc (mkApp2 (k.mkApp ``coarse_sub) g g')).atLit (idx g g')))
  let extra : Build Unit := do
    let mut prev := []
    for g in gauges do
      if let some two := two? then onTwoCoarse k two g
      (pureSrc (mkApp (k.mkApp ``Glue.refl) g)).give (idx g g)
      for u in prev do
        (pureSrc (mkApp2 (k.mkApp ``Glue.total) g u)).split (idx g u) (idx u g) 200000
      prev := g :: prev
      for u in gauges do
        if u == g then continue
        if g.isAppOf ``Bot.bot then
          (pureSrc (mkApp (k.mkApp ``Glue.bot) u)).give (idx g u)
        for v in gauges do
          if v == g || v == u then continue
          let r := pureSrc (mkApp3 (k.mkApp ``Glue.trans) g u v)
          (r.atLit (idx g u)).imp (idx u v) (idx g v)
  (extra s.b).2.finish ⟨k, nodes.map (·.expr)⟩ gauges edge

private def diagnostic (field : Expr) (s : Data) (model : Search.Model) : MessageData := Id.run do
  let active i := model.yes &&& Mask.bit i != 0
  let mut out := m!"trop: no contradiction over {field}. Candidate signs & LP degrees"
  if s.gauges.isEmpty then
    out := m!"{out}:"
  else
    out := m!"{out} (columns for the following gauges, then fine):"
    for g in s.gauges do out := m!"{out}\n  gauge: {g}"
  for x in s.nodes do
    if active x.nz then
      let sign := if active x.pos then "+" else "-"
      let vals := String.intercalate ", " (model.tabs.map fun t => toString (t.eval x.idx))
      out := m!"{out}\n  {sign} ({vals}) : {x.expr}"
    else
      out := m!"{out}\n  0 : {x.expr}"
  for (p,pos,lit) in s.unknown do
    if active lit then
      let lit := if pos then p else mkNot p
      out := m!"{out}\nAssumed atom: {lit}"
  return out

def run (field : Expr) (k : GroundExpr) (hooks : Hooks) (facts : Array InputFact) :
    MetaM Expr := do
  let parse := do assertFacts facts; process
  let (_, s) ← parse ⟨field,k,hooks⟩ {}
  match ← Search.solve (finalize k s) with
  | .ok p => return p
  | .error model => throwError (diagnostic field s model)

end Encode

end

/-! ## Extension rules -/

/--
Tag lemmas `@[trop_rule]` to add facts keyed on specific terms.
For example (for a function `sq`):
```lean
@[trop_rule] lemma sq_rule (x : K) : OAI.MathematicalPhysics.NewtonianGravity.Trop.Rule (sq x) (sq x = x*x) := ...
```
This fires on terms with the corresponding shape. Triggers are
only considered at nodes of the arithmetic parse (e.g. given `f x * y`,
they can fire on `f x`, but not necessarily on `x`). They can also be
propositions not recognized by the arithmetic parser.
The conclusion is arbitrary; e.g. it can have hypotheses (`→`).
The tactic processes these new facts recursively: beware loops!

Use first-order patterns (head a constant; can have nested patterns in
explicit arguments; defeq at instances transparency for implicit
arguments). Triggers can be syntactically quite sensitive. All parameters
must be determined by the pattern or typeclass synthesis. Matching isn't
guaranteed; in the other direction, it needn't imply defeq of the entire
expression. It's just a mechanism for generating instances of the lemma.
-/
abbrev Rule {α : Sort*} (_ : α) (p : Prop) := p

/-- Trigger on a pair of gauges. The first should have a fixed head symbol. -/
abbrev CmpRule {α : Sort*} (_ _ : α) (p : Prop) := p

meta section

open Lean Meta

namespace Extension

private abbrev Index := NameMap (Array Name)

private initialize ruleExt : SimpleScopedEnvExtension (Name × Name) Index ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (head, lemmaName) =>
      s.insert head ((s.find? head).getD #[] |>.push lemmaName)
  }

private def patterns? (type : Expr) : Option (List Expr × Expr) :=
  match_expr type with
  | Rule _ x p => some ([x], p)
  | CmpRule _ x y p => some ([x,y], p)
  | _ => none

initialize registerBuiltinAttribute {
  name := `trop_rule
  descr := "Adds a rule for trop. Conclude with OAI.MathematicalPhysics.NewtonianGravity.Trop.Rule trigger fact (or CmpRule)."
  add := fun decl _ kind => do
    let type := (← getConstInfo decl).type
    let some (x :: _, _) := patterns? type.getForallBody
      | throwError "expected rule concluding OAI.MathematicalPhysics.NewtonianGravity.Trop.Rule or OAI.MathematicalPhysics.NewtonianGravity.Trop.CmpRule"
    let some head := (Encode.head x).getAppFn.constName?
      | throwError "first trigger must have a fixed head symbol"
    ruleExt.add (head, decl) kind
}

-- First-order patterns in explicit arguments, matching at instances
-- transparency elsewhere. We extract pairs for unification rather than
-- using defeq on the whole term (which could, e.g., reduce projections).
-- Handle instance slots last.
private structure Pairs where
  regular : Array (Expr × Expr) := #[]
  inst : Array (Expr × Expr) := #[]

private def Pairs.push (pairs : Pairs) (p x : Expr) : Pairs :=
  { pairs with regular := pairs.regular.push (p,x) }

private partial def collect (env : Environment) (pattern term : Expr) (pairs : Pairs) :
    Option Pairs := do
  let p := Encode.head pattern
  let x := Encode.head term
  let some name := p.getAppFn.constName?
    | return pairs.push p x
  guard (x.isAppOfArity name p.getAppNumArgs)
  let mut type := (← env.find? name).type
  let mut pairs := pairs
  for a in p.getAppArgs, b in x.getAppArgs do
    if let .forallE _ _ body bi := type then
      type := body
      if bi.isExplicit then pairs ← collect env a b pairs
      else if bi.isInstImplicit then pairs := { pairs with inst := pairs.inst.push (a,b) }
      else pairs := pairs.push a b
    else
      pairs ← collect env a b pairs
  return pairs

private def fire? (name : Name) (xs : List Expr) : MetaM (Option InputFact) :=
  withNewMCtxDepth <| withReducibleAndInstances do
    let lemmaFn ← mkConstWithFreshMVarLevels name
    let (args, bis, body) ← forallMetaTelescope (← inferType lemmaFn)
    let some (patterns, prop) := patterns? body | return none
    unless xs.length == patterns.length do return none
    let mut pairs := {}
    for p in patterns, x in xs do
      let some pairs' := collect (← getEnv) p x pairs | return none
      pairs := pairs'
    for (p, x) in pairs.regular do
      unless ← isDefEq p x do return none
    for (p, x) in pairs.inst do
      if p.isMVar then
        unless ← isDefEq p x do return none
    for a in args, bi in bis do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        let .some inst ← trySynthInstance (← instantiateMVars (← inferType a))
          | return none
        unless ← isDefEq a inst do return none
    for (p, x) in pairs.inst do
      unless ← isDefEq p x do return none
    let proof ← instantiateMVars (mkAppN lemmaFn args)
    let prop ← instantiateMVars prop
    if proof.hasMVar || prop.hasMVar then return none
    return some ⟨prop, proof⟩

private def fire (index : Index) (x : Expr) (rest : List Expr) : MetaM (Array InputFact) := do
  let some head := x.getAppFn.constName? | return #[]
  let some rules := index.find? head | return #[]
  rules.filterMapM fun name => do
    -- E.g. private declarations may not be available.
    unless (← getEnv).contains name do return none
    fire? name (x :: rest)

def hooks : MetaM Hooks := do
  let f := fire (ruleExt.getState (← getEnv))
  return { term := (f · []), gauges := fun x y => f x [y], other := (f · []) }

end Extension

/-! ## API -/

private def mkGround (K : Expr) : MetaM GroundExpr := do
  let arg ← mkAppOptM ``Ground.mk #[some K, none, none, none]
  return ⟨arg.getAppFn.constLevels!.head!, arg⟩

private def asFact (h : Expr) : MetaM InputFact := do
  let p ← instantiateMVars (← inferType h)
  unless ← isProp p do throwError "trop expected a proof, got an element of {p}"
  return ⟨p,h⟩

/-- Prove False from the given facts (proof expressions). `K` is the ordered field.

As with the tactic, use fully elaborated input (no metavariables) and consistent
instances for operations, numeric notation, etc. -/
def proveFalse (K : Expr) (hs : Array Expr) : MetaM Expr := do
  Encode.run K (← mkGround K) (← Extension.hooks) (← hs.mapM asFact)

private partial def inferField (ps : List Expr) (seen : Std.HashSet Expr := {}) :
    MetaM Expr := do
  let p :: ps := ps
    | throwError "trop could not infer field; use `trop (K := ...)`"
  let p := Encode.head p
  if seen.contains p then inferField ps seen
  else
    let seen := seen.insert p
    match ← Encode.view p with
    | .rel _ a _ _ | .finer a .. | .triangle a .. => return a
    | .not q => inferField (q :: ps) seen
    | .bin _ q r => inferField (q :: r :: ps) seen
    | _ => inferField ps seen

private def prove (goal : Expr) (hs : Array Expr) (field? : Option Expr) : MetaM Expr := do
  unless ← isProp goal do throwError "trop expected a proposition goal"
  let facts ← hs.mapM asFact
  let K ← match field? with
    | some K => instantiateMVars K
    | none => inferField (goal :: facts.toList.map (·.prop))
  let k ← mkGround K
  let hooks ← Extension.hooks
  if goal.isConstOf ``False then Encode.run K k hooks facts
  else
    let neg := mkNot goal
    withLocalDeclD `h neg fun h => do
      let proof ← Encode.run K k hooks (#[⟨neg,h⟩] ++ facts)
      return mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] proof)

open Lean.Elab Tactic

/--
`trop [h₁, h₂, ...]` solves tropical arithmetic problems over an ordered field.

* Uses **only** the given facts (including via `trop_rule` extensions), not the
  local hypotheses. Bare `trop` means `trop []`.
* Comparisons: `≤`, `<`, `=` and `Gauge` comparisons (`x ≼⟦g⟧ y`, `x ≺⟦g⟧ y`,
  `x ≍⟦g⟧ y`); also `g ≤ g'` on gauges.
* Operations: `+`, `-`, `*`, `/`, inverse, natural powers (literal exponent),
  absolute value, min, max, natural number literals, `Gauge.Scale` applications
  (small rational literal expressions as exponents).
* Also handles propositional logic, including combinations of comparisons.
* Bodies of definitions and local lets are not analyzed. Unfold if needed;
  atom matching is syntactic, modulo some beta reduction and defeq in implicit
  arguments. Use fully specified input and ordinary consistent instances
  throughout. `trop (K := ...)` chooses the field (otherwise inferred from
  the first comparison).

The tactic is designed for reasoning about **orders of growth**, signs,
and monomial inequalities. Think of using variables for the degree
(logarithmic magnitude) of every subterm and solving by linear arithmetic,
with case splits for signs (including zero) etc. It handles several notions
of degree at the same time: a fine one for actual numerical comparisons,
and one for each gauge.

Beware:

* **Sums are approximate**: given `x+y=z`, each nonzero term of `x,y,-z`
  forces an opposite-sign term at least half as large in magnitude (hence
  as large in any gauge). No other information about sums is used. E.g.
  if `x` and `y` are positive we get `x ≤ 2*z` but not `x ≤ z`. Likewise
  for the `OAI.MathematicalPhysics.NewtonianGravity.Trop.Triangle` helper (for e.g. triangle inequalities on
  vectors), recognized as a hypothesis: we only get nonnegativity
  and analogous factor-2 bounds.
* Positive numeric literals are only bounded between successive powers of two
  unless exact powers of two.
* No congruence (substitution of equals) or ring normalization.
* Intended for fairly small problems. There are search limits. In particular,
  be wary if a problem appears to require many branches (e.g. many sums or
  a lot of sign reasoning).

Extension lemmas: see `OAI.MathematicalPhysics.NewtonianGravity.Trop.Rule`.
-/
syntax (name := tropTac) &"trop" (" (" &"K" " := " term ")")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| trop $[(K := $field)]? $[[$hs,*]]?) => do
    closeMainGoalUsing `trop fun goal _ => do
      let field? ← field.mapM (elabTerm · none)
      let hs ← (hs.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
      prove (← instantiateMVars goal) hs field?

end

end OAI.MathematicalPhysics.NewtonianGravity.Trop
