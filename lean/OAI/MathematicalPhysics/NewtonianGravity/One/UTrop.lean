module

public import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
public import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Some wrappers around `trop` for ultrapowers

* `utrop`: some defeq preprocessing, then `trop` on the hyperreals.
* `vtrop`: like `utrop`, with vector heuristics. Adds some triangle inequalities on
  ultravectors based on **linear dependencies**, to ease one-off estimates requiring
  cancellation. It doesn't aim to prove all such estimates, and doesn't subsume
  `utrop`. See tactic docs at the end.

This is a frontend like `trop`: the search and heuristics are untrusted. It generates
ordinary proof terms using a handful of vector lemmas.

Also: `uvector`, a shorthand for equations.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

open Ul Trop

/-!
## Certificates of vector dependence

To show that vectors `x₁`, ..., `xₖ` are linearly dependent (with coefficients ±1),
produce a closed polygonal walk starting at zero with directed edges given by the vectors.

* Each edge has a certificate of `Step x a b` or `Step x b a`.
* To obtain triangle inequalities for `trop`, triangulate from zero.
* When normalizing, intermediate states are represented as lists of signed atoms
  (nested `plus`/`minus`); atoms cancel as soon as possible, so that at the end of a
  closed walk the state shrinks back to the empty list.
-/

@[expose] public section
variable [World]

def ground : Ground := .mk (Ul ℝ)

namespace Walk

variable {E : Type*} [NormedAddCommGroup E]
local notation "V" => Ul E

def Step (x a b : V) : Prop := a + x = b

def nil : V := 0
def plus (a x : V) := a + x
def minus (a x : V) := a - x

lemma stepPlus (x a : V) : Step x a (plus a x) := rfl
lemma stepMinus (x a : V) : Step x (minus a x) a := sub_add_cancel ..

lemma shiftPlus (x a b y : V) (h : Step x a b) : Step x (plus a y) (plus b y) := by
  unfold Step at *
  rw [← h]
  exact add_right_comm ..

lemma shiftMinus (x a b y : V) (h : Step x a b) : Step x (minus a y) (minus b y) := by
  unfold Step at *
  unfold minus
  rw [← h, sub_eq_add_neg, add_right_comm, sub_eq_add_neg]

lemma stepZero (z a : V) (hz : z = 0) : Step z a a := hz ▸ add_zero _

lemma stepNeg (z x a b : V) (hz : z = -x) (hx : Step x b a) : Step z a b := by
  unfold Step at *
  rw [hz, ← hx]
  exact add_neg_cancel_right ..

lemma stepAdd (z x y a b c : V) (hz : z = x + y) (hx : Step x a b) (hy : Step y b c) :
    Step z a c := by
  unfold Step at *
  rw [hz, ← add_assoc, hx, hy]

lemma stepSub (z x y a b c : V) (hz : z = x - y) (hx : Step x a b) (hy : Step y c b) :
    Step z a c := by
  unfold Step at *
  rw [hz, ← add_sub_assoc, hx, ← hy, add_sub_cancel_right]

def Size (x : V) (r : Ul ℝ) : Prop := un x = r
def size (x : V) := un x

lemma own (x : V) : Size x (size x) := rfl

lemma atRight (x a : V) (h : Step x 0 a) : Size a (un x) :=
  congrArg un (h.symm.trans (zero_add x))

lemma atLeft (x a : V) (h : Step x a 0) : Size a (un x) := by
  rw [eq_neg_of_add_eq_zero_left h]
  exact un_neg _

lemma triangle (x a b : V) (r s) (h : Step x a b) (ha : Size a r) (hb : Size b s) :
    Triangle r (un x) s := by
  unfold Size at *
  unfold Step at h
  rw [← ha, ← hb, ← h]
  exact VectorRules.add a x

lemma same (x : V) (r s) (hr : Size x r) (hs : Size x s) : r = s :=
  Eq.trans (Eq.symm hr) hs

lemma trivialStep (x : V) (h : Step x 0 0) : un x = 0 :=
  (Eq.symm (atRight x 0 h)).trans un_zero

lemma nonneg (x : V) : 0 ≤ un x := un_nonneg _

lemma eqRule (x y : V) : (x = y) ↔ un (x - y) = 0 :=
  (un_eq_zero.trans sub_eq_zero).symm

variable [NormedSpace ℝ E]

def scale (c : Ul ℝ) (x : V) := c • x

lemma smulRule (c : Ul ℝ) (x : V) : un (c • x) = |c| * un x :=
  un_smul ..

lemma leftZero (x : V) : (0 : Ul ℝ) • x = 0 := zero_smul ..
lemma leftNeg (x : V) (c : Ul ℝ) : (-c) • x = -(c • x) := neg_smul ..
lemma leftAdd (x : V) (c d : Ul ℝ) : (c + d) • x = c • x + d • x := add_smul ..
lemma leftSub (x : V) (c d : Ul ℝ) : (c - d) • x = c • x - d • x := sub_smul ..

lemma rightZero (c : Ul ℝ) : c • (0 : V) = 0 := smul_zero _
lemma rightNeg (c : Ul ℝ) (x : V) : c • (-x) = -(c • x) := smul_neg ..
lemma rightAdd (c : Ul ℝ) (x y : V) : c • (x + y) = c • x + c • y := smul_add ..
lemma rightSub (c : Ul ℝ) (x y : V) : c • (x - y) = c • x - c • y := smul_sub ..

end Walk
end

open Lean Meta

public meta initialize unfoldExt : LabelExtension ←
  registerLabelAttr `utrop "unfold a definition on input to utrop or vtrop"

meta section

/-! ## Preprocessing on input to both tactics

Definitional reductions: tagged unfolds, β, ζ (including local lets), non-class
projections from constructor applications. This doesn't affect generated facts (e.g.
from `trop_rule` extensions).
-/

private abbrev Cache := Std.HashMap Expr Expr

private partial def prep (unfolds : NameSet) (e : Expr) : StateT Cache MetaM Expr := do
  if let some r := (← get)[e]? then return r
  let reduce (e : Expr) : StateT Cache MetaM Expr := do
    let go := prep unfolds
    match e with
    | .const n us =>
      if unfolds.contains n then
        let .defnInfo d ← getConstInfo n
          | throwError "utrop: expected a definition to unfold at {n}"
        go (d.value.instantiateLevelParams d.levelParams us)
      else return e
    | .app .. =>
      e.withApp fun f args => do
        let f ← go f
        let args ← args.mapM go
        if f.isLambda then return ← go (mkAppN f args).headBeta
        -- Reassemble then look for an obvious projection.
        let e := mkAppN f args
        let some n := e.getAppFn.constName? | return e
        let some p ← getProjectionFnInfo? n | return e
        if p.fromClass then return e
        let args := e.getAppArgs
        if let some major := args[p.numParams]? then
          if major.isAppOf p.ctorName then
            if let some v := major.getAppArgs[p.numParams + p.i]? then
              return ← go (mkAppRange v (p.numParams+1) args.size args)
        return e
    | .fvar f =>
      let some v ← f.getValue? | return e
      go (← instantiateMVars v)
    | .letE _ _ v b _ => go (b.instantiate1 v)
    | .mdata _ b => go b
    | .lam _ t b _ => return e.updateLambdaE! (← go t) (← go b)
    | .forallE _ t b _ => return e.updateForallE! (← go t) (← go b)
    | .proj _ _ b => return e.updateProj! (← go b)
    | _ => return e
  let r ← show StateT Cache MetaM Expr from fun s => withIncRecDepth (reduce e s)
  modify (·.insert e r)
  return r

/-! ## Generating vector edges -/

private structure Ctx where
  w : Expr
  k : Expr -- Ul ℝ
  e : Expr -- E
  u : Level
  v : Expr -- Ul E
  groupInst : Expr
  spaceInst : Expr

-- Thin wrappers to build applications of our lemmas.
private def Ctx.add (c : Ctx) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkApp3 (mkConst n [c.u]) c.w c.e c.groupInst) xs

private def Ctx.mod (c : Ctx) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkApp4 (mkConst n [c.u]) c.w c.e c.groupInst c.spaceInst) xs

private def Ctx.refl (c : Ctx) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [c.u.succ]) c.v x

private inductive Form
  | atom (z : Expr) (idx : Nat)
  | zero (z : Expr) (hz : Expr)
  | neg (z : Expr) (x : Form) (hz : Expr) -- z = -x
  | bin (sub : Bool) (z : Expr) (x y : Form) (hz : Expr) -- z = x ± y
  deriving Inhabited

private def Form.expr : Form → Expr
  | .atom z _ | .zero z _ | .neg z .. | .bin _ z .. => z

-- Intermediate state is a list of signed atoms with cached representing expressions.
private structure Entry where
  neg : Bool
  x : Expr
  idx : Nat
  expr : Expr

private abbrev Path := List Entry

private def point (c : Ctx) : Path → Expr
  | [] => c.add ``Walk.nil #[]
  | h :: _ => h.expr

private def cons (c : Ctx) (neg : Bool) (x : Expr) (idx : Nat) (l : Path) : Path :=
  let op := if neg then ``Walk.minus else ``Walk.plus
  ⟨neg, x, idx, c.add op #[point c l, x]⟩ :: l

/--
Cancel an atom by removing a previous occurrence with opposite sign.
If starting at a and ending at b, return b and a step a→b (or b→a if neg).
-/
private def cancel (c : Ctx) (neg : Bool) (x : Expr) (idx : Nat) : Path → Option (Path × Expr)
  | [] => none
  | h :: l => do
    if idx == h.idx && neg != h.neg then
      let rule := if neg then ``Walk.stepPlus else ``Walk.stepMinus
      return (l, c.add rule #[x, point c l])
    let (l', pf) ← cancel c neg x idx l
    let rule := if h.neg then ``Walk.shiftMinus else ``Walk.shiftPlus
    let (a, b) := if neg then (l', l) else (l, l')
    return (cons c h.neg h.x h.idx l',
      c.add rule #[x, point c a, point c b, h.x, pf])

/-- Add or subtract a form, producing an edge certificate. -/
private def walk (c : Ctx) (neg : Bool) (l : Path) : Form → Path × Expr
  | .atom x idx =>
    match cancel c neg x idx l with
    | some r => r
    | none =>
      let rule := if neg then ``Walk.stepMinus else ``Walk.stepPlus
      (cons c neg x idx l, c.add rule #[x, point c l])
  | .zero z hz =>
    (l, c.add ``Walk.stepZero #[z, point c l, hz])
  | .neg z x hz =>
    let (l', hx) := walk c (!neg) l x
    let (a, b) := if neg then (l', l) else (l, l')
    (l', c.add ``Walk.stepNeg #[z, x.expr, point c a, point c b, hz, hx])
  | .bin sub z x y hz =>
    let rule := if sub then ``Walk.stepSub else ``Walk.stepAdd
    let proof (a b d hx hy) :=
      c.add rule #[z, x.expr, y.expr, point c a, point c b, point c d, hz, hx, hy]
    if neg then
      let (b, hy) := walk c (!sub) l y
      let (a, hx) := walk c true b x
      (a, proof a b l hx hy)
    else
      let (b, hx) := walk c false l x
      let (d, hy) := walk c sub b y
      (d, proof l b d hx hy)

private structure Edge where
  neg : Bool
  z : Expr
  a : Expr -- walk start of edge
  b : Expr
  pf : Expr
  deriving Inhabited

private def fact (h : Expr) : MetaM InputFact := do return ⟨← inferType h, h⟩

private def sizePf (h : Expr) : MetaM (Expr × Expr) := do
  return ((← inferType h).appArg!, h)

/-- Facts generated by a circuit of vectors summing (with signs) to zero. -/
private def circuit (c : Ctx) (edges : Array (Bool × Form)) : MetaM (Array InputFact) := do
  let mut l := []
  let mut es : Array Edge := #[]
  for (neg, z) in edges do
    let (l', pf) := walk c neg l z
    es := es.push ⟨neg, z.expr, point c l, point c l', pf⟩
    l := l'
  unless l.isEmpty && !es.isEmpty do throwError "vtrop circuit construction failed"
  let u := es[0]!
  if es.size == 1 then
    return #[← fact <| c.add ``Walk.trivialStep #[u.z, u.pf]]
  let v := es.back!
  let (r, hr) ← sizePf (c.add (if u.neg then ``Walk.atLeft else ``Walk.atRight)
    #[u.z, u.b, u.pf])
  let (s, hs) ← sizePf (c.add (if v.neg then ``Walk.atRight else ``Walk.atLeft)
    #[v.z, v.a, v.pf])
  if es.size == 2 then
    return #[← fact <| c.add ``Walk.same #[u.b, r, s, hr, hs]]
  let mut cur := (r, hr)
  let mut out := #[]
  for i in [1:es.size-1] do
    let e := es[i]!
    let (x, hx) := cur
    let (y, hy) ← if i == es.size-2 then pure (s, hs)
      else sizePf (c.add ``Walk.own #[e.b])
    let pf := c.add ``Walk.triangle <|
      if e.neg then #[e.z, e.b, e.a, y, x, e.pf, hy, hx]
      else #[e.z, e.a, e.b, x, y, e.pf, hx, hy]
    out := out.push (← fact pf)
    cur := (y, hy)
  return out

/-! ## Collecting terms and parsing vectors -/

private def smul? (c : Ctx) (z : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr z with
  | HSMul.hSMul t _ _ _ r x =>
    if ← withReducibleAndInstances (isDefEq t c.k) then return some (r, x)
    return none
  | _ => return none

private inductive AddView
  | zero
  | neg (x : Expr)
  | bin (sub : Bool) (x y : Expr)
  | atom

private def view (z : Expr) : AddView :=
  match_expr z with
  | OfNat.ofNat _ n _ => if n.rawNatLit? == some 0 then .zero else .atom
  | Neg.neg _ _ x => .neg x
  | HAdd.hAdd _ _ _ _ x y => .bin false x y
  | HSub.hSub _ _ _ _ x y => .bin true x y
  | _ => .atom

private structure ParseData where
  atoms : Std.HashMap Expr Nat := {}
  fuel : Nat := 512

private abbrev Parse := StateT ParseData CanonM

private def guardFuel : Parse Unit := do
  if (← get).fuel == 0 then throwError "vtrop: too many vector terms"
  modify fun p => { p with fuel := p.fuel - 1 }

private def atom (z e : Expr) : Parse Form := do
  let e ← canon e
  modifyGet fun p =>
    match p.atoms[e]? with
    | some i => (.atom z i, p)
    | none => (.atom z p.atoms.size, { p with atoms := p.atoms.insert e p.atoms.size })

-- Expand scalar multiplication by additivity in each argument. No
-- associativity or reordering of products; nested scalar multiplications
-- are atoms as far as this expansion goes.
private partial def scaled (c : Ctx) (r x z : Expr) : Parse Form := do
  guardFuel
  let scale r x := c.mod ``Walk.scale #[r, x]
  let rec' r x := scaled c r x (scale r x)
  match view r with
  | .zero => return .zero z (c.mod ``Walk.leftZero #[x])
  | .neg a => return .neg z (← rec' a x) (c.mod ``Walk.leftNeg #[x, a])
  | .bin s a b =>
    let h := c.mod (if s then ``Walk.leftSub else ``Walk.leftAdd) #[x, a, b]
    return .bin s z (← rec' a x) (← rec' b x) h
  | .atom =>
    match view x with
    | .zero => return .zero z (c.mod ``Walk.rightZero #[r])
    | .neg a => return .neg z (← rec' r a) (c.mod ``Walk.rightNeg #[r, a])
    | .bin s a b =>
      let h := c.mod (if s then ``Walk.rightSub else ``Walk.rightAdd) #[r, a, b]
      return .bin s z (← rec' r a) (← rec' r b) h
    | .atom => atom z (scale r x)

private partial def parse (c : Ctx) (z : Expr) : Parse Form := do
  guardFuel
  match view z with
  | .zero => return .zero z (c.refl z)
  | .neg x => return .neg z (← parse c x) (c.refl z)
  | .bin s x y => return .bin s z (← parse c x) (← parse c y) (c.refl z)
  | .atom =>
    if let some (r, x) ← smul? c z then scaled c r x z
    else atom z z

private structure Request where
  space : Expr
  x : Expr
  /-- If this came from x=y. -/
  y? : Option Expr := none

private structure Requests where
  seen : Std.HashSet Expr := {}
  out : Array Request := #[]

private abbrev Collect := StateRefT Requests MetaM

private def request (space x : Expr) (y? : Option Expr := none) : Collect Unit := do
  unless ← withReducibleAndInstances (isDefEq space (mkConst ``Real)) do
    modify fun s => { s with out := s.out.push ⟨space, x, y?⟩ }

private partial def collectTerm (e : Expr) : Collect Unit := withIncRecDepth do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  let both x y := do collectTerm x; collectTerm y
  match_expr e with
  | un _ t _ x => request t x
  | inn _ t _ x y => request t x; request t y
  | HAdd.hAdd _ _ _ _ x y => both x y
  | HSub.hSub _ _ _ _ x y => both x y
  | HMul.hMul _ _ _ _ x y => both x y
  | HDiv.hDiv _ _ _ _ x y => both x y
  | HPow.hPow _ _ _ _ x _ => collectTerm x
  | Neg.neg _ _ x => collectTerm x
  | Inv.inv _ _ x => collectTerm x
  | abs _ _ _ x => collectTerm x
  | Max.max _ _ x y => both x y
  | Min.min _ _ x y => both x y
  | sqrt _ x => collectTerm x
  | _ => pure ()

private def base? (t : Expr) : MetaM (Option Expr) :=
  if t.isAppOfArity ``Ul 2 then return some t.appArg!
  else withReducibleAndInstances do
    return (← whnfUntil t ``Ul).map (·.appArg!)

private partial def collectProp (p : Expr) : Collect Unit := withIncRecDepth do
  if (← get).seen.contains p then return
  modify fun s => { s with seen := s.seen.insert p }
  match ← Encode.view p with
  | .not q => collectProp q
  | .bin _ p q => collectProp p; collectProp q
  | .rel op t x y =>
    if let .eq := op then
      if let some b ← base? t then request b x (some y)
    collectTerm x
    collectTerm y
  | .triangle _ x y z => collectTerm x; collectTerm y; collectTerm z
  | _ => pure ()

private def requests (via : Array Expr) (facts : Array InputFact) (goal : Expr) :
    MetaM (Array Request) := do
  let act : Collect Unit := do
    for x in via do
      let some b ← base? (← inferType x) | throwError "vtrop: expected ultrapower, got {x}"
      request b x
    for f in facts do collectProp f.prop
    collectProp goal
  return (← act.run {}).2.out

/-! ## Linear algebra

First identify expressions differing at most by sign after cancellation. Then use
the first independent vectors as basis, and add facts for each *fundamental*
relation with all signs ±1. This sparsity regime (and the choice via ordering)
is deliberate: `trop` works best with few terms.
-/

private abbrev Row := Array Rat

private def addToRow (w : Rat) (r : Row) : Form → Row
  | .atom _ i => r.modify i (· + w)
  | .zero .. => r
  | .neg _ x _ => addToRow (-w) r x
  | .bin s _ x y _ =>
    addToRow (if s then -w else w) (addToRow w r x) y

private def dependencies (c : Ctx) (vectors : Array Expr) : MetaM (Array InputFact) := do
  let (forms, data) ← Lean.Meta.Canonicalizer.CanonM.run' ((vectors.mapM (parse c)).run {})
  let n := data.atoms.size
  let mut parallel : Std.HashMap Row (Bool × Nat) := {}
  let mut basis : Array (Nat × Row) := #[]
  let mut out := #[]
  for i in [:forms.size] do
    let raw := addToRow 1 (Array.replicate n 0) forms[i]!
    if let some (s, j) := parallel[raw]? then
      out := out ++ (← circuit c #[(s, forms[j]!), (false, forms[i]!)])
      continue
    parallel := parallel.insert raw (true, i) |>.insert (raw.map (-·)) (false, i)
    -- Eliminate in the span of the previous basis vectors.
    let mut r := raw ++ ((Array.replicate forms.size 0).set! i 1)
    for (j, b) in basis do
      let a := r[j]!
      if a != 0 then r := Array.zipWith (fun x y => x - a * y) r b
    let j := r.findIdx (· != 0)
    if j < n then
      let v := r[j]!
      basis := basis.push (j, r.map (· / v))
    else if r.all (fun v => v == 0 || v == 1 || v == -1) then
      let mut terms := #[]
      for k in [:forms.size] do
        if r[n+k]! != 0 then terms := terms.push (r[n+k]! == -1, forms[k]!)
      out := out ++ (← circuit c terms)
  return out

private def same (c : Ctx) (e : Expr) : MetaM Bool :=
  if c.e == e then pure true else withReducibleAndInstances (isDefEq c.e e)

private def push (xs : Array Expr) (x : Expr) : Array Expr :=
  if xs.contains x then xs else xs.push x

private def vectorFacts (c : Ctx) (rs : Array Request) : MetaM (Array InputFact) := do
  let mut eqs := #[]
  let mut xs := #[]
  for r in rs do
    unless ← same c r.space do continue
    if let some y := r.y? then
      let h ← fact (c.add ``Walk.eqRule #[r.x, y])
      -- (x = y) ↔ un (x - y) = 0
      xs := push xs ((h.prop.appArg!.getArg! 1).appArg!)
      eqs := eqs.push h
    else xs := push xs r.x
  -- Extend with underlying vectors for scalar multiples.
  for i in [:49] do
    if xs.size > 48 then throwError "vtrop: too many vectors"
    let some z := xs[i]? | break
    if let some (_, x) ← smul? c z then xs := push xs x
  return eqs ++ (← dependencies c xs)

/-! ## Solver

Hook override for `vtrop`: don't step into norms except for scalar multiples.
This keeps the problem smaller and lets the user decide via hint terms which
additional vectors to consider.
-/
private def vectorHooks (c : Ctx) (hooks : Hooks) : Hooks :=
  { hooks with term := fun z => do
      match_expr z with
      | un _ e _ x =>
        if ← same c e then
          if let some (r, y) ← smul? c x then
            return #[← fact (c.mod ``Walk.smulRule #[r, y])]
          return #[← fact (c.add ``Walk.nonneg #[x])]
        hooks.term z
      | _ => hooks.term z }

private def ulType (u : Level) (w e : Expr) := mkApp2 (mkConst ``Ul [u]) w e

private def addVector (w k goal : Expr) (hooks : Hooks) (facts : Array InputFact)
    (via? : Option (Array Expr)) : MetaM (Hooks × Array InputFact) := do
  let some via := via? | return (hooks, facts)
  let rs ← requests via facts goal
  let some r := rs[0]? | return (hooks, facts)
  let e := r.space
  let u ← getDecLevel e
  let app ← mkAppOptM ``Walk.scale #[w, e, none, none]
  let c := ⟨w, k, e, u, ulType u w e, app.getArg! 2, app.getArg! 3⟩
  return (vectorHooks c hooks, facts ++ (← vectorFacts c rs))

private def prove (goal : Expr) (facts : Array InputFact)
    (via? : Option (Array Expr)) : MetaM Expr := do
  let w ← synthInstance (mkConst ``World)
  let k := ulType .zero w (mkConst ``Real)
  let g := mkApp (mkConst ``ground) w
  let (hooks, facts) ← addVector w k goal (← Extension.hooks) facts via?
  let run := Encode.run k ⟨.zero, g⟩ hooks
  if goal.isConstOf ``False then run facts
  else
    withLocalDeclD `h (mkNot goal) fun h => do
      let pf ← run (#[⟨mkNot goal, h⟩] ++ facts)
      return mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] pf)

private def main (goal : Expr) (hs : Array Expr) (extra : Array Name)
    (via? : Option (Array Expr)) : MetaM Expr := do
  let unfolds := ((unfoldExt.getState (← getEnv)) ++ extra).foldl NameSet.insert {} |>.insert ``id
  let expand x : StateT Cache MetaM Expr := do
    let x ← prep unfolds (← instantiateMVars x)
    if x.hasMVar then throwError "utrop: unexpected metavariables"
    return x
  let prop x : StateT Cache MetaM Expr := do
    unless ← isProp x do throwError "utrop: expected a proposition, got {x}"
    expand x
  let normalize := do
    let goal ← prop goal
    let facts : Array InputFact ← hs.mapM fun proof => do
      return { proof, prop := ← prop (← inferType proof) }
    return (goal, facts, ← via?.mapM fun (via : Array Expr) => via.mapM expand)
  let (goal, facts, via?) ← normalize.run' {}
  prove goal facts via?

open Elab Tactic

private def tac (hs : Array (TSyntax `term)) (extra : Array (TSyntax `ident))
    (via? : Option (Array (TSyntax `term))) : TacticM Unit :=
  closeMainGoalUsing `utrop fun goal _ => do
    let extra ← extra.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    let readTerms := Array.mapM (fun (h : TSyntax `term) => elabTerm h none)
    main goal (← readTerms hs) extra (← via?.mapM readTerms)
end

public meta section

/--
`utrop [h₁, h₂, ...]` is like `trop` (see its documentation) with ordered field
`Ul ℝ` and some definitional reductions on input.

Specifically, on the goal and the types of the given facts:

* Expands lets (also local definitions), `id`, and definitions tagged `@[utrop]`
  (scopeable). Additional names to unfold can be passed:
  `utrop <foo, bar> [h₁, ...]`.
* Beta-reduces, and reduces obvious projections like `(a,b).1`.

These reductions are just on input, not e.g. in facts generated by extension
rules. Use syntactically matching expressions. Use only a single `[World]`
instance, canonical operations, and fully specified expressions.
-/
syntax &"utrop" (" <" ident,* ">")? (" [" term,* "]")? : tactic

/--
`vtrop [h₁, h₂, ...]` is like `utrop`, with a different way of treating vectors,
to help with triangle estimates involving cancellations. This doesn't subsume
`utrop`! For example (with `[World]`, hyperreal vectors `x y z`):

* To bound `un (x - z)` given bounds on `un (y - x)` and `un (z - y)`, try
  `vtrop`: it'll use linear dependence of these three vectors.
* To bound `un (x + t • y)` given bounds on `un x`, `un y`, `t`, try `utrop`:
  it'll descend into the sum syntactically. `vtrop` may just see two vectors
  unrelated to the sum; one can pass an extra vector: `vtrop [...] via [t • y]`.

Example:

```lean
open OAI.MathematicalPhysics.NewtonianGravity Ul
open scoped Gauge
variable [World] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (x y z w : Ul E) (t : Ul ℝ) (g : Gauge (Ul ℝ))
    (h : un (x - t • y) ≺⟦g⟧ 1)
    (k : un (z - t • w) ≺⟦g⟧ 1)
    (j : un (w - y) * t ≺⟦g⟧ 1) :
    un (x - z) ≺⟦g⟧ 1 := by
  vtrop [h, k, j] via [t • (y - w)]
```

Behavior (heuristic):

* Focuses on one vector type `Ul E` (first one seen; real normed space, `E` not
  `ℝ`). Disables extension rules for norms on this type, replacing them by just
  nonnegativity and `un (t • x) = |t| * un x`.
* Collects the following vectors: explicit hints (optional `via [u, v, ...]`),
  then vectors appearing under `un` or `inn` in the scalar arithmetic of
  facts/goal. Also, vector equalities in the input are treated as `un (x - y) = 0`.
* Adds some triangle relations for linear dependencies with ±1 coefficients
  among these vectors, by cancellation using +, -, and distributivity of smul
  (to one level only; no reassociation of factors, no arithmetic).
* Order can matter: uses the first linearly independent vectors to estimate others.
  May need a hint or change in order (small vectors first).
* Same optional `<...>`, same preprocessing on input (including vector hints),
  same need for syntactic consistency as `utrop`. Use canonical instances (e.g.
  only homogeneous addition/subtraction and the usual scalar multiplication).

For fairly small problems.
-/
syntax &"vtrop" (" <" ident,* ">")? (" [" term,* "]")? (ppSpace &"via" " [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| utrop $[<$xs,*>]? $[[$hs,*]]?) =>
    tac (hs.map (·.getElems) |>.getD #[]) (xs.map (·.getElems) |>.getD #[]) none
  | `(tactic| vtrop $[<$xs,*>]? $[[$hs,*]]? $[via [$vs,*]]?) =>
    tac (hs.map (·.getElems) |>.getD #[]) (xs.map (·.getElems) |>.getD #[])
      (some (vs.map (·.getElems) |>.getD #[]))

/-- Use `vector` after transferring the goal and explicit hypotheses.
As usual, use standard instances and avoid holes; see the underlying tactics.
Remember `@[ultra]` heads are unfolded during transfer. -/
syntax &"uvector" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| uvector $[[$hs,*]]?) => do
    let hs := hs.map (·.getElems) |>.getD #[]
    if hs.isEmpty then `(tactic| (transfer; vector))
    else
      let xs ← hs.mapIdxM fun i _ =>
        return mkIdent (← MonadQuotation.addMacroScope ((`premise).appendIndexAfter i))
      `(tactic| (transfer [$hs,*]; intro $xs:ident*; vector [$xs,*]))

end
end OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
