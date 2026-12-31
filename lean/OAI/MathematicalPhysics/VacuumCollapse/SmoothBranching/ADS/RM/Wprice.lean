module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# `wprice`, weighted norm estimates

`wprice [h,g,...]` works like `price [h,g,...]`, also supporting weighted
array/operator bounds and membership.

* Input hints are proofs. Each hint and the goal can be an ordinary `price`
  statement, or a weighted statement:
  * `Fits w x`, `Maps w z T`.
  * `Ball w x c`, `Bd w z T c`.
  * `Ev` of either of the above.
  * `RBall R w x c`, `RBd R w z T c`, where `R` is understood by `price`
    and has a `GRel` instance (e.g. `b.Bound`, `b.Little`).
  * Abbreviations, e.g. `MBd`, `MMaps`, `OBall`, `OMB`, `Moot`.
* For `price` statements/expressions, this adds support for `wnorm`, `bdNorm`,
  `‖pair x y‖` and includes `vgrow`'s norm rules (so e.g. can also handle
  `(pair x y).re`; not vector equalities as hints).

How it works:

* Split each weighted statement into eventual membership (e.g. `Ev (Fits w x)`)
  and a price statement on the actual norm. Eventual memberships from hints are
  "seeds"; these must suffice to derive the membership goal by syntactic rules alone.
* The rest works by `price`, adding nonnegativity and (when derivable from seeds)
  structural norm estimates, triggered by occurrences of `wnorm`, `bdNorm`, `‖pair x y‖`.
  Upper estimates only.
* Understands syntax for arrays and operators: `+`, `-`, `•` (real or complex),
  application, composition (`∘ₗ` or `⊚`), `†`. Other operations are opaque; give
  explicit hints as needed (even for zero or identity).
* Computes weights **bottom up**. Use exact weights. Daggers invert weights
  with simplifications `(w⁻¹)⁻¹ = w`, `1⁻¹ = 1` (literal syntax). Pairings:
  if the first weight is `w`, look for its (simplified) inverse on the second.
* Heuristic. A derived weighted norm estimate can collapse many steps, using actual
  norms of subexpressions to cut the recursion if found among the seeds or price atoms.
  Tries to produce just **one** estimate at each weight (beware if multiple possible
  intermediate weights; can depend on hint order).
* Parsing arrays/operators is syntactic; use standard syntax/instances. Manually unfold
  abbreviations/let bindings if needed. Also tries defeq matching at instances transparency
  (e.g. between weights or when looking for seeds); can get expensive on large terms.
  Like `price`, only the first alias of a numeric atom may trigger estimates.
* Can be more costly than `price`, e.g. ~50 CPU ms for simple `OBall` closure.
  Watch build times. Membership goals are cheaper (no numeric solver). If seeing
  expensive defeq reductions, can try making some operations `local irreducible`
  (e.g. `DFunLike.coe`, `HAdd.hAdd` for deeply nested compositions with addition).

Examples:

```lean
open Ultra Micro ADS ADS.RM

example {I : Type} {w : Wt I} {T : MatOp I I} (h : MBd w⁻¹ 1 T 1) :
    MBd 1 w (-T† + T†) 2 := by wprice [h]

example {I : Type} {u : Hy (Wt I)} {a c : Hy (Arr I)} {A : Hy (MatOp I I)} {b : Budget}
    (h : OMB b u u A 1) (g : OBall b u a 1) (f : RBall b.Little u⁻¹ c 1) :
    (pair (A a) c).re ≺₀[b] 1 := by wprice [h,g,f]
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra Micro

public section

/-! ## Proof lemmas for the tactic -/

section
variable (I J : Hy Type) (R : Hy ℝ → Hy ℝ → Prop)
variable {b : Budget} [rel : GRel R b]
variable (w : [UIdx] → Wt I) (z : [UIdx] → Wt J) (x : [UIdx] → Arr I)
variable (T : [UIdx] → Op I J) (r : Hy ℝ)

theorem arrEv :
    Ev (Ball w x r) ↔ Ev (Fits w x) ∧ Ev (wnorm w x ≤ r) := by
  rw [← ev_and]
  exact ⟨fun h => h.mono (fun hh => ball_iff.mp hh), fun h => h.mono (fun hh => ball_iff.mpr hh)⟩

theorem opEv :
    Ev (Bd w z T r) ↔ Ev (Maps w z T) ∧ Ev (bdNorm w z T ≤ r) := by
  rw [← ev_and]
  exact ⟨fun h => h.mono (fun hh => bd_iff.mp hh), fun h => h.mono (fun hh => bd_iff.mpr hh)⟩

include rel

theorem arrGrowth :
    RBall R w x r ↔ Ev (Fits w x) ∧ R (wnorm w x) r := RBall.iff

theorem opGrowth :
    RBd R w z T r ↔ Ev (Maps w z T) ∧ R (bdNorm w z T) r := RBd.iff

end

theorem splitEv (p : Hy Prop) : Ev p ↔ Ev p ∧ True := by simp only [and_true]

theorem splitConst (p : Prop) {q : Prop} (h : Ev p ↔ q) : p ↔ q :=
  ev_const.symm.trans h

theorem seedTrue : Ev True := .of_forall trivial

theorem seedAnd {p q : Hy Prop} (hp : Ev p) (hq : Ev q) : Ev (p ∧ q) := hp.and hq

theorem seedImp (q : Hy Prop) {p : Hy Prop} (hp : Ev p) (f : ∀ [UIdx], p → q) : Ev q :=
  ev_imp.mp (.of_forall f) hp

theorem opNonneg {I J : Type} (w : Wt I) (z : Wt J) (T : Op I J) :
    0 ≤ bdNorm w z T := (opGauge_valid w z).norm_nonneg _

section
variable {I J : Type} {x y : Arr I} {w w' : Wt I} {z z' : Wt J} {A : MatOp I J} {r s : ℝ}

-- Compute dual weight, cancelling formal inverses.

theorem invSelf (w : Wt I) : w⁻¹ = w⁻¹ := rfl
theorem invInv (w : Wt I) : w⁻¹⁻¹ = w := inv_inv _
theorem invOne (I : Type) : (1 : Wt I)⁻¹ = 1 := inv_one

theorem adj (h : MBd w z A r) (hw : w⁻¹ = w') (hz : z⁻¹ = z') :
    MBd z' w' (A†) r := hw ▸ hz ▸ h.dag

theorem corr (hx : Ball w x r) (hy : Ball w' y s) (hw : w⁻¹ = w') :
    ‖pair x y‖ ≤ r * s := hx.pair_le' (hw.symm ▸ hy)

end
end

meta section

open Lean Meta
open Ultra.Auction

/-! ## Convert weighted goals/hints

Split each into
* a "seed" Ev Fits or Ev Maps proposition (eventually in the space);
* a numeric growth or exact inequality on wnorm / bdNorm, to be processed by price.

Price-language goals and hints are left as-is. -/

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice

def head := Build.head

/-- Expand head abbreviations, not arbitrary definitions. -/
def abbr (p : Expr) : MetaM Expr := do
  let mut p := head p
  for _ in [:24] do
    let some n := p.getAppFn.constName? | break
    let env ← getEnv
    let some (.defnInfo d) := env.find? n | break
    let .abbrev := d.hints | break
    if env.isProjectionFn n then break
    let some p' ← delta? p | break
    p := head p'
  return p

/-- Convert Ev-pointwise bounds (`q` under UIdx). -/
def splitEv? (q : Expr) : MetaM (Option Expr) := do
  let q ← abbr q
  if q.isAppOf ``Fits || q.isAppOf ``Maps then
    return some (← mkAppM ``splitEv #[wrap q])
  if q.isAppOf ``Ball || q.isAppOf ``Bd then
    let n := if q.isAppOf ``Ball then ``arrEv else ``opEv
    return some (← mkAppM n (q.getAppArgs.map wrap))
  return none

/-- Optional proof that `p` is equivalent to seed ∧ numeric. -/
def split? (p : Expr) : MetaM (Option Expr) := do
  let p ← abbr p
  match_expr (meta := false) p with
  | Ev q => splitEv? (mkApp q (.bvar 0))
  | RBall _ _ _ _ _ => return some (← mkAppM ``arrGrowth p.getAppArgs)
  | RBd _ _ _ _ _ _ _ => return some (← mkAppM ``opGrowth p.getAppArgs)
  | _ => (← splitEv? p).mapM fun h => mkAppM ``splitConst #[p, h]

/-! ## Pointwise search

For a given array expression, synthesize `Ball` certificates at one or
more weights. Similarly `Bd` for operators. First-order structural search
using the seeds, with limited defeq matching. -/

inductive Family
  | arr
  | op
  deriving BEq, Hashable, Inhabited

/-- Candidate array or operator expression. Not necessarily of that type.
All proof construction uses actual synthesized certificates. -/
structure Node where
  kind : Family
  expr : Expr
  deriving BEq, Hashable, Inhabited

structure Weights where
  /-- Output weight -/
  z : Expr
  /-- Input weight (take equal to output weight for arrays) -/
  w : Expr
  deriving Inhabited

structure Key where
  node : Node
  weights : Weights
  deriving Inhabited

def Key.arr (z x : Expr) : Key :=
  ⟨⟨.arr, head x⟩, ⟨head z, head z⟩⟩

def Key.op (w z t : Expr) : Key :=
  ⟨⟨.op, head t⟩, ⟨head z, head w⟩⟩

def readSeed (p : Expr) : MetaM Key := do
  match_expr (meta := false) (head p) with
  | Fits _ z x => return .arr z x
  | Maps _ _ w z t => return .op w z t
  | _ => throwError "wprice: expected seed, not {p}"

def readNorm? (e : Expr) : Option Key := Id.run do
  match_expr (meta := false) e with
  | wnorm _ z x => return some (.arr z x)
  | bdNorm _ _ w z t => return some (.op w z t)
  | _ => return none

structure Cert extends Weights where
  /-- Proof of Ball or Bd -/
  proof : Expr
  deriving Inhabited

def Cert.seed (c : Cert) (k : Family) : MetaM Expr :=
  mkAppM (if k == .arr then ``Ball.fits else ``Bd.maps) #[c.proof]

def ofSeed (key : Key) (h : Expr) : MetaM Cert := do
  let n := if key.node.kind == .arr then ``Fits.self else ``Maps.self
  return ⟨key.weights, ← mkAppM n #[h]⟩

def dual (w : Expr) : MetaM (Expr × Expr) := do
  let h ← match_expr (meta := false) w with
    | Inv.inv _ _ v => mkAppM ``invInv #[v]
    | OfNat.ofNat α n _ =>
      if n.rawNatLit? == some 1 then
        let_expr Wt i := (← whnf α) | throwError "wprice: expected weight, not {w}"
        mkAppM ``invOne #[i]
      else throwError "wprice: non-one numeral weight"
    | _ => mkAppM ``invSelf #[w]
  return (head (← inferType h).appArg!, h)

def matchesDefEq (e f : Expr) : MetaM Bool :=
  withImplicit (fitsDefEq e f)

def Node.same (a b : Node) : MetaM Bool :=
  if a.kind != b.kind then pure false else matchesDefEq a.expr b.expr

def Weights.same (a b : Weights) : MetaM Bool :=
  matchesDefEq a.z b.z <&&> matchesDefEq a.w b.w

abbrev Bag := Array Cert

def lookup (xs : Bag) (w : Weights) : MetaM (Option Cert) :=
  xs.findM? fun c => c.toWeights.same w

/-- De-duplicate, keeping first certificate at each weight. -/
def dedup (xs : Bag) : MetaM Bag :=
  xs.foldlM (init := #[]) fun ys x => do
    if (← lookup ys x.toWeights).isSome then return ys
    else return ys.push x

def unary (n : Name) (xs : Bag) (args : Array Expr := #[]) : MetaM Bag :=
  xs.mapM fun c => return { c with proof := ← mkAppM n (#[c.proof] ++ args) }

def binary (n : Name) (xs ys : Bag) : MetaM Bag :=
  xs.filterMapM fun c => do
    let some d ← lookup ys c.toWeights | return none
    return some { c with proof := ← mkAppM n #[c.proof, d.proof] }

def compose (n : Name) (xs ys : Bag) (action : Bool := false) : MetaM Bag := do
  let mut cs := #[]
  for x in xs do
    for y in ys do
      if ← matchesDefEq x.w y.z then
        let weights := Weights.mk x.z (if action then x.z else y.w)
        cs := cs.push (Cert.mk weights (← mkAppM n #[x.proof, y.proof]))
  dedup cs

def dagger (xs : Bag) : MetaM Bag :=
  xs.mapM fun x => do
    let (w, hw) ← dual x.w
    let (z, hz) ← dual x.z
    return ⟨⟨w, z⟩, ← mkAppM ``adj #[x.proof, hw, hz]⟩

structure Context where
  seeds : Array (Node × Cert)
  checkpoints : Array Key

structure Result where
  /-- Costs derived structurally in terms of children's final costs. -/
  derived : Bag
  /-- Also include seeds; use actual wnorm/bdNorm if checkpoint. -/
  final : Bag
  deriving Inhabited

abbrev BuildM := ReaderT Context <| StateRefT (Std.HashMap Node Result) MetaM

def finish (a : Node) (ds : Bag) : BuildM Result := do
  let ctx ← read
  let src ← ctx.seeds.filterMapM fun (b, c) => do
    return if ← a.same b then some c else none
  let mut final ← dedup src
  for c in ds do
    if (← lookup final c.toWeights).isSome then continue
    let reset ← ctx.checkpoints.anyM fun k => a.same k.node <&&> k.weights.same c.toWeights
    if reset then
      final := final.push (← ofSeed ⟨a, c.toWeights⟩ (← c.seed a.kind))
    else final := final.push c
  return ⟨ds, final⟩

inductive Mode
  | arr
  | op
  | mat
  deriving BEq

def Mode.pick (m : Mode) (a o t : Name) : Name :=
  match m with | .arr => a | .op => o | .mat => t

partial def build (a : Node) : BuildM Result := do
  if let some r := (← get)[a]? then return r
  withIncRecDepth do
    checkSystem "wprice"
    let m := if a.kind == .arr then Mode.arr else Mode.op
    let r ← finish a (← derive m a.expr)
    modify (·.insert a r)
    return r
where
  child (m : Mode) (e : Expr) : BuildM Bag := do
    let x ← match m with
      | .arr => pure ⟨Family.arr, head e⟩
      | .op => pure ⟨Family.op, head e⟩
      | .mat => pure ⟨Family.op, ← mkAppM ``MatOp.run #[e]⟩
    return (← build x).final
  derive (m : Mode) (e : Expr) : BuildM Bag := do
    match_expr (meta := false) e with
    | Neg.neg _ _ x =>
      return ← unary (m.pick ``Ball.neg ``Bd.neg ``MBd.neg) (← child m x)
    | HAdd.hAdd _ _ _ _ x y =>
      return ← binary (m.pick ``Ball.add ``Bd.add ``MBd.add) (← child m x) (← child m y)
    | HSub.hSub _ _ _ _ x y =>
      return ← binary (m.pick ``Ball.sub ``Bd.sub ``MBd.sub) (← child m x) (← child m y)
    | HSMul.hSMul k _ _ _ c x =>
      if k.isConstOf ``Real then
        return ← unary (m.pick ``Ball.rsmul ``Bd.rsmul ``MBd.rsmul) (← child m x) #[c]
      if k.isConstOf ``Complex then
        return ← unary (m.pick ``Ball.smul ``Bd.smul ``MBd.smul) (← child m x) #[c]
    | DFunLike.coe _ _ _ _ t x =>
      if m == .arr then return ← compose ``Bd.ap (← child .op t) (← child .arr x) true
    | MatOp.run _ _ t =>
      if m == .op then return ← derive .mat (head t)
    | MatOp.dag _ _ t =>
      if m == .mat then return ← dagger (← child m t)
    | MatOp.mul _ _ _ u t =>
      if m == .mat then return ← compose ``MBd.mul (← child m u) (← child m t)
    | _ => pure ()
    if m == .op && e.isAppOfArity ``LinearMap.comp 21 then
      return ← compose ``Bd.comp (← child m e.appFn!.appArg!) (← child m e.appArg!)
    return #[]

/-! ## Emit hints, under the pointwise binder -/

def provePoint (p : Expr) : BuildM Expr := do
  let k ← readSeed p
  let cs := (← build k.node).final
  let some c ← lookup cs k.weights | do
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice] "Derived: {← cs.mapM (fun c => inferType c.proof)}"
    throwError "wprice: could not derive {p}"
  c.seed k.node.kind

def normFacts (k : Key) : BuildM (Array Expr) := do
  let pos ←
    if k.node.kind == .arr then mkAppM ``wnorm_nonneg #[k.weights.z, k.node.expr]
    else mkAppM ``opNonneg #[k.weights.w, k.weights.z, k.node.expr]
  let some c ← lookup (← build k.node).derived k.weights | return #[pos]
  let n := if k.node.kind == .arr then ``Ball.wnorm_le else ``Bd.bdNorm_le
  return #[pos, ← mkAppM n #[c.proof]]

def pairFacts (x y : Expr) : BuildM (Array Expr) := do
  let xs ← build ⟨.arr, head x⟩
  let ys ← build ⟨.arr, head y⟩
  xs.final.filterMapM fun c => do
    let (w, h) ← dual c.z
    let some d ← lookup ys.final ⟨w, w⟩ | return none
    return some (← mkAppM ``corr #[c.proof, d.proof, h])

def facts (atom : Expr) : BuildM (Array Expr) := do
  if let some k := readNorm? atom then return ← normFacts k
  let_expr Norm.norm _ _ z := atom | return #[]
  let_expr pair _ x y := head z | return #[]
  pairFacts x y

/-! ## Eventual facts -/

structure Seeds where
  conj : Expr
  size : Nat

def packSeeds (hs : Array Expr) : MetaM Seeds := do
  let conj ← hs.foldrM (init := mkConst ``seedTrue) fun h g => mkAppM ``seedAnd #[h, g]
  return ⟨conj, hs.size⟩

def unpack (n : Nat) (h : Expr) : MetaM (Array (Node × Cert)) := do
  let mut tail := h
  let mut seeds := #[]
  for _ in [:n] do
    let first := Expr.proj ``And 0 tail
    tail := Expr.proj ``And 1 tail
    let k ← readSeed (← inferType first)
    seeds := seeds.push (k.node, ← ofSeed k first)
  return seeds

/-- Lift pointwise proofs under all seeds. -/
def pointwise (seeds : Seeds) (atoms : Array Expr)
    (derive : Expr → BuildM (Array Expr)) : MetaM (Array Expr) := do
  let p := (← inferType seeds.conj).appArg!
  withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i =>
    withLocalDeclD `h (mkApp p i) fun h => do
      let ctx := {
        seeds := ← unpack seeds.size h
        checkpoints := atoms.filterMap (fun a => readNorm? (a.instantiate1 i)) : Context }
      let (proofs, _) ← ((derive i).run ctx).run {}
      proofs.mapM fun proof => do
        let q ← inferType proof
        if q.hasAnyFVar (· == h.fvarId!) then throwError "wprice: dependent proof type"
        mkAppM ``seedImp #[← mkLambdaFVars #[i] q, seeds.conj, ← mkLambdaFVars #[i, h] proof]

def proveSeed (seeds : Seeds) (goal : Expr) : MetaM Expr := do
  let_expr Ev p := goal | throwError "wprice: expected Ev, not {goal}"
  let proofs ← pointwise seeds #[] fun i => return #[← provePoint (mkApp p i)]
  return proofs[0]!

/-! ## Call price

Inspect tokens (numeric atoms) for weighted norms and pairings, yielding
eventual estimates as price hints. Iterate on new tokens. -/

def saturate (seeds : Seeds) (p : Problem) : MetaM Problem := do
  let mut p := p
  let mut seen : Std.HashSet Expr := {}
  repeat
    checkSystem "wprice"
    let mut new := #[]
    for token in p.tokens do
      if token.kind == .r && !seen.contains token.atom then
        new := new.push token.body
        seen := seen.insert token.atom
    if new.isEmpty then break
    let facts ← pointwise seeds (p.tokens.map (·.body)) fun i =>
      new.flatMapM fun a => facts (a.instantiate1 i)
    if facts.isEmpty then break
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice] "Emitted: {← facts.mapM inferType}"
    p ← p.add facts
  return p

def proveNumeric (seeds : Seeds) (target : Expr) (hs : Array Expr) : MetaM Expr := do
  if target.isConstOf ``True then return mkConst ``True.intro
  Auction.prove target hs { priceOptions with
    pointHook := Grow.vecHook
    backend := fun p => do priceOptions.backend (← saturate seeds p) }

/-- Core tactic. Caller supplies a goal type and hint proofs. -/
public def prove (target : Expr) (hints : Array Expr) : MetaM Expr := withNewMCtxDepth do
  let target ← instantiateMVars target
  unless ← isProp target do throwError "wprice: expected proposition"
  let mut hs := #[]
  let mut seeds := #[]
  for h in hints do
    let h ← instantiateMVars h
    let p ← instantiateMVars (← inferType h)
    unless ← isProp p do throwError "wprice: expected proof, not {h}"
    if let some e ← split? p then
      let both ← mkAppM ``Iff.mp #[e, h]
      seeds := seeds.push (Expr.proj ``And 0 both)
      hs := hs.push (Expr.proj ``And 1 both)
    else hs := hs.push h
  let pack ← packSeeds seeds
  if let some e ← split? target then
    let both := (← inferType e).appArg!
    let fit ← proveSeed pack both.appFn!.appArg!
    let cost ← proveNumeric pack both.appArg! hs
    mkAppM ``Iff.mpr #[e, ← mkAppM ``And.intro #[fit, cost]]
  else proveNumeric pack target hs

open Elab Tactic

/-- Like `price`, supporting array/operator norm estimates. See module doc. -/
scoped elab &"wprice" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `wprice fun target _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    prove target hints

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice
