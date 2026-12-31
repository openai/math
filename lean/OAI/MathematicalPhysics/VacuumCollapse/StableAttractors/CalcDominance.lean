module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs

/-!
# Dominance tactic

Reduces finite systems of dominance comparisons to (real) arithmetic.

* Parse comparisons; convert to log-size relations at various resolutions.
* Mark expressions bottom-up (`Ink` records a symbolic log-magnitude across
  resolutions). Add clauses e.g. triangle inequalities, understood jointly
  across resolutions. Exact products need no clauses since the log just adds.
* Finish the resulting numeric problem with `price`.

For future modifications:

* Assumes canonical notation/instances (as for `price`), e.g. from
  `Ev (x ≤ y)` for reals the proof generator assumes ordinary real `≤`.
  Relies on kernel checking generated terms.
* Open expressions: a hyper sequence is represented by its body with
  index `.bvar 0` during traversals; inferred types like `Node.space`
  can therefore be open too. Close before using `inferType`, `isDefEq`,
  etc. We use `Expr` `==` (ignoring binder annotations) for memoization.
* Some internals shared with Calc.VDom, particularly `gather`, `tidy`
  and `makePlan`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
section
namespace Dominance

public section

theorem epoch_ratio [Epoch] : Ratio Ep.H Ep.K :=
  ⟨Ep.a, Ep.a_pos, Real.log_rpow Ep.K.pos _⟩

theorem ev_not_le (x y : ℋ ℝ) (h : ¬ Ev (x ≤ y)) : Ev (y < x) :=
  (Ev.not_iff.mpr h).mono fun e => lt_of_not_ge e

theorem ev_not_lt (x y : ℋ ℝ) (h : ¬ Ev (x < y)) : Ev (y ≤ x) :=
  (Ev.not_iff.mpr h).mono fun e => le_of_not_gt e

theorem plusPos (x : ℝ) (h : 0 < x) : Plus x := Plus.of_fixed x h.le

end

meta section
open Lean Meta
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance

def real : Expr := mkConst ``Real
def cur : Expr := mkConst ``Cur
def hyper (body : Expr) := mkLambda `i .instImplicit cur body
def bodyOf (x : Expr) := (mkApp x (.bvar 0)).headBeta

def Delta? (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let .defnInfo c ← getConstInfo n | return none
  return some <| mkAppN (c.value.instantiateLevelParams c.levelParams us) e.getAppArgs

/-- Some head reductions (not necessarily to a fixed point). -/
partial def expose (cfg : Price.Config) (e : Expr) : MetaM Expr := withIncRecDepth do
  Core.checkSystem "dominance"
  let e := e.consumeMData.headBeta.consumeMData
  match e.getAppFn with
  | .mdata _ f => return ← expose cfg (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => return ← expose cfg (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .fvar i =>
    if cfg.zeta then
      if let some v := (← i.getDecl).value? then
        return ← expose cfg (mkAppN (← instantiateMVars v) e.getAppArgs)
  | .const n _ =>
    if cfg.unfoldTags && Price.unfoldAttr.hasTag (← getEnv) n then
      if let some e ← Delta? e then return ← expose cfg e
  | _ => pure ()
  return e

/-- Align syntax by ascribing the given (defeq) proposition to a proof. -/
def asProp (p pf : Expr) : Expr := mkApp2 (mkConst ``id [.zero]) p pf

/-! ## Select comparisons -/

inductive Level
  | bottom
  | gauge (g : Expr)
  | scale (k : Expr)
  | deep (k : Expr)
  deriving BEq

def Level.cone : Level → Expr
  | .bottom => mkConst ``fine
  | .gauge g => mkApp (mkConst ``StableAttractors.Dominance.gauge) g
  | .scale k => mkApp (mkConst ``byScale) k
  | .deep k => mkApp (mkConst ``coarse) k

def levelOfGauge (cfg : Price.Config) (g : Expr) : MetaM Level := do
  let g ← expose cfg g
  let g ← withReducible <| whnf g
  if g.isConstOf ``Gauge.ordinary then return .bottom
  if g.isAppOf ``Scale.g || g.isAppOf ``Gauge.byScale then return .scale (← expose cfg g.appArg!)
  return .gauge g

inductive Sense | yes | no | notBoth deriving BEq

inductive Kind
  | relation (l : Level) (s : Sense)
  | eq | ne | le | lt
  deriving Inhabited

/-- Proof of a comparison between `x` and `y`:

* `.relation l s`: `Rel l.cone x y` (yes), its negation (no), or negation
  of the conjunction of it and its reverse (notBoth)
* `.eq`: `Ev (x = y)`; likewise ne/le/lt

At first the sequences are expressions; later, node indices. -/
structure Input (α : Type) where
  kind : Kind
  x : α
  y : α
  pf : Expr

structure Gather where
  inputs : Array (Input Expr) := #[]
  arith : Array Expr := #[]  -- proofs to give price directly (e.g. on exponents)
  plusFixed : Array (Expr × Expr) := #[] -- fixed real and proof of Plus

abbrev GatherM := StateRefT Gather MetaM

def input (k : Kind) (x y pf : Expr) : GatherM Unit :=
  modify fun s => { s with inputs := s.inputs.push ⟨k, x, y, pf⟩ }

def elimNotNot (p pf : Expr) : Expr := mkApp2 (mkConst ``Classical.byContradiction) p pf

/-- Given `p ↔ q` and `p`, get `q`. If neg, given instead `p ↔ q` and `¬p`, get `¬q`. -/
def transferIff (neg : Bool) (p q iffPf pf : Expr) : Expr :=
  if neg then
    mkApp4 (mkConst ``mt) q p (mkApp3 (mkConst ``Iff.mpr) p q iffPf) pf
  else mkApp4 (mkConst ``Iff.mp) p q iffPf pf

/-- Translate using one of `dom`, `bd`, etc. -/
def via (l : Level) (neg : Bool) (pf : Expr) (name : Name) (args : Array Expr) : GatherM Unit := do
  -- Need seminormed group. Otherwise unsupported.
  let some iffPf ← (observing? (mkAppM name args) : MetaM _) | return
  let iffTy ← inferType iffPf
  let q := iffTy.appArg!
  let p := iffTy.appFn!.appArg!
  let pf := transferIff neg p q iffPf pf
  let emit := fun (sense : Sense) (rel pf : Expr) => do
    unless rel.isAppOf ``Rel do throwError "dominance: expected Rel"
    input (.relation l sense) rel.appFn!.appArg! rel.appArg! pf
  match_expr q with
  | And a b =>
    if neg then emit .notBoth a pf
    else
      emit .yes a (.proj ``And 0 pf)
      emit .yes b (.proj ``And 1 pf)
  | Not a =>
    if neg then emit .yes a (elimNotNot a pf)
    else emit .no a pf
  | _ => emit (if neg then .no else .yes) q pf

/-- Like `gather`, with `Ev p` or its negation. -/
partial def gatherEv (cfg : Price.Config) (neg : Bool) (p pf : Expr) :
    GatherM Unit := withIncRecDepth do
  let body ← expose cfg (bodyOf p)
  let notCase := fun b => do
    let q := hyper b
    let iffPf := mkApp (mkConst ``Ev.not_iff) q
    let p := mkApp (mkConst ``Ev) p
    let r := mkApp (mkConst ``Ev) q
    let pf := transferIff neg p (mkNot r) iffPf pf
    gatherEv cfg (!neg) q (if neg then elimNotNot r pf else pf)
  let order := fun (strict : Bool) (t x y : Expr) => do
    if t.hasLooseBVars then return
    unless ← isDefEq t real do return
    let x := hyper x
    let y := hyper y
    if neg then
      input (if strict then .le else .lt) y x
        (mkApp3 (mkConst (if strict then ``ev_not_lt else ``ev_not_le)) x y pf)
    else input (if strict then .lt else .le) x y pf
  match_expr body with
  | Eq _ x y =>
    if neg then
      let f ← mkAppM ``Iff.mpr #[mkApp (mkConst ``Ev.not_iff) p]
      input .ne (hyper x) (hyper y) (mkApp f pf)
    else input .eq (hyper x) (hyper y) pf
  | LE.le t _ x y => order false t x y
  | LT.lt t _ x y => order true t x y
  | GE.ge t _ x y => order false t y x
  | GT.gt t _ x y => order true t y x
  | c@Ne t x y =>
    notCase (mkApp3 (mkConst ``Eq c.constLevels!) t x y)
  | Not b => notCase b
  | _ => pure ()

/-- Gather inputs, given a proof of `p`, or of `¬p` if `neg`.
We also scan non-proof hypotheses: `p` needn't be a proposition in the positive case. -/
partial def gather (cfg : Price.Config) (neg : Bool) (p pf : Expr) :
    GatherM Unit := withIncRecDepth do
  let p ← expose cfg p
  let arith := fun (t : Expr) => do
    if t.isConstOf ``Real || t.isConstOf ``Nat || t.isConstOf ``Int then
      modify fun s => { s with arith := s.arith.push pf }
  let order := fun (strict : Bool) (t x y : Expr) => do
    arith t
    if neg || !t.isConstOf ``Real then return
    if x.isAppOfArity ``OfNat.ofNat 3 && x.appFn!.appArg!.rawNatLit? == some 0 then
      let plus := mkApp2 (mkConst (if strict then ``plusPos else ``Plus.of_fixed)) y pf
      modify fun s => { s with plusFixed := s.plusFixed.push (y, plus) }
  match_expr p with
  | Not q =>
    if neg then gather cfg false q (elimNotNot q pf)
    else gather cfg true q pf
  | And a b =>
    if !neg then
      gather cfg false a (.proj ``And 0 pf)
      gather cfg false b (.proj ``And 1 pf)
  | Ev q => gatherEv cfg neg q pf
  | Gauge.Dom _ _ g x y => via (← levelOfGauge cfg g) neg pf ``dom #[g, x, y]
  | Scale.Bd _ _ k a x => via (.scale (← expose cfg k)) neg pf ``bd #[k, a, x]
  | Scale.Lo _ _ k a x => via (.scale (← expose cfg k)) neg pf ``lo #[k, a, x]
  | Scale.Mag _ _ k a x => via (.scale (← expose cfg k)) neg pf ``mag #[k, a, x]
  | Scale.Modt _ _ k x => via (.deep (← expose cfg k)) neg pf ``modt #[k, x]
  | Scale.Negl _ _ k x => via (.deep (← expose cfg k)) neg pf ``negl #[k, x]
  | LE.le t _ x y => order false t x y
  | LT.lt t _ x y => order true t x y
  | GE.ge t _ x y => order false t y x
  | GT.gt t _ x y => order true t y x
  | Eq t _ _ => arith t
  | Ne t _ _ => arith t
  | _ =>
    let some n := p.getAppFn.constName? | return
    if n == `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Fine || (← isReducible n) then
      if let some p ← Delta? p then
        gather cfg neg p pf

def gatherAll (cfg : Price.Config) (neg : Expr) (extra : Array Expr) : MetaM Gather := do
  let scan : GatherM Unit := do
    gather cfg false (← inferType neg) neg
    for h in extra do gather cfg false (← instantiateMVars (← inferType h)) h
    unless cfg.only do
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.toExpr == neg then continue
        let p ← instantiateMVars d.type
        unless p.hasExprMVar do gather cfg false p d.toExpr
  return (← scan.run {}).2

abbrev NormM := StateRefT (Std.HashMap Expr Expr) MetaM

@[inline] def memoNorm (e : Expr) (k : Expr → NormM Expr) : NormM Expr := do
  if let some x := (← get)[e]? then return x
  let x ← withIncRecDepth (k e)
  modify (·.insert e x)
  return x

/-- Normalize β-redexes and tagged definitions inside the expressions we
analyze. In particular higher-order rules applied to sequences often leave
β-redexes inside leaves. -/
partial def tidy (cfg : Price.Config) (e : Expr) : NormM Expr := memoNorm e fun e => do
  let t ← expose cfg e
  if t != e then return ← tidy cfg t
  if !e.isApp then return ← e.traverseChildren (tidy cfg)
  let f := e.getAppFn
  -- A constant or fvar head has already been processed by expose
  let f ← if f.isConst || f.isFVar then pure f else tidy cfg f
  return mkAppN f (← e.getAppArgs.mapM (tidy cfg))

def Gather.clean (g : Gather) (cfg : Price.Config) : NormM Gather := do
  let tc := tidy cfg
  let inputs ← g.inputs.mapM fun h => do
    let k ← match h.kind with
      | .relation (.gauge x) s => pure (Kind.relation (.gauge (← tc x)) s)
      | .relation (.scale x) s => pure (.relation (.scale (← tc x)) s)
      | .relation (.deep x) s => pure (.relation (.deep (← tc x)) s)
      | k => pure k
    -- Reduce β after opening the sequence lambda as well
    pure ⟨k, hyper (← tc (bodyOf h.x)), hyper (← tc (bodyOf h.y)), h.pf⟩
  let plusFixed ← g.plusFixed.mapM fun (x, pf) => return (← tc x, pf)
  let arith ← g.arith.mapM fun pf => do
    let t ← instantiateMVars (← inferType pf)
    let t' ← tc t
    if t == t' then return pf
    return asProp t' pf
  return { inputs, plusFixed, arith }

/-! ## Pointwise expression DAG

Build nodes in topological order: indices in `Op` refer only to preceding nodes.
`Op` is just a hint, e.g. to try `Mark.mul` (whether this works depends on types).
Only share nodes within a bucket — same operation, same children (*indices*),
same exponent etc.; atom buckets by head symbol, no expensive defeq on atoms
by default. -/

inductive Op where
  | atom (head : Name)
  | scale (k : Expr)
  | num (n : Nat)
  | imag
  | norm (x : Nat) | neg (x : Nat) | inv (x : Nat)
  | sqrt (x : Nat) | exp (x : Nat)
  | fst (x : Nat) | snd (x : Nat)
  | ofReal (x : Nat) | bar (x : Nat)
  | add (x y : Nat) | sub (x y : Nat)
  | mul (x y : Nat) | smul (x y : Nat) | div (x y : Nat)
  | max (x y : Nat) | min (x y : Nat)
  | prod (x y : Nat)
  | pow (x : Nat) (p : Expr)
  | zpow (x : Nat) (p : Expr)
  | rpow (x : Nat) (p : Expr)
  deriving Inhabited, BEq, Hashable

structure Node where
  seq : Expr     -- lambda, `hyper e`
  space : Expr   -- type of e; like e, may have index bvar
  op : Op
  real : Bool
  deriving Inhabited

structure Dag where
  nodes : Array Node := #[]
  memo : Std.HashMap Expr Nat := {}
  byOp : Std.HashMap Op (List Nat) := {}

def Dag.insert (d : Dag) (e : Expr) (n : Node) : Dag :=
  let i := d.nodes.size
  ⟨d.nodes.push n, d.memo.insert e i, d.byOp.insert n.op (i :: d.byOp.getD n.op [])⟩

partial def parse (cfg : Price.Config) (body : Expr) : StateRefT Dag MetaM Nat := withIncRecDepth do
  let e ← expose cfg body
  if let some i := (← get).memo[e]? then return i
  let seq := hyper e
  let ty ← inferType seq
  let space := ty.bindingBody!
  let isReal := space.isConstOf ``Real
  let parse := parse cfg
  let atomic : Op := .atom (e.getAppFn.constName?.getD
    (e.getAppFn.fvarId?.map FVarId.name |>.getD .anonymous))
  let unary := fun (op : Nat → Op) x => do return op (← parse x)
  let binary := fun (op : Nat → Nat → Op) x y => do return op (← parse x) (← parse y)
  let op ← match_expr e with
    | Scale.val k i =>
      let k ← expose cfg k
      pure (if i.isBVar && !k.hasLooseBVars then .scale k else atomic)
    | OfNat.ofNat _ n _ => pure ((n.rawNatLit?.map Op.num).getD atomic)
    | Complex.I => pure .imag
    | Norm.norm _ _ x => unary .norm x
    | abs _ _ _ x =>
      if isReal then unary .norm x else pure atomic
    | Neg.neg _ _ x => unary .neg x
    | Inv.inv _ _ x => unary .inv x
    | Real.sqrt x => unary .sqrt x
    | Real.exp x => unary .exp x
    | Prod.fst _ _ x => unary .fst x
    | Prod.snd _ _ x => unary .snd x
    | Complex.ofReal x => unary .ofReal x
    | DFunLike.coe _ _ _ _ f x =>
      if space.isConstOf ``Complex && f.isAppOf ``starRingEnd then unary .bar x
      else pure atomic
    | Star.star _ _ x =>
      if space.isConstOf ``Complex then unary .bar x else pure atomic
    | HAdd.hAdd _ _ _ _ x y => binary .add x y
    | HSub.hSub _ _ _ _ x y => binary .sub x y
    | HMul.hMul _ _ _ _ x y => binary .mul x y
    | HSMul.hSMul _ _ _ _ x y => binary .smul x y
    | HDiv.hDiv _ _ _ _ x y => binary .div x y
    | Max.max _ _ x y => binary .max x y
    | Min.min _ _ x y => binary .min x y
    | Prod.mk _ _ x y => binary .prod x y
    | HPow.hPow _ t _ _ x p =>
      let p ← expose cfg p
      if p.hasLooseBVars then pure atomic
      else if t.isConstOf ``Nat then pure (.pow (← parse x) p)
      else if t.isConstOf ``Int then pure (.zpow (← parse x) p)
      else if isReal && t.isConstOf ``Real then pure (.rpow (← parse x) p)
      else pure atomic
    | _ => pure atomic
  let d ← get
  if cfg.defeq || !(op matches .atom _) then
    for i in d.byOp.getD op [] do
      if ← isDefEq seq d.nodes[i]!.seq then
        set { d with memo := d.memo.insert e i }
        return i
  let i := d.nodes.size
  set <| d.insert e ⟨seq, space, op, isReal⟩
  return i

def mkDag (cfg : Price.Config) (inputs : Array (Input Expr)) :
    MetaM (Array (Input Nat) × Dag) :=
  StateRefT'.run (inputs.mapM fun h => do
    return ⟨h.kind, ← parse cfg (bodyOf h.x), ← parse cfg (bodyOf h.y), h.pf⟩) {}

/-! ## Layer selection

At which resolutions should we "read" the logs? We'd like at least every level
with a strict (negative) comparison; then a weak comparison at a finer resolution
can transfer up, while that strict comparison transfers down. We support

* ordinary resolution, plus
* one gauge (if by a scale K: also "deep" K; also interchangeable scales Ep.K
  and Ep.H).

So pick according to first non-ordinary level encountered (focus). If it's a
scale, also use this (preferring Ep.K to Ep.H) to normalize the readings
("anchor"). If only ordinary levels but expressions involve scales, we also
normalize by a scale. -/

structure Plan where
  base : Option Expr           -- scale used as base (if any)
  anchor : Expr                -- sequence used to normalize (base.val, else 1)
  layers : List (Level × Expr) -- chosen levels, with corresponding Lens terms
  extra : Array Expr -- facts for price (epoch exponents positive)

def K := mkConst ``Ep.K

def ratio? (k h : Expr) : Option Expr :=
  if k.isAppOfArity ``Ep.H 1 && h == K then
    some (mkApp (mkConst ``epoch_ratio) k.appArg!)
  else if k == K && h.isAppOfArity ``Ep.H 1 then
    some (mkApp3 (mkConst ``ratio_symm) h k (mkApp (mkConst ``epoch_ratio) h.appArg!))
  else none

def below? (c d : Level) : Option Expr := do
  if c == d then return mkApp (mkConst ``below_id) c.cone
  match c, d with
  | .bottom, _ => return mkApp (mkConst ``fine_below) d.cone
  | .scale k, .scale h => return mkApp3 (mkConst ``below_byScale) k h (← ratio? k h)
  | .deep k, .deep h => return mkApp3 (mkConst ``below_coarse_ratio) k h (← ratio? k h)
  | .scale k, .deep h =>
    let last := mkApp (mkConst ``below_coarse) h
    if k == h then return last
    let first := mkApp3 (mkConst ``below_byScale) k h (← ratio? k h)
    return mkApp5 (mkConst ``below_trans) c.cone (Level.scale h).cone d.cone first last
  | _, _ => none

def basicLens (l : Level) : Level × Expr :=
  (l, mkApp (mkConst ``Lens.basic) l.cone)

def makePlan (inputs : Array (Input Nat)) (d : Dag) : MetaM Plan := do
  let levels := inputs.toList.filterMap fun h =>
    if let .relation l s := h.kind then some (l, s != .yes) else none
  let focus := levels.findSome? fun (l, _) => if l == .bottom then none else some l
  let strictFine := levels.contains (.bottom, true)
  let strictDeep := levels.any fun (l, s) => s && (l matches .deep _)
  let one ← mkNumeral real 1
  if let some (.gauge g) := focus then
    return ⟨none, hyper one,
      basicLens (.gauge g) :: (if strictFine then [basicLens .bottom] else []), #[]⟩
  let scales₁ := levels.filterMap fun
    | (.scale k, _) | (.deep k, _) => some k
    | _ => none
  let scales := scales₁ ++ d.nodes.toList.filterMap fun n =>
    if let .scale k := n.op then some k else none
  let some k := scales.head? | return ⟨none, hyper one, [basicLens .bottom], #[]⟩
  let k := if k.isAppOf ``Ep.H && scales.contains K then K else k
  let fineL := (Level.bottom, mkApp (mkConst ``Lens.mainFine) k)
  let mainL := (Level.scale k, mkApp (mkConst ``Lens.main) k)
  let deepL := (Level.deep k, mkApp (mkConst ``Lens.deep) k)
  let layers :=
    if focus.isNone then [fineL]
    else mainL :: ((if strictDeep then [deepL] else []) ++ (if strictFine then [fineL] else []))
  let extra :=
    if k == K then
      (scales.eraseDups.filterMap fun h =>
        if h.isAppOfArity ``Ep.H 1 then some (mkApp (mkConst ``Ep.a_pos) h.appArg!)
        else none).toArray
    else #[]
  return ⟨k, mkApp (mkConst ``Scale.val) k, layers, extra⟩

inductive BatchMode | coarser | finer | onlyCoarser

/-- Conjunction of applicable lenses. For negative constraints we take
both directions without duplication: finer (including equal) lenses
with strict comparison, strictly coarser lenses with weak comparison. -/
def Plan.batch (p : Plan) (l : Level) (mode : BatchMode := .coarser) : Expr := Id.run do
  let rel := if mode matches .finer then ``Finer else ``Coarser
  let ok := mkApp2 (mkConst rel) p.anchor l.cone
  let mut out := none
  for (d, lens) in p.layers.reverse do
    let pf? := match mode with
      | .coarser => below? l d
      | .finer => below? d l
      | .onlyCoarser => if (below? d l).isSome then none else below? l d
    let some pf := pf? | continue
    let batch := mkApp4 (mkConst ``Batch.single) p.anchor ok lens pf
    out := some
      (if let some b := out then mkApp4 (mkConst ``Batch.both) p.anchor ok batch b else batch)
  return out.getD (mkApp2 (mkConst ``Batch.none) p.anchor ok)

/-! ## Nonnegativity propagation -/

def Dag.seq (d : Dag) (i : Nat) := d.nodes[i]!.seq

abbrev Proofs := Array (Option Expr)

def req (p : Proofs) (i : Nat) : MetaM Expr :=
  if let some e := p[i]! then pure e else failure

/-- Given a `Plus x` or `Mark x _` proof, check `x` matches the parsed term.
Align syntax for later unification. -/
def align (n : Node) (pf : Expr) : MetaM Expr := do
  let check := fun (x t : Expr) => do
    if x == n.seq then return pf
    unless ← withTransparency .default <| isDefEq x n.seq do failure
    return asProp t pf
  let .app f a ← inferType pf | failure
  if f.isAppOf ``Plus then return ← check a (mkApp f n.seq)
  let .app mark x := f | failure
  check x (mkApp2 mark n.seq a)

def plusNode (g : Gather) (d : Dag) (plus : Proofs) (n : Node) : MetaM Expr := do
  if !n.real then failure
  if !g.plusFixed.isEmpty && !n.seq.bindingBody!.hasLooseBVars then
    if let some (_, pf) := g.plusFixed.find? (fun v => v.1 == n.seq.bindingBody!) then return pf
  let h := req plus
  let v := d.seq
  match n.op with
  | .num 0 => return mkConst ``Plus.zero
  | .num 1 => return mkConst ``Plus.one
  | .num k => return mkApp (mkConst ``Plus.of_nat) (mkRawNatLit k)
  | .scale k => mkAppM ``Plus.scale #[k]
  | .norm i => mkAppM ``Plus.norm #[v i]
  | .sqrt i => mkAppM ``Plus.sqrt #[v i]
  | .exp i => mkAppM ``Plus.exp #[v i]
  | .add i j => mkAppM ``Plus.add #[← h i, ← h j]
  | .mul i j => mkAppM ``Plus.mul #[← h i, ← h j]
  | .div i j => mkAppM ``Plus.div #[← h i, ← h j]
  | .min i j => mkAppM ``Plus.min #[← h i, ← h j]
  | .inv i => mkAppM ``Plus.inv #[← h i]
  | .max i j =>
    if plus[i]!.isSome then mkAppM ``Plus.max_left #[← h i, v j]
    else mkAppM ``Plus.max_right #[← h j, v i]
  | .pow i k =>
    if let some m := k.nat? then
      if m % 2 == 0 then return ← mkAppM ``Plus.powEven #[v i, mkRawNatLit (m/2)]
    mkAppM ``Plus.pow #[← h i, k]
  | .zpow i k => mkAppM ``Plus.zpow #[← h i, k]
  | .rpow i k => mkAppM ``Plus.rpow #[← h i, k]
  | _ => failure

/-- Infer `Plus` bottom-up. Repeat as long as edges (given `Ev` comparisons)
add a new such fact. -/
def signPass (g : Gather) (inputs : Array (Input Nat)) (d : Dag) : MetaM Proofs := do
  let mut plus := Array.replicate d.nodes.size none
  let mut edges : Array (Nat × Nat × (Expr → Expr)) := #[]
  for h in inputs do
    if !d.nodes[h.x]!.real || !d.nodes[h.y]!.real then continue
    let x := d.seq h.x
    let y := d.seq h.y
    let mk := fun f p => mkApp4 (mkConst f) x y p h.pf
    match h.kind with
    | .le => edges := edges.push (h.x, h.y, mk ``Plus.le)
    | .lt => edges := edges.push (h.x, h.y, mk ``Plus.lt)
    | .eq =>
      edges := edges.push (h.x, h.y, mk ``Plus.eq)
      edges := edges.push (h.y, h.x, mk ``Plus.eq_rev)
    | _ => pure ()
  repeat
    Core.checkSystem "dominance"
    for i in [:plus.size] do
      if plus[i]!.isNone then
        let n := d.nodes[i]!
        let p ← observing? do align n (← plusNode g d plus n)
        plus := plus.set! i p
    let mut changed := false
    for (i, j, t) in edges do
      if plus[j]!.isSome then continue
      let some p := plus[i]! | continue
      plus := plus.set! j (t p)
      changed := true
    if !changed then break
  return plus

/-! ## Marking terms -/

/-- Proofs of `Mark` for each node, or none if unsupported.
Non-raw nodes marked "exactly" based on their operation, e.g. adding the
logs in a product; raw nodes marked atomically (if at all). -/
structure Marks where
  pf : Proofs := #[]
  raw : Array Bool := #[]

def exactNode (p : Plan) (plus : Proofs) (m : Marks) (n : Node) : MetaM Expr := do
  let r := p.anchor
  let h := req m.pf
  match n.op with
  | .num 0 => mkAppOptM ``Mark.zero #[r, hyper n.space, none]
  | .num k =>
    unless n.real || n.space.isConstOf ``Complex do failure
    let pf ←
      if k == 1 then mkAppM ``Mark.one #[r]
      else mkAppM ``Mark.fixedReal #[r, ← mkNumeral real k]
    if n.real then return pf
    mkAppM ``Mark.ofReal #[pf]
  | .scale k =>
    if p.base == some k then mkAppM ``Mark.anchor #[k]
    else if p.base == some K && k.isAppOfArity ``Ep.H 1 then
      mkAppM ``Mark.rpow #[← mkAppM ``Mark.anchor #[K], ← mkAppM ``Plus.scale #[K],
        mkApp (mkConst ``Ep.a) k.appArg!]
    else failure
  | .neg i => mkAppM ``Mark.neg #[← h i]
  | .inv i => mkAppM ``Mark.inv #[← h i]
  | .ofReal i => mkAppM ``Mark.ofReal #[← h i]
  | .norm i => mkAppM ``Mark.norm #[← h i]
  | .mul i j => mkAppM ``Mark.mul #[← h i, ← h j]
  | .div i j => mkAppM ``Mark.div #[← h i, ← h j]
  | .smul i j => mkAppM ``Mark.smul #[← h i, ← h j]
  | .sqrt i => mkAppM ``Mark.sqrt #[← h i, ← req plus i]
  | .pow i k =>
    if let some (n+1) := k.nat? then mkAppM ``Mark.powSucc #[← h i, mkRawNatLit n]
    else mkAppM ``Mark.pow #[← h i, k]
  | .zpow i k => mkAppM ``Mark.zpow #[← h i, k]
  | .rpow i k => mkAppM ``Mark.rpow #[← h i, ← req plus i, k]
  | .bar i => mkAppM ``Mark.conjComplex #[← h i]
  | .imag => mkAppM ``Mark.I #[r]
  | _ => failure

def markPass (p : Plan) (d : Dag) (plus : Proofs) : MetaM Marks := do
  let mut m := {}
  for n in d.nodes do
    let exact? ← observing? do align n (← exactNode p plus m n)
    let pf ← if exact?.isSome then pure exact? else observing? do
      let x := n.seq.bindingBody!
      if x.hasLooseBVars then mkAppM ``Mark.atom #[p.anchor, n.seq]
      else if n.real then mkAppM ``Mark.fixedReal #[p.anchor, x]
      else mkAppM ``Mark.fixed #[p.anchor, x]
    m := ⟨m.pf.push pf, m.raw.push exact?.isNone⟩
  return m

/-! ## Clauses

Generate facts about symbolic sizes, both from inputs and from operations
(e.g. triangle inequality for an addition node). We may drop facts if
the rules aren't applicable (missing instances, unification failure, etc.). -/

def nodeClauses (d : Dag) (plus : Proofs) (m : Marks) (w : Expr) (k : Nat) :
    MetaM (Array Expr) := do
  if !m.raw[k]! then return #[]
  let h := req m.pf
  let v := d.seq
  let t ← h k
  let pf ← match d.nodes[k]!.op with
    | .max i j =>
      let mut hs := #[← mkAppM ``Clause.maxUpper #[w, ← h i, ← h j, t]]
      if let some hi := plus[i]! then
        hs := hs.push (← mkAppM ``Clause.maxLowerLeft #[w, ← h i, v j, t, hi])
      if let some hj := plus[j]! then
        hs := hs.push (← mkAppM ``Clause.maxLowerRight #[w, v i, ← h j, t, hj])
      return hs
    | .add i j =>
      if plus[i]!.isSome && plus[j]!.isSome then
        mkAppM ``Clause.addPlus #[w, ← h i, ← h j, t, ← req plus i, ← req plus j]
      else mkAppM ``Clause.add #[w, ← h i, ← h j, t]
    | .mul i j => mkAppM ``Clause.mul #[w, ← h i, ← h j, t]
    | .sub i j => mkAppM ``Clause.sub #[w, ← h i, ← h j, t]
    | .prod i j => mkAppM ``Clause.prod #[w, ← h i, ← h j, t]
    | .min i j => mkAppM ``Clause.minPlus #[w, ← h i, ← h j, t, ← req plus k]
    | .fst i => mkAppM ``Clause.fst #[w, ← h i, t]
    | .snd i => mkAppM ``Clause.snd #[w, ← h i, t]
    | .exp i => mkAppM ``Clause.exp #[v i, t]
    | .scale s => mkAppM ``Clause.scale #[w, s, t]
    | _ => return #[]
  return #[pf]

def buildClauses (p : Plan) (d : Dag) (plus : Proofs) (m : Marks)
    (inputs : Array (Input Nat)) : MetaM (Array Expr) := do
  let w := p.batch .bottom
  let mut out := #[]
  for h in inputs do
    let some x := m.pf[h.x]! | continue
    let some y := m.pf[h.y]! | continue
    let app? ← observing? do
      match h.kind with
      | .relation l .yes => mkAppM ``Clause.bound #[p.batch l, x, y]
      | .relation l s =>
        mkAppM (if s == .no then ``Clause.strict else ``Clause.strictOne)
          #[p.batch l .onlyCoarser, p.batch l .finer, x, y]
      | .eq => mkAppM ``Clause.eq #[w, x, y]
      | .ne => mkAppM ``Clause.ne #[x, y]
      | .le => mkAppM ``Clause.order #[w, x, y, ← req plus h.x]
      | .lt => mkAppM ``Clause.orderLt #[w, x, y, ← req plus h.x]
    if let some app := app? then out := out.push (mkApp app h.pf)
  for i in [:d.nodes.size] do
    if let some hs ← observing? (nodeClauses d plus m w i) then
      out := out ++ hs
  return out

/-! ## Normalization and arithmetic -/

/-- Expose conjunctions and arithmetic hidden by backend notation.
Only reduce the indicated heads and stop on atoms. -/
partial def normalize (e : Expr) : NormM Expr := memoNorm e fun e => do
  let e := e.headBeta -- consume one head β-redex here without increasing recursion depth
  let e' := e.headBeta
  if e' != e then return ← normalize e'
  if let .forallE n d b i := e then
    if b.hasLooseBVars then return e
    return .forallE n (← normalize d) (← normalize b) i
  let f := e.getAppFn
  if let .proj n .. := f then
    unless [``Ink, ``Lens, ``Batch].contains n do return e
    let some v ← withTransparency .all (reduceProj? f)
      | throwError "dominance: failed to reduce projection {f}"
    return ← normalize (mkAppN v e.getAppArgs)
  let some n := f.constName? | return e
  if [``Ink.log, ``Ink.nz, ``Lens.unit, ``Batch.all,
      ``Clause.Big, ``Clause.Bound, ``Clause.Strict, ``Clause.Either,
      ``Clause.Sum, ``Clause.Join, ``Clause.Meet].contains n then
    let some v ← Delta? e | throwError "dominance: failed to unfold {n}"
    return ← normalize v
  if [``And, ``Or, ``LE.le, ``LT.lt, ``HAdd.hAdd, ``HMul.hMul].contains n then
    if let .app (.app g a) b := e then return mkApp2 g (← normalize a) (← normalize b)
  if n == ``Neg.neg then
    if let .app g a := e then return mkApp g (← normalize a)
  return e

structure Fact where
  ty : Expr -- clause on a fixed reader
  pf : Expr -- proof wrapped in Often

def wrap (r ty : Expr) : Expr :=
  mkLambda `r .default (mkConst ``Reader) (ty.abstract #[r])

/-- Conjunction of the few relevant facts and corresponding projections from `h`.
(Repeated abstraction over `r` can be quadratic.) -/
def conjoin (r h : Expr) : List Fact → Fact × List Expr
  | [] =>
    let t := mkConst ``True
    let pf := mkApp2 (mkConst ``Often.pure) (wrap r t) (wrap r (mkConst ``True.intro))
    (⟨t, pf⟩, [])
  | [f] => (f, [h])
  | f :: rest =>
    let (g, args) := conjoin r (.proj ``And 1 h) rest
    let pf := mkApp4 (mkConst ``Often.pair) (wrap r f.ty) (wrap r g.ty) f.pf g.pf
    (⟨mkAnd f.ty g.ty, pf⟩, .proj ``And 0 h :: args)

/-- Combine only the facts used by the arithmetic proof. -/
def close (r : Expr) (facts : Array Fact) (xs : Array Expr) (proof : Expr) : Expr :=
  let fvs := collectFVars {} proof
  let used := (xs.zip facts).filter fun (x, _) => fvs.fvarSet.contains x.fvarId!
  let (all, args) := conjoin r (.bvar 0) (used.map Prod.snd).toList
  -- Derive False from all these facts at a common reader
  let body := proof.replaceFVars (used.map Prod.fst) args.toArray
  let k := wrap r (mkLambda `h .default all.ty body)
  mkApp3 (mkConst ``Often.reject) (wrap r all.ty) all.pf k

def finish (cfg : Price.Config) (clauses arith : Array Expr) : MetaM Expr :=
  withLocalDeclD `r (mkConst ``Reader) fun r => do
    -- Coarse guard on depth of local context extension and conjunction (see `close`).
    if clauses.size > 1024 then throwError "dominance: too many clauses"
    let prep : NormM (Array Fact) := clauses.mapM fun pf => do
      let ty ← inferType pf
      return ⟨← normalize (mkApp ty.appArg! r), pf⟩
    let facts ← prep.run' {}
    withLocalDeclsDND (facts.map fun f => (`h, f.ty)) fun xs => do
      for f in facts do trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance] "{f.ty}"
      let pf ← Price.prove (mkConst ``False) (xs ++ arith) { cfg with props := true, only := true }
      return close r facts xs pf

/-! ## Putting it together -/

def refute (cfg : Price.Config) (neg : Expr) (extra : Array Expr) : MetaM Expr := do
  let (clauses, arith) ← withImplicit do
    let g ← gatherAll cfg neg extra
    let g ← (g.clean cfg).run' {}
    let (inputs, d) ← mkDag cfg g.inputs
    let p ← makePlan inputs d
    let plus ← signPass g inputs d
    let m ← markPass p d plus
    pure (← buildClauses p d plus m inputs, g.arith ++ p.extra)
  finish cfg clauses arith

open Elab Tactic

public section

/-- Prove via log-linearization and price arithmetic. The `Price.Config`
option `only` means ignore local hypotheses. -/
def prove (target : Expr) (extra : Array Expr := #[]) (cfg : Price.Config := {}) : MetaM Expr :=
  withNewMCtxDepth do
    let p ← instantiateMVars target
    if p.hasExprMVar then throwError "metavariables in goal"
    unless ← isProp p do throwError "expected proposition"
    let extra ← extra.mapM instantiateMVars
    if extra.any (·.hasExprMVar) then throwError "metavariables in extra facts"
    let pf ← withLocalDeclD `h (mkNot p) fun h => do
      let pf ← refute cfg h extra
      return elimNotNot p (← mkLambdaFVars #[h] pf)
    let pf ← instantiateMVars pf
    if ← hasAssignableMVar pf then throwError "fresh metavariables in proof"
    let pf := ShareCommon.shareCommon pf
    if cfg.check then check pf
    return pf

def elabDominanceConfig := @Price.elabConfig

syntax dominanceTk := (&"dominance" <|> &"dominance!")

/-- Tactic for asymptotic dominance inequalities, power bounds,
and comparisons that follow from them. Use `dominance [extra]` or
`dominance only [facts]`. Assumes canonical operations/instances. -/
scoped syntax dominanceTk optConfig (ppSpace &"only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| $tk:dominanceTk $cfg:optConfig $[only%$o]? $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let mut c ← elabDominanceConfig cfg
    if tk matches `(dominanceTk| dominance!) then c := { c with zeta := true, defeq := true }
    if o.isSome then c := { c with only := true }
    let mut extra := #[]
    if let some arr := hs then
      for h in arr.getElems do extra := extra.push (← elabTerm h none)
    unless g == (← getMainGoal) do throwError "dominance: goal changed"
    let pf ← prove (← g.getType) extra c
    g.checkNotAssigned `dominance
    unless ← g.checkedAssign pf do throwError "dominance: assignment failed"
    replaceMainGoal []

end
end
end Dominance
end

namespace EstAuto

public meta section
open scoped Est
open Lean Meta Elab Tactic

def dom? (p : Expr) : Bool :=
  let q := if p.isAppOfArity ``Not 1 then p.appArg! else p
  [``Gauge.Dom, ``Scale.Bd, ``Scale.Lo, ``Scale.Mag, ``Scale.Modt, ``Scale.Negl].contains
    (q.getAppFn.constName?.getD .anonymous)

def arith? (p : Expr) : Bool :=
  match_expr p with
  | LE.le t _ _ _ => t.isConstOf ``Real
  | LT.lt t _ _ _ => t.isConstOf ``Real
  | Eq t _ _ => t.isConstOf ``Real
  | Ne t _ _ => t.isConstOf ``Real
  | _ => false

/-- Limited dispatch for side conditions of `est` (when this scope is active). -/
def auto (g : MVarId) : MetaM Unit := do
  let p ← instantiateMVars (← g.getType)
  if p.hasExprMVar then failure
  let useDom := dom? p.getForallBody
  unless useDom || arith? p.getForallBody do failure
  let (_, g) ← g.introN p.getNumHeadForalls
  g.withContext do
    let p ← instantiateMVars (← g.getType)
    let pf ← if useDom then do
      let quick? ← observing? <| withNewMCtxDepth <| withImplicit do
        unless p.isAppOfArity ``Gauge.Dom 5 do failure
        -- Very common trivial weakening
        let args := p.getAppArgs
        let pf := mkApp2 (mkConst ``Gauge.Dom.refl) args[2]! p.appArg!
        unless ← isDefEq p (← inferType pf) do failure
        return pf
      match quick? with
      | some pf => pure pf
      | none => Dominance.prove p
    else Price.prove p
    g.checkNotAssigned `est_dominance_auto
    unless ← g.checkedAssign pf do failure

scoped elab &"est_dominance_auto" : tactic =>
  liftMetaTactic fun g => do auto g; return []

scoped macro_rules | `(tactic| est_side) => `(tactic| est_dominance_auto)

end
end EstAuto

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
