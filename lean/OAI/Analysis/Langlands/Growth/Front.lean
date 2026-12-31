module

public import OAI.Analysis.Langlands.Growth.Compile
public import OAI.Analysis.Langlands.Growth.Embed

/-!
# Recognizing growth comparisons

`Front.process` consumes proof terms (also scalar terms, as hints). Read
the hypotheses proved, determine which setting and lifts to use, and derive
facts in the syntax required by the compiler. We are designed for inputs with
**canonical instances** on the supported types; we apply normalization lemmas
directly (sometimes relying on kernel defeq, e.g. when operating inside
`UFrame.cls`).

### Setup
-/

namespace OAI.Analysis.Langlands.Growth.Front

open NumberTheory.Langlands

meta section

open Lean

inductive Base where
  | nat
  | int
  | rat
  | real
  deriving BEq, Inhabited, Hashable

def Base.type : Base → Expr
  | .nat => mkConst ``Nat
  | .int => mkConst ``Int
  | .rat => mkConst ``Rat
  | .real => mkConst ``Real

def Base.index : Base → Nat
  | .nat => 0
  | .int => 1
  | .rat => 2
  | .real => 3

def Base.all : Array Base := #[.nat, .int, .rat, .real]

def Base.ring (b : Base) : Bool := b != .nat
def Base.field (b : Base) : Bool := b == .rat || b == .real

structure Frame where
  u : Level
  I : Expr
  U : Expr
  deriving Inhabited

def Frame.app (f : Frame) (n : Name) : Expr := mkApp2 (mkConst n [f.u]) f.I f.U
def Frame.app₀ (f : Frame) (n : Name) : Expr := mkApp2 (mkConst n [f.u, .zero]) f.I f.U

def Frame.type (f : Frame) (b : Base) : Expr := mkApp (f.app₀ ``UFrame.H) b.type

def Frame.family (f : Frame) (b : Base) : Expr :=
  mkLambda `i .default f.I b.type

def Frame.cls (f : Frame) (b : Base) (x : Expr) : Expr :=
  mkApp2 (f.app₀ ``UFrame.cls) (f.family b) x

structure Ty where
  base : Base
  hyper : Bool
  deriving BEq, Inhabited, Hashable

def Base.std (b : Base) : Ty := ⟨b, false⟩
def Base.hyp (b : Base) : Ty := ⟨b, true⟩
def Ty.like (s : Ty) (b : Base) : Ty := ⟨b, s.hyper⟩

/-- Parameters in a particular world. -/
structure Params extends Kit where
  real : Expr
  deriving Inhabited

def Params.std : Params :=
  ⟨⟨.zero, mkConst ``reals⟩, mkConst ``realStd⟩

def Params.hyper (f : Frame) : Params :=
  ⟨⟨f.u, f.app ``Hyper.world⟩, f.app ``Hyper.stdReal⟩

def Params.realOp (p : Params) (n : Name) := p.app n #[p.real]

structure Lifts where
  us : List Level
  w : Expr
  semi : Expr
  ring : Expr := default
  field : Expr := default
  bounded : Option Expr := none
  separated : Option Expr := none
  discrete : Option Expr := none
  integral : Option Expr := none
  nonnegative : Option Expr := none
  deriving Inhabited

def Lifts.sf (l : Lifts) (n : Name) := mkApp2 (mkConst n l.us) l.w l.semi
def Lifts.rf (l : Lifts) (n : Name) := mkApp2 (mkConst n l.us) l.w l.ring
def Lifts.ff (l : Lifts) (n : Name) := mkApp2 (mkConst n l.us) l.w l.field

def Params.lifts (p : Params) (b : Base) : Lifts :=
  let us := [p.u, .zero]
  let mk (semi) := { us, w := p.w, semi : Lifts }
  let mkR (ring) := { mk (mkApp2 (mkConst ``RingLift.semi us) p.w ring) with ring }
  let mkF (field) := { mkR (mkApp2 (mkConst ``FieldLift.ring us) p.w field) with field }
  match b with
  | .nat => { mk (p.app ``natLift) with
      bounded := some (p.app ``Plain.natBounded)
      discrete := some (p.app ``Plain.natDiscrete)
      nonnegative := some (p.app ``Plain.natNonnegative)
      integral := some (p.app ``Plain.natIntegral) }
  | .int => { mkR (p.app ``intLift) with
      bounded := some (p.app ``Plain.intBounded)
      discrete := some (p.app ``Plain.intDiscrete)
      integral := some (p.app ``Plain.intIntegral) }
  | .rat => { mkF (p.app ``ratLift) with
      bounded := some (p.app ``Plain.ratBounded)
      separated := some (p.app ``Plain.ratSeparated) }
  | .real => { mkF (p.realOp ``StdReal.field) with
      bounded := some (p.realOp ``StdReal.bounded)
      separated := some (p.realOp ``StdReal.separated) }

/-- Standard lifts in the standard world. -/
private def stdLifts : Array Lifts := Base.all.map Params.std.lifts

def Base.lifts (b : Base) : Lifts := stdLifts[b.index]!

private def hyperLifts (f : Frame) (b : Base) : Lifts :=
  let l := b.lifts
  let upd n := Option.map (mkApp2 (f.app n) l.semi ·)
  { us := [f.u, f.u]
    w := f.app ``Hyper.world
    semi := mkApp (f.app ``Hyper.extend) l.semi
    ring := if b.ring then mkApp (f.app ``Hyper.extendRing) l.ring else default
    field := if b.field then mkApp (f.app ``Hyper.extendField) l.field else default
    discrete := upd ``Hyper.discrete l.discrete
    integral := upd ``Hyper.integral l.integral
    nonnegative := upd ``Hyper.nonnegative l.nonnegative }

structure Mode extends Params where
  hyper : Bool
  frame : Frame
  stdTable : Array Lifts
  hypTable : Array Lifts
  deriving Inhabited

def mode : Option Frame → Mode
  | none => ⟨.std, false, default, stdLifts, #[]⟩
  | some f =>
    let p := Params.hyper f
    ⟨p, true, f, Base.all.map p.lifts, Base.all.map (hyperLifts f)⟩

def Mode.lift (m : Mode) (s : Ty) : Lifts :=
  (if s.hyper then m.hypTable else m.stdTable)[s.base.index]!

def Mode.type (m : Mode) (s : Ty) : Expr :=
  if s.hyper then m.frame.type s.base else s.base.type

end

/-!
Recognize operations (at the standard instances). A source node stands
for a value of semantic type `s`. If in pointwise mode it is actually
written at a point, and represents `cls (fun i => ...)`. Thus in that
case the semantic type is always internal (hyper) and what is written is
of the corresponding standard type.

For an operation we return

* semantic types of operands (last arguments of the source node, interpreted
  in the same mode),
* normalization lemma to apply.
-/

meta section

open Lean Meta

structure Mapper where
  args : Array Ty
  lemmaFn : Expr
  deriving Inhabited

abbrev M := OptionT MetaM

variable (m : Mode) (s : Ty)

/-- Lift a standard input via `std`. -/
def stdMapper (f : Frame) (b : Base) : Mapper :=
  let op := match b with
    | .nat => ``Hyper.stdNat
    | .int => ``Hyper.stdInt
    | .rat => ``Hyper.stdRat
    | .real => ``Hyper.stdRealOp
  ⟨#[b.std], f.app op⟩

def numeral (n : Nat) : Mapper :=
  let l := m.lift s
  let op :=
    if n == 0 then l.sf ``SemiLift.zero
    else if n == 1 then l.sf ``SemiLift.one
    else mkApp (l.sf ``SemiLift.numeral) (mkRawNatLit n)
  ⟨#[], op⟩

def natCast (internal : Bool) : Mapper :=
  if internal then
    ⟨#[Base.nat.hyp], mkApp (m.frame.app ``Hyper.natCast) s.base.lifts.semi⟩
  else ⟨#[Base.nat.std], (m.lift s).sf ``SemiLift.natCast⟩

def intCast (internal : Bool) : M Mapper := do
  guard s.base.ring
  if internal then
    return ⟨#[Base.int.hyp], mkApp (m.frame.app ``Hyper.intCast) s.base.lifts.ring⟩
  else return ⟨#[Base.int.std], (m.lift s).rf ``RingLift.intCast⟩

def ratCast (internal : Bool) : M Mapper := do
  guard s.base.field
  if internal then
    return ⟨#[Base.rat.hyp], mkApp (m.frame.app ``Hyper.ratCast) s.base.lifts.field⟩
  else return ⟨#[Base.rat.std], (m.lift s).ff ``FieldLift.ratCast⟩

def plain (std hyp : Name) : Expr :=
  if s.hyper then m.frame.app hyp else m.app std

def real (std hyp : Name) : Expr :=
  if s.hyper then m.frame.app hyp else m.realOp std

def pow (t : Ty) : M Mapper := do
  let l := m.lift s
  let op ← match t with
    | ⟨.nat, false⟩ => pure (l.sf ``SemiLift.pow)
    | ⟨.nat, true⟩ => pure (mkApp (m.frame.app ``Hyper.npow) s.base.lifts.semi)
    | ⟨.int, hyper⟩ =>
      guard s.base.field
      if hyper then pure (mkApp (m.frame.app ``Hyper.ipow) s.base.lifts.field)
      else pure (l.ff ``FieldLift.ipow)
    | ⟨.real, hyper⟩ =>
      guard (s.base == .real)
      if s.hyper && !hyper then pure (m.frame.app ``Hyper.rpowStd)
      else pure (real m s ``StdReal.rpow ``Hyper.rpow)
    | _ => failure
  return ⟨#[s, t], op⟩

def smul (t : Ty) : M Mapper := do
  let l := m.lift s
  let op ← match t with
    | ⟨.nat, false⟩ => pure (l.sf ``SemiLift.nsmul)
    | ⟨.nat, true⟩ => pure (mkApp (m.frame.app ``Hyper.nsmul) s.base.lifts.semi)
    | ⟨.int, hyper⟩ =>
      guard s.base.ring
      if hyper then pure (mkApp (m.frame.app ``Hyper.zsmul) s.base.lifts.ring)
      else pure (l.rf ``RingLift.zsmul)
    | ⟨.rat, hyper⟩ =>
      guard s.base.field
      if hyper then pure (mkApp (m.frame.app ``Hyper.qsmul) s.base.lifts.field)
      else pure (l.ff ``FieldLift.qsmul)
    | ⟨.real, hyper⟩ =>
      guard (s.base == .real)
      if s.hyper && !hyper then pure (m.frame.app ``Hyper.smulStd)
      else pure (l.sf ``SemiLift.mul)
  return ⟨#[t, s], op⟩

variable (pointwise : Bool)

/-- Scalar or exponent type. Only support germ types if the node already
has such a semantic type. -/
def scalar (type : Expr) : M Ty := do
  for b in Base.all do
    if ← isDefEq type b.type then return ⟨b, pointwise⟩
  if !pointwise && s.hyper then
    for b in Base.all do
      if ← isDefEq type (m.type b.hyp) then return b.hyp
  failure

def mapper (e : Expr) : M Mapper := do
  if let some n := nat? e then return numeral m s n
  let some head := e.getAppFn.constName? | failure
  let xs := e.getAppArgs
  let un op := Mapper.mk #[s] op
  let bn op := Mapper.mk #[s, s] op
  let l := m.lift s
  let same (j : Nat) : M Unit := do
    guard (← isDefEq xs[j]! (if pointwise then s.base.type else m.type s))
  let homog : Unit → M Unit := fun _ => do
    if xs.size == 6 then
      same 0
      same 1
  let roundOp std hyp : M Mapper := do
    if xs.size == 5 then guard (← isDefEq xs[0]! (mkConst ``Real))
    return ⟨#[s.like .real], real m s std hyp⟩
  match head, xs.size with
  | ``OfNat.ofNat, 3 =>
    let some n := nat? xs[1]!.consumeMData | failure
    return numeral m s n
  | ``HAdd.hAdd, 6 | ``Add.add, 4 | ``Nat.add, 2 | ``Int.add, 2 =>
    homog ()
    return bn (l.sf ``SemiLift.add)
  | ``HMul.hMul, 6 | ``Mul.mul, 4 | ``Nat.mul, 2 | ``Int.mul, 2 =>
    homog ()
    return bn (l.sf ``SemiLift.mul)
  | ``HSub.hSub, 6 | ``Sub.sub, 4 | ``Nat.sub, 2 | ``Int.sub, 2 =>
    homog ()
    if s.base == .nat then return bn (plain m s ``Plain.natSub ``Hyper.natSub)
    return bn (l.rf ``RingLift.sub)
  | ``Neg.neg, 3 | ``Int.neg, 1 =>
    guard s.base.ring
    return un (l.rf ``RingLift.neg)
  | ``abs, 4 =>
    guard s.base.ring
    return un (l.rf ``RingLift.abs')
  | ``HDiv.hDiv, 6 | ``Div.div, 4 | ``Nat.div, 2 =>
    homog ()
    if s.base == .nat then return bn (real m s ``StdReal.natDiv ``Hyper.natDiv)
    guard s.base.field
    return bn (l.ff ``FieldLift.div)
  | ``Inv.inv, 3 =>
    guard s.base.field
    return un (l.ff ``FieldLift.inv)
  | ``HPow.hPow, 6 | ``Pow.pow, 5 =>
    if xs.size == 6 then same 0
    pow m s (← scalar m s pointwise xs[1]!)
  | ``HSMul.hSMul, 6 | ``SMul.smul, 5 =>
    if xs.size == 6 then same 1
    smul m s (← scalar m s pointwise xs[0]!)
  | ``max, 4 => return bn (l.sf ``SemiLift.max')
  | ``min, 4 => return bn (l.sf ``SemiLift.min')
  | ``Nat.cast, 3 | ``NatCast.natCast, 3 | ``Int.ofNat, 1 =>
    return natCast m s pointwise
  | ``Int.cast, 3 | ``IntCast.intCast, 3 => intCast m s pointwise
  | ``Rat.cast, 3 | ``RatCast.ratCast, 3 => ratCast m s pointwise
  | ``UFrame.Germ.natInt, 3 | ``UFrame.Germ.natRat, 3 | ``UFrame.Germ.natReal, 3 =>
    return natCast m s true
  | ``UFrame.Germ.intRat, 3 | ``UFrame.Germ.intReal, 3 => intCast m s true
  | ``UFrame.Germ.ratReal, 3 => ratCast m s true
  | ``UFrame.std, 4 => return stdMapper m.frame s.base
  | ``Real.exp, 1 | ``UFrame.Germ.exp, 3 => return un (real m s ``StdReal.exp ``Hyper.exp)
  | ``Real.log, 1 | ``UFrame.Germ.log, 3 => return un (real m s ``StdReal.log ``Hyper.log)
  | ``Real.sqrt, 1 | ``UFrame.Germ.sqrt, 3 => return un (real m s ``StdReal.sqrt ``Hyper.sqrt)
  | ``Real.rpow, 2 => return bn (real m s ``StdReal.rpow ``Hyper.rpow)
  | ``Norm.norm, 3 =>
    same 0
    return un (real m s ``StdReal.normReal ``Hyper.normReal)
  | ``Int.floor, 5 | ``UFrame.Germ.floor, 3 => roundOp ``StdReal.floor ``Hyper.floor
  | ``Int.ceil, 5 | ``UFrame.Germ.ceil, 3 => roundOp ``StdReal.ceil ``Hyper.ceil
  | ``Nat.floor, 5 | ``UFrame.Germ.nfloor, 3 => roundOp ``StdReal.nfloor ``Hyper.nfloor
  | ``Nat.ceil, 5 | ``UFrame.Germ.nceil, 3 => roundOp ``StdReal.nceil ``Hyper.nceil
  | ``Nat.zero, 0 => return numeral m s 0
  | ``Nat.succ, 1 => return un (plain m s ``Plain.succ ``Hyper.succ)
  | ``Int.toNat, 1 => return ⟨#[s.like .int], plain m s ``Plain.toNat ``Hyper.toNat⟩
  | ``Int.natAbs, 1 => return ⟨#[s.like .int], plain m s ``Plain.natAbs ``Hyper.natAbs⟩
  | ``Int.negSucc, 1 => return ⟨#[s.like .nat], plain m s ``Plain.negSucc ``Hyper.negSucc⟩
  | ``OfScientific.ofScientific, 5 =>
    guard (s.base.field && !pointwise)
    return ⟨#[], mkApp3 (l.ff ``FieldLift.sci) xs[2]! xs[3]! xs[4]!⟩
  | _, _ => failure

def mapper? (e : Expr) : MetaM (Option Mapper) :=
  (mapper m s pointwise e).run

end

/-! Recursive normalization of scalar expressions. -/

meta section

open Lean Meta

/-- A single unfolding step to try to expose a head of interest (on top of
ordinary β and ζ; local lets per `zetaDelta`; definitions per current
transparency, typically reducible, except that `ds` can list definitions
to explicitly unfold). -/
def step? (ds : Array Name) (e : Expr) (auto : Bool := true) : MetaM (Option Expr) := do
  let f := e.getAppFn
  match f with
  | .mdata _ b => return some (mkAppN b e.getAppArgs)
  | .lam .. => return if e.isApp then some e.headBeta else none
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .fvar i =>
    if !(← getConfig).zetaDelta then return none
    let some x := (← i.getDecl).value? | return none
    return some (mkAppN (← instantiateMVars x) e.getAppArgs)
  | .proj .. =>
    if auto then return (← reduceProj? f).map fun x => mkAppN x e.getAppArgs
    else return none
  | .const n _ =>
    if ds.contains n then unfoldDefinition? e true
    else if auto then unfoldDefinition? e false
    else return none
  | _ => return none

structure Ctx extends Mode where
  unfoldDefs : Array Name := #[]
  /-- Variable for pointwise expressions. -/
  pt : Expr
  delta : Bool := true
  matchLeaves : Bool := true
  spacing : Bool := true
  standard : Bool

structure Normed where
  /-- Source (a germ if input pointwise). -/
  x : Expr
  /-- Normalized lift, in the world. -/
  a : Expr
  /-- Proof that the lift of x is a. -/
  eqn : Expr

def supply (op : Expr) (args : Array Normed) : Expr :=
  let op := args.foldl (fun f a => mkApp f a.x) op
  let op := args.foldl (fun f a => mkApp f a.a) op
  args.foldl (fun f a => mkApp f a.eqn) op

structure State where
  input : Input
  depth : Nat := 0
  cache : Std.HashMap (Ty × Bool × Expr) Normed := {}
  leaves : Array (Ty × Normed) := #[]

abbrev FrontM := StateRefT State MetaM

def addFact (f : Fact) : FrontM Unit :=
  modify fun s => { s with input.facts := s.input.facts.push f }

private def addHint (key proof : Expr) : FrontM Unit := do
  let fs := (← get).input.hints.getD key #[]
  if fs.any (·.getAppFn.constName! == proof.getAppFn.constName!) then return
  modify fun s => { s with input.hints := s.input.hints.insert key (fs.push proof) }

private def addFull (key proof : Expr) : FrontM Unit := do
  if (← get).input.full.contains key then return
  modify fun s => { s with input.full := s.input.full.insert key proof }

variable (c : Ctx)

private def literal (a : Expr) : Bool :=
  a.isAppOf ``World.zro || a.isAppOf ``World.one || a.isAppOf ``World.nat

private def hint (s : Ty) (r : Normed) : FrontM Unit := do
  unless literal r.a do
    let l := c.lift s
    let op name h := mkApp4 (l.sf name) h r.x r.a r.eqn
    if let some h := l.integral then
      addFull r.a (op ``SemiLift.fullHint h)
    if let some h := l.nonnegative then
      addHint r.a (op ``SemiLift.nonnegativeHint h)
    if c.standard then
      if let some h := l.bounded then
        addHint r.a (op ``SemiLift.boundedHint h)
      if let some h := l.separated then
        addHint r.a (op ``SemiLift.sepZeroHint h)
    if c.spacing then
      if let some h := l.discrete then
        addHint r.a (op ``SemiLift.stepZeroHint h)

/-- Additional fact for comparisons of two source terms: unit gap for
strict integer comparisons, noninfinitesimal gap for standards. -/
def hintPair (s : Ty) (args : Array Normed) : FrontM Unit := do
  if args.any (·.a.isAppOf ``World.zro) then return
  let l := c.lift s
  let add name h := addFact (supply (mkApp (l.sf name) h) args)
  if c.standard then
    if let some h := l.separated then add ``SemiLift.sepHint h
  if c.spacing then
    if let some h := l.discrete then add ``SemiLift.stepHint h

def Ctx.lam (c : Ctx) (e : Expr) : Expr :=
  mkLambda `i .default c.frame.I (e.abstract #[c.pt])

private def uses (e : Expr) : Bool := e.hasAnyFVar (· == c.pt.fvarId!)

private def finish (x proof : Expr) : FrontM Normed := do
  return ⟨x, (← Compile.typeOf proof).appArg!, proof⟩

private def leaf (s : Ty) (x : Expr) : FrontM Normed := do
  if c.matchLeaves then
    for (t, r) in (← get).leaves do
      if t == s && (← isDefEq x r.x) then return { r with x }
  if (← get).leaves.size ≥ 256 then throwError "growth: too many leaves"
  let r ← finish x (mkApp ((c.lift s).sf ``SemiLift.leaf) x)
  modify fun st => { st with leaves := st.leaves.push (s, r) }
  return r

private def rep? (s : Ty) (e : Expr) : FrontM (Option Expr) := do
  unless e.isAppOfArity ``UFrame.Germ.rep 5 do return none
  let xs := e.getAppArgs
  if uses c e.appFn! then return none
  let f := c.frame
  unless ← isDefEq xs[0]! f.I do return none
  unless ← isDefEq xs[1]! f.U do return none
  unless ← isDefEq xs[2]! (f.family s.base) do return none
  unless ← isDefEqI xs[4]! c.pt do return none
  return some xs[3]!

partial def normalize (s : Ty) (pointwise : Bool) (e : Expr) : FrontM Normed := do
  let key := (s, pointwise, e)
  if let some r := (← get).cache[key]? then return r
  let x := if pointwise then c.frame.cls s.base (c.lam e) else e
  Core.checkSystem "growth"
  let d := (← get).depth
  if d ≥ 256 || (← get).cache.size ≥ 4096 then throwError "growth: terms too large"
  modify fun st => { st with depth := d+1 }
  let r ← withIncRecDepth (go x)
  hint c s r
  modify fun st => { st with depth := d, cache := st.cache.insert key r }
  return r
where
  go (x : Expr) : FrontM Normed := do
    if pointwise then
      if !uses c e then
        let child ← normalize s.base.std false e
        return ← finish x (supply (stdMapper c.frame s.base).lemmaFn #[child])
      if let some y ← rep? c s e then
        let child ← normalize s false y
        let op := mkApp (c.frame.app ``Hyper.rep) s.base.lifts.semi
        return ← finish x (supply op #[child])
    else if s.hyper && e.isAppOfArity ``UFrame.cls 4 then
      let child ← normalize s true (mkApp e.appArg! c.pt).headBeta
      return { child with x }
    if let some mp ← mapper? c.toMode s pointwise e then
      let mut args := #[]
      for t in mp.args, z in e.getAppArgsN mp.args.size do
        args := args.push (← normalize t pointwise z)
      return ← finish x (supply mp.lemmaFn args)
    if let some e' ← step? c.unfoldDefs e c.delta then
      let child ← normalize s pointwise e'
      return { child with x }
    leaf c s x

end

/-!
### Parse and lift comparisons

* Split conjunctions, handle negations on comparisons,
  look underneath `∀ᶠ` in a given ultrafilter.
* Determine the ultrafilter frame to use (if any).
* Normalize operands and lift comparisons.
-/

open Filter

section
variable {I : Type*} (U : UFrame I) (p q : I → Prop)

public lemma pointNot : (∀ᶠ i in U.f, ¬ p i) ↔ ¬ ∀ᶠ i in U.f, p i :=
  Ultrafilter.eventually_not

public lemma pointLeft (h : ∀ᶠ i in U.f, p i ∧ q i) : ∀ᶠ i in U.f, p i :=
  h.mono fun _ => And.left

public lemma pointRight (h : ∀ᶠ i in U.f, p i ∧ q i) : ∀ᶠ i in U.f, q i :=
  h.mono fun _ => And.right
end

public lemma magEq (w : World) (x y : w.K) (h : x = y) : w.mag x = w.mag y :=
  congrArg _ h

meta section

open Lean Meta

structure Evidence where
  h : Expr
  neg : Bool := false

def Evidence.pop (e : Evidence) (p : Expr) : Evidence :=
  if e.neg then ⟨mkApp2 (mkConst ``Classical.byContradiction) p e.h, false⟩
  else ⟨e.h, true⟩

def Evidence.move (e : Evidence) (thm : Expr) : CoreM (Evidence × Expr) := do
  let type ← Compile.typeOf thm
  let n := if e.neg then ``forwardNot else ``forward
  let q := type.appArg!
  return ({ e with h := mkApp4 (mkConst n) type.appFn!.appArg! q thm e.h }, q)

structure At extends Frame where
  i : Expr

def At.lam (a : At) (p : Expr) : Expr :=
  mkLambda `i .default a.I (p.abstract #[a.i])

def pop (a? : Option At) (e : Evidence) (p : Expr) : CoreM Evidence := do
  let some a := a? | return e.pop p
  let (e', np) ← e.move (mkApp (a.app ``pointNot) (a.lam p))
  return e'.pop np.appArg!

def split (a? : Option At) (h p q : Expr) : Expr × Expr :=
  if let some a := a? then
    let apply n := mkApp3 (a.app n) (a.lam p) (a.lam q) h
    (apply ``pointLeft, apply ``pointRight)
  else (.proj ``And 0 h, .proj ``And 1 h)

structure Cmp where
  lift : Name
  exact? : Option Name := none
  xs : Array Expr

def cmp? (e : Expr) : Option (Expr × Cmp) := do
  let n ← e.getAppFn.constName?
  let xs := e.getAppArgs
  let pair (_ : Unit) := e.getAppArgsN 2
  let mk l ev args := some (xs[0]!, { lift := l, exact? := ev, xs := args })
  let un l := mk l none #[e.appArg!]
  let bn l := mk l none (pair ())
  match n with
  | ``Eq => mk ``SemiLift.eq (some ``Hyper.eventuallyEq) (pair ())
  | ``LE.le => mk ``SemiLift.le (some ``Hyper.eventuallyLe) (pair ())
  | ``GE.ge => mk ``SemiLift.le (some ``Hyper.eventuallyLe) (pair ()).reverse
  | ``LT.lt => mk ``SemiLift.lt (some ``Hyper.eventuallyLt) (pair ())
  | ``GT.gt => mk ``SemiLift.lt (some ``Hyper.eventuallyLt) (pair ()).reverse
  | ``Nat.le => return (mkConst ``Nat, ⟨``SemiLift.le, some ``Hyper.eventuallyLe, xs⟩)
  | ``Nat.lt => return (mkConst ``Nat, ⟨``SemiLift.lt, some ``Hyper.eventuallyLt, xs⟩)
  | ``Limited => un ``RingLift.limited
  | ``Infinitesimal => un ``RingLift.infinitesimal
  | ``Huge => un ``RingLift.huge
  | ``LeO => bn ``RingLift.leO
  | ``LtO => bn ``RingLift.ltO
  | ``Moderate => bn ``RingLift.moderate
  | ``PowerGap => bn ``RingLift.powerGap
  | ``Subpower => bn ``RingLift.subpower
  | ``Negligible => bn ``RingLift.negligible
  | ``NearEq => bn ``RingLift.nearEq
  | ``NearLE => bn ``RingLift.nearLE
  | _ => none

structure Item extends Cmp where
  s : Ty
  pointwise : Bool
  ev : Evidence

structure Parsed where
  frame? : Option Frame := none
  items : Array Item := #[]

abbrev ParseM := StateRefT Parsed MetaM

def useFrame (f : Frame) : ParseM Unit := do
  if let some g := (← get).frame? then
    unless (← isDefEq f.I g.I) && (← isDefEq f.U g.U) do
      throwError "growth: expected one common ultrafilter frame, found {g.U} and {f.U}"
  else modify fun s => { s with frame? := some f }

def getFrame (e : Expr) : Frame :=
  let xs := e.getAppArgs
  ⟨e.getAppFn.constLevels!.head!, xs[0]!, xs[1]!⟩

partial def readFilter (e : Expr) : MetaM Frame := do
  if e.isAppOfArity ``UFrame.f 2 then return getFrame e
  let some e ← step? #[] e | throwError "growth: write ultrafilter as U.f"
  withIncRecDepth <| readFilter e

def readType (pointwise : Bool) (t : Expr) : ParseM Ty := do
  let ty ← whnf t
  if !pointwise && ty.isAppOfArity ``UFrame.Germ 3 then
    let f := getFrame ty
    useFrame f
    for b in Base.all do
      if ← isDefEq ty.appArg! (f.family b) then return b.hyp
  else
    for b in Base.all do
      if ← isDefEq ty b.type then return ⟨b, pointwise⟩
  throwError "growth: unsupported scalar type {t}"

/-- With `a?`, `p` can depend on the point, and `ev` concerns the eventual assertion. -/
partial def parse (ds : Array Name) (a? : Option At) (p : Expr) (ev : Evidence) :
    ParseM Unit := withIncRecDepth do
  if p.isAppOf ``And then
    if ev.neg then
      throwError "growth: conjunctions only supported as positive hypotheses"
    let l := p.appFn!.appArg!
    let r := p.appArg!
    let (h, g) := split a? ev.h l r
    parse ds a? l { h }
    parse ds a? r { h := g }
  else if p.isAppOf ``Not || p.isAppOf ``Ne then
    let q := if p.isAppOf ``Not then p.appArg! else
      mkAppN (mkConst ``Eq p.getAppFn.constLevels!) p.getAppArgs
    parse ds a? q (← pop a? ev q)
  else if p.isAppOf ``Filter.Eventually && a?.isNone then
    let f ← readFilter p.appArg!
    useFrame f
    withLocalDeclD `i f.I fun i =>
      parse ds (some ⟨f, i⟩) (mkApp p.appFn!.appArg! i) ev
  else if let some (t, cmp) := cmp? p then
    let pointwise := a?.isSome
    if pointwise && cmp.exact?.isNone then
      throwError "growth: expected an exact pointwise comparison"
    let s ← readType pointwise t
    if cmp.exact?.isNone && !s.base.ring then throwError "growth: expected a ring"
    if (← get).items.size ≥ 128 then throwError "growth: too many comparisons"
    let xs := if let some a := a? then cmp.xs.map a.lam else cmp.xs
    modify fun st => { st with items := st.items.push { cmp with s, pointwise, ev, xs } }

  else if let some q ← step? ds p then
    parse ds a? q ev
  else
    throwError "growth: expected a comparison, got{indentExpr p}"

def emit (c : Ctx) (it : Item) : FrontM Unit := do
  let ev ← if it.pointwise then
    let op := mkApp (c.frame.app it.exact?.get!) it.s.base.lifts.semi
    pure (← it.ev.move (mkAppN op it.xs)).1
  else pure it.ev
  let args ← it.xs.mapM fun x =>
    normalize c it.s it.pointwise (if it.pointwise then (mkApp x c.pt).headBeta else x)
  if args.size == 2 then hintPair c it.s args
  let l := c.lift it.s
  let op := if it.exact?.isSome then l.sf it.lift else l.rf it.lift
  let (ev', _) ← ev.move (supply op args)
  addFact (ev'.h)
  if !ev'.neg && it.lift == ``SemiLift.eq then
    if let #[a, b] := args then
      if a.a != b.a then addFact ((← get).input.app ``magEq #[a.a, b.a, ev'.h])

public structure Options where
  unfoldDefs : Array Name := #[]
  zetaDelta : Bool := true
  delta : Bool := true
  instances : Bool := false
  matchLeaves : Bool := true
  spacing : Bool := true

def hypothesis (ds : Array Name) (h : Expr) : ParseM Unit := do
  let p ← instantiateMVars (← inferType h)
  if p.hasExprMVar then throwError "growth: unresolved metavariable in{indentExpr p}"
  if ← isProp p then
    parse ds none p { h }
  else
    -- A scalar rather than a proof: seed additional atoms via a trivial equality.
    parse ds none (← mkEq h h) { h := ← mkEqRefl h }

/-- Parse and normalize all comparisons. Return compiler input and flag
for whether there were any asymptotic comparisons. -/
public def process (facts : Array Expr) (opt : Options := {}) : MetaM (Input × Bool) :=
  withNewMCtxDepth <|
  withConfig (fun _ => {
    transparency := if opt.instances then .instances else .reducible
    zetaDelta := opt.zetaDelta
  }) do
    let (_, ps) ← (facts.forM (hypothesis opt.unfoldDefs)).run {}
    let asym := ps.items.any (·.exact?.isNone)
    let m := mode ps.frame?
    let go (pt) : MetaM (Input × Bool) := do
      let c : Ctx := {
        m with pt
               unfoldDefs := opt.unfoldDefs
               delta := opt.delta
               matchLeaves := opt.matchLeaves
               spacing := opt.spacing
               standard := asym
      }
      let (_, s) ← (ps.items.forM (emit c)).run { input := { m with } }
      return (s.input, asym)
    match ps.frame? with
    | some f => withLocalDeclD `i f.I go
    | none => go default

end
end OAI.Analysis.Langlands.Growth.Front
