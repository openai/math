module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasure
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasure

/-!
# Interval arithmetic at the bridge

A proof tactic for checking the many inequalities (in the zoom field K)
needed here for constructing the geodesics and calibrating them.

At heart this is ordinary interval arithmetic. We use interval endpoints
given by **signed monomials** (weights) in a basis of scales separated
powerfully enough that comparisons and addition with rounding usually
work as if in an ordered group, lexicographically. We don't have to keep
arranging compare lemmas for particular powers.

We propagate interval information on the graph of K expressions, using not
just the forward interval rules but some back-inference for addition,
and some structural rules for differences. Enough to thoroughly exploit
small-error inputs in straight-line calculations. This is heuristic and
limited (not a real algebra solver or even a linear program).

See also the `Measure` file, for the certificates.

### Usage

```lean
open ADS ZoomCalc Ext.Relay.Bridge.Measure
variable [Zoom] (b : Basis) (x y z : K)

example : (b.u 0)^1000 ≤ b.u 1 / 10^10 := by viaWeights b

example (h : |x-y| ≤ b.q) (k : |y-z| ≤ b.q) :
    |x-z| ≤ 2*b.q := by viaWeights b [h,k]

example (h : -0.8 ≤ x ∧ x ≤ -0.6) :
    0.5 ≤ K.sqrt (1-x^2) ∧ x^2 ≥ 0.35 ∧ x⁻¹ < 0 ∧ x ≠ 0 := by viaWeights b [h]

example : |K.sin x - K.sin (x+(b.u 2)⁻¹)| ≤ (b.u 2)⁻¹ := by viaWeights b
```

Goal: scalar comparisons =, ≤, <, ≥, >, ≠, or conjunctions, including
interval membership under unfolding. Hints: same except no ≠.

* Hints treated only as input for bound propagation. E.g., `x ≤ y`
  propagates upper bounds from y to x; lower bounds in reverse.
  It might **not** prove `x ≤ y`! An equality hint also adds
  a difference node with zero bound.
* Terms: literals, arithmetic, `abs`, `min`, `max`, `K.cos`, `K.sin`, `K.sqrt`,
  `b.u i` (with i a literal), `b.q`.
* Degrees of basis variables: integers. If taking square roots frequently,
  consider changing units so that degrees are even at each such step.
* In extension tactics, use `Options` and `run` or `prove` to configure.

### Limitations / hints

* **Heuristic only**; no guarantees even when direct interval arithmetic
  would mathematically prove the goal. Rounding, power shortcuts, search limits,
  small parameter interfering (if using), etc. Try inspecting results
  (`viaWeights +show b [hints] with [exprs]`, on e.g. a dummy goal).
  Display `c·i^d` means c times **unit i** to power d.
* Differences: we try pairing matching syntactic heads, and some triangles
  (when x-y, y-z and x-z already nodes up to sign; consider supplying
  useful extra differences with `with`). Not reassociating algebra, etc.;
  give explicit hints of the needed form.
* Powers: natural literal exponents. Non-numeral base with exponent ≥ 8:
  shortcut by default, looking only for **pure scale** bounds (coefficient
  1; e.g., base exactly a unit or product of units). This saves numerous
  rounds of squaring.
* Syntax important: use ordinary notation, conventional instances,
  homogeneous operators on K, unique ambient zoom. Inconsistent or
  unconventional syntax or unresolved metavariables can lead to
  failures (including errors detected at kernel check).
* For relatively small problems. Use moderation for e.g. many structural
  differences in one calculation; avoid expensive definitional equality
  or huge numerals. Complex goals can get expensive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ADS ADS.ZoomCalc

variable [Zoom] in
@[expose] public noncomputable def Op.add : K → K → K := HAdd.hAdd

variable [Zoom] in
@[expose] public noncomputable def Op.inv : K → K := Inv.inv

variable [Zoom] in
public theorem ident (x : K) : x = x := rfl

variable [Zoom] in
public theorem cancelA (x y : K) : x+y-x=y := add_sub_cancel_left x y
variable [Zoom] in
public theorem cancelB (x y : K) : x+y-y=x := add_sub_cancel_right x y
variable [Zoom] in
public theorem cancelS (x y : K) : x-y-x= -y := by simp

public meta section

open Lean Meta

/-! ### Building certified weights -/

class Frame where
  zoom : Expr
  basis : Expr

def k [Frame] (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst n) Frame.zoom) args

def cert [Frame] (n : Name) (args : Array Expr) : Expr :=
  mkAppN (k n #[Frame.basis]) args

def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Internal weight. -/
structure W where
  q : Rat
  s : Scale

def W.zero : W := ⟨0,.one⟩

def W.times (x y : W) : W := ⟨x.q*y.q,x.s.times y.s⟩

def W.inverse (x : W) : W :=
  ⟨1/x.q, ⟨x.s.d.negative,-x.s.e⟩⟩

def W.negative (x : W) : W := ⟨-x.q,x.s⟩

def integer : Int → Expr
  | .ofNat i => mkApp (mkConst ``Int.ofNat) (mkRawNatLit i)
  | .negSucc i => mkApp (mkConst ``Int.negSucc) (mkRawNatLit i)

def Degree.expr : Degree → Expr
  | nil => mkConst ``Degree.nil
  | term i a s =>
    mkApp3 (mkConst ``Degree.term) (mkRawNatLit i) (integer a) s.expr

def Scale.expr (s : Scale) : Expr :=
  mkApp2 (mkConst ``Scale.mk) s.d.expr (integer s.e)

def W.coeff (x : W) : Expr :=
  mkApp2 (mkConst ``Cf.mk) (integer x.q.num) (mkRawNatLit (x.q.den-1))

def W.expr (x : W) : Expr :=
  mkApp2 (mkConst ``Weight.mk) x.coeff x.s.expr

def Degree.eq : Degree → Degree → Bool
  | nil, nil => true
  | term i a s, term j b t => i == j && a == b && s.eq t
  | _, _ => false

def Scale.eq (x y : Scale) : Bool := x.d.eq y.d && x.e == y.e

instance : BEq W := ⟨fun x y => x.s.eq y.s && x.q == y.q⟩

def Degree.cmp (x y : Degree) : Ordering :=
  match x.plus y.negative with
  | nil => .eq
  | term _ a _ => compare a 0

def posCovers (x y : W) : Bool :=
  x.s.e >= y.s.e &&
    if x.s.d.eq y.s.d then x.q <= y.q
    else (y.s.d.plus x.s.d.negative).huge && x.q <= gap*y.q

def covers (x y : W) : Bool :=
  if x.s.eq y.s then x.q <= y.q
  else if x.q ≤ 0 && y.q ≥ 0 then true
  else if x.q ≤ 0 then posCovers y.negative x.negative
  else posCovers x y

/-- Certificate, assuming covers. -/
def fits [Frame] (x y : W) : Expr :=
  if x == y then cert ``fitsRefl #[x.expr]
  else if x.s.eq y.s then cert ``fitsSame #[x.s.expr,x.coeff,y.coeff,yes]
  else if x.q ≤ 0 && y.q ≥ 0 then cert ``fitsZero #[x.expr,y.expr,yes,yes]
  else if x.q ≤ 0 then cert ``fitsNeg #[x.expr,y.expr,pos y.negative x.negative]
  else pos x y
where
  pos (x y : W) :=
    if x.s.d.eq y.s.d then
      cert ``fitsScale #[x.s.d.expr,integer x.s.e,integer y.s.e,x.coeff,y.coeff,yes,yes,yes]
    else cert ``fitsGap #[x.expr,y.expr,yes,yes,yes,yes]

/-- Suggested common scale for addition. -/
def common (x y : W) : Scale :=
  if x.q == 0 then y.s
  else if y.q == 0 then x.s
  else if x.q > 0 && y.q > 0 then
    ⟨if x.s.d.cmp y.s.d == .lt then y.s.d else x.s.d, min x.s.e y.s.e⟩
  else if x.q > 0 then opposite x.s y.s
  else if y.q > 0 then opposite y.s x.s
  else if x.s.d.cmp y.s.d == .gt then x.s
  else if x.s.d.eq y.s.d && x.s.e == y.s.e then x.s
  else y.s
where
  opposite (p n : Scale) := if p.e ≥ n.e && p.d.cmp n.d != .gt then n else p

def align (x : W) (s : Scale) : W :=
  if x.s.d.eq s.d && (x.q ≥ 0 || x.s.e ≤ s.e) then
    ⟨x.q,s⟩
  else if x.q ≤ 0 then ⟨0,s⟩
  else ⟨x.q/gap,s⟩

def plus (x y : W) : Option (W × W × W) := do
  let s := common x y
  let a := align x s
  let b := align y s
  guard (covers x a && covers y b)
  return (a,b,⟨a.q+b.q,s⟩)

def join (x y : W) : Option W := do
  if covers x y then return y
  if covers y x then return x
  let s := common x y
  let w := ⟨max (align x s).q (align y s).q,s⟩
  guard (covers x w && covers y w)
  return w

def dyadic (n : Int) : Rat :=
  match n with
  | .ofNat n => (Nat.pow 2 n : Nat)
  | .negSucc n => 1 / (Nat.pow 2 n.succ : Nat)

def log (q : Rat) : Int := (q.num.natAbs.log2 : Int)-q.den.log2

/-- Keep only a couple hundred significant bits in nontrivial rationals.
This is one way the tactic can fail to get a tight bound! -/
def round (w : W) : W :=
  if w.q.den.log2 < 512 || w.q.num.natAbs.log2 < 512 then w
  else
    let unit := dyadic (log w.q-256)
    ⟨unit * ((w.q/unit).ceil : Int), w.s⟩

def Degree.half (upper : Bool) : Degree → Degree
  | nil => nil
  | term i a t =>
    let b := (if upper then a+1 else a)/2
    let u := half upper t
    if b == 0 then u else term i b u

/-- Approximate a square root (of positive weight). -/
def sqrt (w : W) (upper : Bool) : W :=
  let q := w.q
  let unit := dyadic (log q / 2 - 100)
  let a : Rat := (Nat.sqrt (q/unit/unit).floor.toNat : Nat)*unit
  let b := if upper && a*a != q then a+unit else a
  ⟨b, w.s.d.half upper, (if upper then w.s.e else w.s.e+1)/2⟩

/-! ### Propagation arithmetic -/

section

structure U where
  w : W
  delayed : Thunk Expr

def U.pf (x : U) := x.delayed.get

variable [Frame]

def pay (x : Expr) (h : U) (w : W) : Expr :=
  if w == h.w then h.pf else cert ``trans #[x,h.w.expr,w.expr,h.pf,fits h.w w]

def sumU (x y : Expr) (p q : U) : Option U := do
  let (a,b,c) ← plus p.w q.w
  return ⟨c,cert ``add #[x,y,c.s.expr,a.coeff,b.coeff,c.coeff,
    pay x p a,pay y q b,yes]⟩

def neg (x : Expr) := k ``Op.neg #[x]

def twice (x : Expr) (h : U) : U :=
  -- x → - -x
  ⟨h.w,cert ``edge #[neg (neg x),x,k ``fromEq #[neg (neg x),x,k ``asNeg #[x]],
    h.w.expr,h.pf]⟩

structure JointProof where
  w : W
  pf : W → Expr

def nonposPF (x : Expr) (p : U) :=
  cert ``nonpos #[x,p.w.expr,p.pf,yes]
def timesPF (a b : W) :=
  cert ``times #[a.expr,b.expr,(a.times b).coeff,yes]

def joint (x y : Expr) (px py : Option U) : Option JointProof := do
  if let some p := px then
    if p.w.q ≤ 0 then
      return ⟨W.zero,fun d => cert ``jointLeft #[x,y,d.expr,nonposPF x p]⟩
  let q ← py
  if q.w.q ≤ 0 then
    return ⟨W.zero,fun d => cert ``jointRight #[x,y,d.expr,nonposPF y q]⟩
  let p ← px
  let c := p.w.times q.w
  return ⟨c,fun d => cert ``jointMul #[x,y,p.w.expr,q.w.expr,c.expr,d.expr,
    p.pf,q.pf,timesPF p.w q.w, fits c d]⟩

def minus? (x y : Expr) (px ny : Option U) : Option U := do
  let p ← px
  let q ← ny
  guard (p.w.q < 0 && q.w.q < 0)
  let c := p.w.times q.w.negative
  return ⟨c, cert ``mulMinus #[x,y,p.w.expr,q.w.expr,c.expr,p.pf,q.pf,
    timesPF p.w q.w.negative, yes,yes]⟩

def mulU (x y : Expr) (px nx py ny : Option U) : Option U := do
  if let some p := minus? x y px ny then return p
  if let some q := minus? y x py nx then
    return ⟨q.w,cert ``eq #[k ``Op.mul #[y,x],k ``Op.mul #[x,y],k ``mulComm #[x,y],
      q.w.expr,q.pf]⟩
  let p ← joint x y px py
  let n ← joint (neg x) (neg y) nx ny
  let d ← join p.w n.w
  return ⟨d,cert ``mul #[x,y,d.expr,p.pf d,n.pf d,yes]⟩

def invU (x : Expr) (px nx : Option U) : Option U := do
  if let some n := nx then
    if n.w.q < 0 then
      let b := n.w.negative.inverse
      return ⟨b, cert ``invHi #[x,n.w.expr,b.expr,n.pf,timesPF n.w.negative b,yes]⟩

  let p ← px
  guard (p.w.q ≤ 0)
  if p.w.q < 0 then
    if let some n := nx then
      if n.w.q > 0 then
        let b := n.w.negative.inverse
        return ⟨b, cert ``invAbove #[x,cert ``negLt #[x,p.w.expr,p.pf,yes],
          n.w.expr,b.expr,n.pf,timesPF n.w.negative b]⟩
  return ⟨W.zero,cert ``invNonpos #[x,nonposPF x p]⟩

def sqrtU (x : Expr) (p : U) : Option U := do
  let b := if p.w.q ≤ 0 then W.zero else sqrt p.w true
  let a := b.times b
  guard (covers p.w a)
  return ⟨b, cert ``sqrtUp #[x,a.expr,b.expr,pay x p a,timesPF b b,yes]⟩

def sqrtNegU (x : Expr) (n : U) : Option U := do
  guard (n.w.q < 0)
  let b := sqrt n.w.negative false
  let a := b.times b
  guard (covers n.w a.negative)
  return ⟨b.negative,cert ``sqrtDn #[x,a.expr,b.expr,pay (neg x) n a.negative,timesPF b b,yes]⟩

end

/-! ### The graph -/

structure Ref where
  x : Expr
  ix : Nat -- index in the bound array
deriving Inhabited

abbrev Data := Array (Option U)

structure Rule where
  deps : Array Nat
  out : Ref
  step : Data → Option U

inductive Unary
  | neg | inv | sqrt | sin | cos | abs
  | pow (n : Nat)
  deriving BEq, Hashable

inductive Binary
  | add | sub | mul | div | min | max
  deriving BEq, Hashable

inductive Key
  | unary (op : Unary) (i : Nat)
  | binary (op : Binary) (i j : Nat)
  | numeral (n : Nat)
  | sci (m : Nat) (s : Bool) (e : Nat)
  | base (index : Option Nat)
  | atom (x : Expr)
  deriving BEq, Hashable

structure Node where
  p : Ref
  n : Ref
  key : Key

instance : Inhabited Node := ⟨⟨default,default,.numeral 0⟩⟩

structure Graph where
  keys : Std.HashMap Key Nat := {}
  cache : Std.HashMap Expr Nat := {}
  atoms : Std.HashMap Expr (List Nat) := {}
  nodes : Array Node := #[]
  rules : Array Rule := #[]

/-- Options for client tactics.

* `normalize`: called when parsing a K subterm, before analyzing its head;
  defeq rewrite. As with `extra`, called under `withImplicit`.
* `extra`: called once per K node (including generated ones; syntactic
  representative can depend on order of processing), to supply new hints.
  (Same as ordinary hints, except equalities don't add a difference node.)
  Make sure this **terminates** amidst other rules on generated expressions.
* `quickPower x n`: whether to try shortcut instead of expansion for x^n
  with n≥2, x not a numeral.
-/
structure Options where
  normalize : Expr → MetaM Expr := pure
  extra : Expr → MetaM (Array Expr) := fun _ => pure #[]
  quickPower : Expr → Nat → Bool := fun _ n => n >= 8

class Config where
  options : Options

abbrev M := StateRefT Graph MetaM

def node (i : Nat) : M Node := return (← get).nodes[i]!

def rule (deps : Array Ref) (out : Ref) (f : Data → Option U) : M Unit :=
  modify fun g => {g with rules := g.rules.push ⟨deps.map Ref.ix,out,f⟩}

section
variable [Frame]

def Ref.get (x : Ref) (d : Data) := d[x.ix]!

def fact (x : Node) (w : W) (p : Expr) : M Unit := do
  rule #[] x.p fun _ => some ⟨w,cert ``both #[x.p.x,w.expr,p]⟩
  rule #[] x.n fun _ => some ⟨w.negative,cert ``bothNeg #[x.p.x,w.expr,p]⟩

def leArrow (x y : Ref) (h : Expr) : M Unit :=
  rule #[y] x fun d => (y.get d).map fun q =>
    ⟨q.w,cert ``edge #[x.x,y.x,h,q.w.expr,q.pf]⟩

def leBoth (x y : Node) (h : Expr) : M Unit := do
  leArrow x.p y.p h
  leArrow y.n x.n (k ``reverse #[x.p.x,y.p.x,h])

def transport (x y h : Expr) (q : U) : U :=
  ⟨q.w, cert ``eq #[x,y,h,q.w.expr,q.pf]⟩

def eqArrow (x y : Ref) (h : Expr) : M Unit := do
  rule #[x] y fun d => (x.get d).map (transport x.x y.x h)
  leArrow x y (k ``fromEq #[x.x,y.x,h])

def eqBoth (x y : Node) (h : Expr) : M Unit := do
  eqArrow x.p y.p h
  eqArrow x.n y.n (k ``flipNeg #[x.p.x,y.p.x,h])

/-- Six-way sum inference. -/
def sumBoth (x y z : Node) (h : Expr) : M Unit := do
  let via (nm : Name) := k nm #[x.p.x,y.p.x,z.p.x,h]
  single x.p y.p z.p h
  single x.n y.n z.n (via ``sumNeg)
  single z.p y.n x.p (via ``sumBackX)
  single z.n y.p x.n (via ``sumBack)
  single z.p x.n y.p (via ``sumBackY)
  single z.n x.p y.n (via ``sumBackNegY)
where
  single (x y z : Ref) (h : Expr) : M Unit :=
    rule #[x,y] z fun d => do
      let u ← sumU x.x y.x (← x.get d) (← y.get d)
      return transport (k ``Op.add #[x.x,y.x]) z.x h u

def product (x y z : Node) : M Unit := do
  let deps := #[x.p,x.n,y.p,y.n]
  rule deps z.p fun d => mulU x.p.x y.p.x (x.p.get d) (x.n.get d) (y.p.get d) (y.n.get d)
  rule deps z.n fun d => do
    let a ← mulU x.n.x y.p.x (x.n.get d) ((x.p.get d).map (twice x.p.x))
      (y.p.get d) (y.n.get d)
    return transport (k ``Op.mul #[x.n.x,y.p.x]) z.n.x (k ``mulNeg #[x.p.x,y.p.x]) a

def recip (x z : Node) : M Unit := do
  let deps := #[x.p,x.n]
  rule deps z.p fun d => invU x.p.x (x.p.get d) (x.n.get d)
  rule deps z.n fun d => do
    let a ← invU x.n.x (x.n.get d) ((x.p.get d).map (twice x.p.x))
    return transport (k ``Op.inv #[x.n.x]) z.n.x (k ``invNeg #[x.p.x]) a

def supRule (x y z : Node) : M Unit := do
  leBoth x z (k ``maxLeft #[x.p.x,y.p.x])
  leBoth y z (k ``maxRight #[x.p.x,y.p.x])
  rule #[x.p,y.p] z.p fun d => do
    let p ← x.p.get d
    let q ← y.p.get d
    let b ← join p.w q.w
    return ⟨b, cert ``supremum #[x.p.x,y.p.x,b.expr,pay x.p.x p b,pay y.p.x q b]⟩

def numPF (n : Nat) :=
  if n==0 then cert ``zero #[] else if n==1 then cert ``one #[]
  else cert ``ofNat #[mkRawNatLit n]

def rapid [Config] (x : Node) (n : Nat) : Bool :=
  n ≥ 2 && !(x.key matches .numeral _) && Config.options.quickPower x.p.x n

def powerFast (x : Node) (n : Nat) (z : Node) : M Unit := do
  rule #[x.p,x.n] z.p fun d => do
    let p ← x.p.get d
    let q ← x.n.get d
    let s ← (join p.w q.w).map (·.s)
    let w := (⟨1,s⟩ : W)
    guard (covers p.w w && covers q.w w)
    return ⟨⟨1,s.power n⟩, cert ``upPower #[x.p.x,mkRawNatLit n,s.expr,
      pay x.p.x p w, pay x.n.x q w]⟩
  rule #[x.n] z.n fun d => do
    let q ← x.n.get d
    let s := q.w.s
    let w := (⟨-1,s⟩ : W)
    guard (covers q.w w)
    return ⟨⟨-1,s.power n⟩, cert ``lowPower #[x.p.x,mkRawNatLit n,s.expr,pay x.n.x q w]⟩

end

/-! ### Parser

The rule engine only sees the graph. Building it, we also generate some
inequalities between expressions. These are then parsed as well.
-/

def natLit (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat? <|>
  if e.isAppOf ``HAdd.hAdd then do
    return (← (e.appFn!.appArg!.rawNatLit? <|> e.appFn!.appArg!.nat?)) +
      (← (e.appArg!.rawNatLit? <|> e.appArg!.nat?))
  else none

section
variable [Frame]

def create (x : Expr) (key : Key) : M Nat := do
  if let some i := (← get).keys[key]? then return i
  let i := (← get).nodes.size
  if i >= 8192 then throwError "too many nodes"
  let n : Node := ⟨⟨x,2*i⟩,⟨neg x,2*i+1⟩,key⟩
  modify fun g => {g with keys := g.keys.insert key i, nodes := g.nodes.push n}
  return i

def atom (x : Expr) : M Nat := do
  let h := x.getAppFn
  let rest := (← get).atoms.getD h []
  for i in rest do
    if ← isDefEq x (← node i).p.x then return i
  let i ← create x (.atom x)
  modify fun g => {g with atoms := g.atoms.insert h (i::rest)}
  return i

def headBin (n : Name) : Option Binary :=
  if n == ``HAdd.hAdd then some .add
  else if n == ``HSub.hSub then some .sub
  else if n == ``HMul.hMul then some .mul
  else if n == ``HDiv.hDiv then some .div
  else if n == ``Max.max then some .max
  else if n == ``Min.min then some .min
  else none

def headUnary (n : Name) : Option Unary :=
  if n == ``Neg.neg then some .neg
  else if n == ``Inv.inv then some .inv
  else if n == ``_root_.abs then some .abs
  else if n == ``K.sin then some .sin
  else if n == ``K.cos then some .cos
  else if n == ``K.sqrt then some .sqrt
  else none

variable [Config]

partial def read (raw : Expr) : M Nat := do
  if let some i := (← get).cache[raw]? then return i
  let i ← withIncRecDepth <| go (← Config.options.normalize raw.headBeta.consumeMData)
  modify fun g => {g with cache := g.cache.insert raw i}
  return i
where
  go (x : Expr) : M Nat := do
    let some n := x.getAppFn.constName? | atom x
    if n == ``OfNat.ofNat then
      if let some m := x.nat? then return ← create x (.numeral m)
    if n == ``OfScientific.ofScientific then
      if let some e := natLit x.appArg! then
        if let some m := natLit x.appFn!.appFn!.appArg! then
          let s := x.appFn!.appArg!
          if e ≤ 256 && (s.isConstOf ``Bool.true || s.isConstOf ``Bool.false) then
            return ← create x (.sci m (s.isConstOf ``Bool.true) e)
    if let some b := headBin n then
      -- We expect homogeneous operands.
      return ← create x (.binary b (← read x.appFn!.appArg!) (← read x.appArg!))
    if let some u := headUnary n then
      return ← create x (.unary u (← read x.appArg!))
    if n == ``HPow.hPow && (x.getArg! 1).isConstOf ``Nat then
      if let some e := natLit x.appArg! then
        if e.log2 ≤ 2048 then return ← create x (.unary (.pow e) (← read x.appFn!.appArg!))
    if n == ``Basis.u then
      if let some i := natLit x.appArg! then
        if ← isDefEq x.appFn!.appArg! Frame.basis then return ← create x (.base (some i))
    if n == ``Basis.q then
      if ← isDefEq x.appArg! Frame.basis then return ← create x (.base none)
    atom x

def readNode (x : Expr) : M Node := read x >>= node

inductive Rel
| le | lt | eq | ne

def rel? (p : Expr) : Option (Rel × Expr × Expr) :=
  if p.isAppOf ``LE.le then some (.le,p.appFn!.appArg!,p.appArg!)
  else if p.isAppOf ``GE.ge then some (.le,p.appArg!,p.appFn!.appArg!)
  else if p.isAppOf ``LT.lt then some (.lt,p.appFn!.appArg!,p.appArg!)
  else if p.isAppOf ``GT.gt then some (.lt,p.appArg!,p.appFn!.appArg!)
  else if p.isAppOf ``Eq then some (.eq,p.appFn!.appArg!,p.appArg!)
  else if p.isAppOf ``Ne then some (.ne,p.appFn!.appArg!,p.appArg!)
  else none

partial def factExpr (p h : Expr) (eqDiff : Bool) : M Unit := withIncRecDepth do
  let p := p.headBeta.consumeMData
  if let some (r,x,y) := rel? p then
    let a ← readNode x; let b ← readNode y
    match r with
    | .le => leBoth a b h
    | .lt => leBoth a b (k ``weaken #[x,y,h])
    | .eq =>
      eqBoth a b h
      if eqDiff then
        for t in #[k ``diff #[x,y,k ``fromEq #[x,y,h]], k ``diff #[y,x,k ``fromEq' #[x,y,h]]] do
          factExpr (← inferType t) t false
    | .ne => throwError "disequality hint"
  else if p.isAppOf ``And then
    let a := p.appFn!.appArg!; let b := p.appArg!
    factExpr a (mkApp3 (mkConst ``And.left) a b h) eqDiff
    factExpr b (mkApp3 (mkConst ``And.right) a b h) eqDiff
  else if let some p ← withDefault <| unfoldDefinition? p then
    factExpr p h eqDiff
  else throwError "unsupported hint: {p}"

def ingest (h : Expr) : M Unit := do factExpr (← inferType h) h false

def useRule (n : Name) (args : Array Expr) : M Unit := ingest (k n args)

/-- Structural difference rules, forming additional nodes. -/
def delta (x y : Node) : M Unit := do
  if x.p.ix == y.p.ix then
    useRule ``subSelf #[x.p.x]
    return
  if let .binary f i j := x.key then
    let a ← node i; let b ← node j
    let args := #[a.p.x,b.p.x]
    if f == .add && y.p.ix == a.p.ix then
      useRule ``cancelA args
      return
    if f == .add && y.p.ix == b.p.ix then
      useRule ``cancelB args
      return
    if f == .sub && y.p.ix == a.p.ix then
      useRule ``cancelS args
      return
  match x.key, y.key with
  | .unary f i, .unary g j =>
    unless f == g do return
    let a := (← node i).p.x; let b := (← node j).p.x
    match f with
    | .neg => useRule ``negSub #[a,b]
    | .inv => useRule ``invSub #[a,b]
    | .abs => pure ()
    | .sqrt => useRule ``sqrtSub #[a,b]
    | .sin => useRule ``K.abs_sin_sub_sin_le #[a,b]
    | .cos => useRule ``K.abs_cos_sub_cos_le #[a,b]
    | .pow n =>
      if n > 8 || rapid (← node i) n then return
      if n == 0 then useRule ``powZeroSub #[a,b]
      else if n == 1 then useRule ``powOneSub #[a,b]
      else if n%2 == 0 then useRule ``powEvenSub #[a,b,mkRawNatLit (n/2)]
      else useRule ``powOddSub #[a,b,mkRawNatLit (n-1)]
  | .binary f i j, .binary g l r =>
    unless f == g do return
    let args := #[(← node i).p.x,(← node j).p.x,(← node l).p.x,(← node r).p.x]
    match f with
    | .add => useRule ``addSub args
    | .sub => useRule ``subSub args
    | .mul => useRule ``mulSub args
    | .div => useRule ``divSub args
    | _ => pure ()
  | _, _ => pure ()

def install (z : Node) : M Unit := do
  for h in ← Config.options.extra z.p.x do ingest h
  match z.key with
  | .atom _ => pure ()
  | .numeral n =>
    fact z ⟨n,.one⟩ (numPF n)
  | .sci m s e =>
    let q : Rat := if s then m / 10^e else m * 10^e
    let w := ⟨q,.one⟩
    let v := #[mkRawNatLit m,mkRawNatLit e]
    fact z w (if s then cert ``sciNeg (v ++ #[w.coeff,yes]) else cert ``sciPos v)
  | .base none => fact z ⟨1,.nil,1⟩ (cert ``ratio #[])
  | .base (some i) => fact z ⟨1,.term i 1 .nil,0⟩ (cert ``unit #[mkRawNatLit i])
  | .unary f i =>
    let x ← node i
    let a := x.p.x
    match f with
    | .neg =>
      eqArrow z.p x.n (k ``ident #[z.p.x])
      eqArrow z.n x.p (k ``asNeg #[a])
    | .inv => recip x z
    | .sqrt =>
      useRule ``K.sqrt_nonneg #[a]
      rule #[x.p] z.p fun d => x.p.get d >>= sqrtU a
      rule #[x.n] z.n fun d => x.n.get d >>= sqrtNegU a
    | .sin => useRule ``K.abs_sin_le_one #[a]
    | .cos => useRule ``K.abs_cos_le_one #[a]
    | .abs =>
      useRule ``absPos #[a]
      useRule ``absEq #[a]
    | .pow n =>
      if let .numeral r := x.key then
        if n ≤ 256 && (r.log2+1)*n ≤ 65536 then
          fact z ⟨(r^n : Nat),.one⟩ (cert ``literalPower #[a,mkRawNatLit n,mkRawNatLit r,numPF r])
          return
      if rapid x n then powerFast x n z
      else if n == 0 then useRule ``powZero #[a]
      else if n == 1 then useRule ``powOne #[a]
      else if n%2 == 0 then useRule ``powEven #[a,mkRawNatLit (n/2)]
      else useRule ``powOdd #[a,mkRawNatLit (n-1)]
  | .binary f i j =>
    let x ← node i; let y ← node j
    let args := #[x.p.x,y.p.x]
    match f with
    | .add => sumBoth x y z (k ``sum args)
    | .sub =>
      -- Keep differences in one orientation; supply a reversal if needed.
      if i < j then
        useRule ``diffNeg args
      else
        sumBoth z y x (k ``sumSub args)
        delta x y
    | .mul =>
      product x y z
      if i == j then useRule ``square #[x.p.x]
    | .div => useRule ``divEq args
    | .max => supRule x y z
    | .min => useRule ``minEq args

def build : M Unit := do
  let mut i := 0
  let mut edges := ({} : Std.HashMap Nat (List (Nat × Node)))
  repeat
    if i == (← get).nodes.size then break
    let z ← node i
    install z
    if let .binary .sub j r := z.key then
      if r < j then edges := edges.insert j ((r,z)::edges.getD j [])
    i := i+1
  -- x-y + y-z = x-z
  for (j,es) in edges do
    for (l,x) in es do
      for (r,y) in edges.getD l [] do
        if let some k' := (← get).keys[Key.binary .sub j r]? then
          sumBoth x y (← node k') (k ``triangle #[(← node j).p.x,(← node l).p.x,(← node r).p.x])

end

section
variable [Frame]

/-- Prefer a strictly sharper bound. When the small parameter gets
involved, this test can leave incomparable bounds on the table. -/
def better (new : W) (old : Option U) : Bool :=
  match old with
  | none => true
  | some u => covers new u.w && !(covers u.w new)

def small (w : W) : Bool :=
  w.q.den.log2 ≤ 65536 && w.q.num.natAbs.log2 ≤ 65536

def propagate (g : Graph) : CoreM Data := do
  let mut d : Data := Array.replicate (2*g.nodes.size) none
  let mut last := Array.replicate d.size 0
  for i in [:64] do
    Core.checkSystem "measure"
    let mut changed := false
    for r in g.rules do
      if i == 0 || r.deps.any (fun j => last[j]! ≥ i) then
        if let some u := r.step d then
          let v := round u.w
          if small v && better v (r.out.get d) then
            d := d.set! r.out.ix (some ⟨v,pay r.out.x u v⟩)
            last := last.set! r.out.ix (i+1)
            changed := true
    if !changed then break
  return d
end

/-! ### Proof construction -/

def Degree.desc : Degree → String
  | nil => ""
  | term i a s => s!"·{i}^{a}" ++ s.desc

def W.desc (w : W) : String :=
  let short := if w.q.den.log2 < 60 && w.q.num.natAbs.log2 < 60 then toString w.q else
    let e := log w.q
    "≈" ++ toString ((w.q * 1000 / dyadic e).floor) ++ "e-3·2^" ++ toString e
  short ++ w.s.d.desc ++ if w.s.e == 0 then "" else s!"·q^{w.s.e}"

def Node.desc (n : Node) (d : Data) : MessageData :=
  let hi := (n.p.get d).map (·.w.desc) |>.getD "?"
  let lo := (n.n.get d).map (·.w.negative.desc) |>.getD "?"
  m!"[{lo}, {hi}] : {n.p.x}"

abbrev Check := Data → Except MessageData Expr

section
variable [Frame] [Config]

def cmpGoal (x y : Expr) (strict : Bool) : M Check := do
  let a ← readNode x; let b ← readNode y
  let z ← readNode (← mkSub x y)
  return fun d => do
    if let some p := z.p.get d then
      if strict then
        if p.w.q < 0 then return k ``lt #[x,y,cert ``negLt #[z.p.x,p.w.expr,p.pf,yes]]
      else
        if p.w.q ≤ 0 then return k ``le #[x,y,nonposPF z.p.x p]
    throw m!"couldn't compare{if strict then " strictly" else ""}\n{a.desc d}\n{b.desc d}\n{z.desc d}"

partial def goal (p : Expr) : M Check := withIncRecDepth do
  let p := p.headBeta.consumeMData
  if let some (r,x,y) := rel? p then
    match r with
    | .le => cmpGoal x y false
    | .lt => cmpGoal x y true
    | .eq =>
      let a ← cmpGoal x y false
      let b ← cmpGoal y x false
      return fun d => do return k ``leftEq #[x,y,← a d,← b d]
    | .ne =>
      let a ← cmpGoal x y true
      let b ← cmpGoal y x true
      return fun d => do
        if let .ok t := a d then return k ``ne #[x,y,t]
        return k ``ne' #[x,y,← b d]
  else if p.isAppOf ``And then
    let x := p.appFn!.appArg!; let y := p.appArg!
    let a ← goal x; let b ← goal y
    return fun d => do return mkApp4 (mkConst ``And.intro) x y (← a d) (← b d)
  else if let some p ← withDefault <| unfoldDefinition? p then
    goal p
  else throwError "unsupported goal {p}"

end

def prove (opts : Options) (z B goalType : Expr) (hints links : Array Expr)
    (observe : Bool := false) : MetaM Expr := withImplicit do
  let _ : Frame := ⟨z,B⟩
  let _ : Config := ⟨opts⟩
  let ((want,ns),g) ← StateRefT'.run (do
    let ns ← links.mapM readNode
    let want ← goal goalType
    for h in hints do factExpr (← inferType h) h true
    build
    return (want,ns)) {}
  let d ← propagate g
  if observe then
    for n in ns do logInfo (n.desc d)
  match want d with
  | .ok t => return t
  | .error err => throwError err

open Elab Tactic

def run (opts : Options) (B : Term) (hints links : Array Term)
    (observe : Bool) : TacticM Unit :=
  closeMainGoalUsing `viaWeights fun p _ => do
    let b ← elabTerm B none
    let z ← synthInstance (mkConst ``Zoom)
    let hs ← hints.mapM (elabTerm · none)
    let ls ← links.mapM (elabTerm · (some (mkApp (mkConst ``K) z)))
    prove opts z (← instantiateMVars b) (← instantiateMVars p)
      (← hs.mapM instantiateMVars) (← ls.mapM instantiateMVars) observe

/-- Interval propagation in K using a `Basis`. Explicit hints only.
K inequalities with canonical operation syntax, no metavariables; one ambient zoom.
Supply extra K terms with `with` to suggest intermediate nodes
(e.g., when adding estimates for two differences).
Use consistent syntax (including order of operands).
-/
scoped syntax "viaWeights " ("+show ")? term:max (" [" term,* "]")? (" with " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| viaWeights $[+show%$examine]? $b $[[$hs,*]]? $[with [$es,*]]?) =>
  run {} b (hs.map (·.getElems) |>.getD #[]) (es.map (·.getElems) |>.getD #[]) examine.isSome

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure
