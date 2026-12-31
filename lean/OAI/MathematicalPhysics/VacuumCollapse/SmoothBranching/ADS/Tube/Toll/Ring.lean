module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll

/-!
# Polynomial identities in the toll signature

See tactic `tollring` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Ring

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

@[expose] public section

noncomputable section

/-! ## Certificate lemmas -/

structure Bundle where
  carrier : Type
  [add : AddCommGroup carrier]
  [vec : Module ℝ carrier]

instance : CoeSort Bundle Type := ⟨Bundle.carrier⟩
attribute [instance] Bundle.add Bundle.vec

abbrev bun (X : Type) [AddCommGroup X] [Module ℝ X] : Bundle := ⟨X⟩
abbrev R : Bundle := bun ℝ

variable (E F G : Bundle)

def zero : E := 0

def step (a : ℝ) (x p : E) : E := a • x + p

lemma zz : (0:E) = 0 := rfl
lemma atom (x : E) : x = step E 1 x 0 := by simp [step]
lemma scalar (x : ℝ) : x = step R x 1 0 := by
  exact ((add_zero _).trans (mul_one x)).symm

lemma zeroAdd (p : E) : 0 + p = p := zero_add _
lemma addZero (p : E) : p + 0 = p := add_zero _

lemma stepLeft (a : ℝ) (x p q r : E) (h : p + q = r) :
    step E a x p + q = step E a x r := by rw [← h, step, add_assoc]; rfl
lemma stepRight (a : ℝ) (x p q r : E) (h : p + q = r) :
    p + step E a x q = step E a x r := by rw [← h, step, add_left_comm]; rfl

lemma stepBoth (a b : ℝ) (x p q r : E) (h : p + q = r) :
    step E a x p + step E b x q = step E (a+b) x r := by
  simp only [step, add_smul, ← h]
  rw [add_add_add_comm]

lemma scaleZero (a : ℝ) : a • (0:E) = 0 := smul_zero a
lemma scaleOne (p : E) : (1:ℝ) • p = p := one_smul ℝ _
lemma scaleStep (a b : ℝ) (x p r : E) (h : a • p = r) :
    a • step E b x p = step E (a*b) x r := by
  rw [← h, step, smul_add, smul_smul]; rfl
lemma scaleStepOne (a : ℝ) (x p r : E) (h : a • p = r) :
    a • step E 1 x p = step E a x r := by
  simpa only [mul_one] using scaleStep E a 1 x p r h

lemma mapZero (f : E → F) (hf : IsLinearMap ℝ f) : f 0 = 0 := hf.map_zero

lemma mapStep (f : E → F) (hf : IsLinearMap ℝ f) (a : ℝ)
    (x p : E) (t u v r : F) (hx : f x = t) (hs : a • t = u)
    (hp : f p = v) (hr : u + v = r) : f (step E a x p) = r := by
  rw [step, hf.map_add, hf.map_smul, hx, hs, hp, hr]

lemma left (B : E → F → G) (h : IsBilinearMap ℝ B) (y : F) :
    IsLinearMap ℝ (fun x => B x y) :=
  ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩
lemma right (B : E → F → G) (h : IsBilinearMap ℝ B) (x : E) :
    IsLinearMap ℝ (B x) :=
  ⟨fun _ _ => h.add_right .., fun _ _ => h.smul_right ..⟩

lemma map (f : E → F) (x p : E) (r : F) (hx : x = p) (hr : f p = r) :
    f x = r := by rw [hx, hr]
lemma bi (B : E → F → G) (x p : E) (y q : F) (r : G)
    (hx : x = p) (hy : y = q) (hr : B p q = r) : B x y = r := by rw [hx, hy, hr]

lemma add (x p y q r : E) (hx : x = p) (hy : y = q) (hr : p + q = r) :
    x + y = r := by rw [hx, hy, hr]
lemma neg (x p r : E) (hx : x = p) (hr : (-1:ℝ) • p = r) :
    -x = r := by rw [hx, ← hr, neg_one_smul]

lemma sub (x p y q n r : E) (hx : x = p) (hy : y = q)
    (hn : (-1:ℝ) • q = n) (hr : p + n = r) : x - y = r := by
  rw [sub_eq_add_neg, hx, hy, ← hr, ← hn, neg_one_smul]

lemma getScalar (x c : ℝ) (h : x = step R c 1 0) : x = c :=
  h.trans (scalar c).symm
lemma smul (x c : ℝ) (y p r : E) (hx : x = c) (hy : y = p)
    (hr : c • p = r) : x • y = r := by rw [hx, hy, hr]

lemma doneStep (a : ℝ) (x p : E) (ha : a = 0) (hp : p = 0) :
    step E a x p = 0 := by rw [step, ha, hp, zero_smul, zero_add]

lemma done (x y p : E) (h : x - y = p) (hp : p = 0) : x = y :=
  sub_eq_zero.mp (h.trans hp)

end
end

public meta section

open Lean Meta
open Toll.Tactic

structure Space where
  ty : Expr
  bun : Expr
  isReal : Bool
  deriving Inhabited

/-- Vector normal form: linear combination with arbitrary scalar
coefficients; atoms in decreasing order of index. In the real space
the only atom is 1. -/
inductive Form where
  | nil (e : Expr)
  | cons (i : Nat) (c x : Expr) (p : Form) (e : Expr)
  deriving Inhabited

def Form.e : Form → Expr
  | .nil e | .cons _ _ _ _ e => e

def Space.nil (s : Space) : Form := .nil (call ``zero #[s.bun])

def Space.cons (s : Space) (i : Nat) (c x : Expr) (p : Form) : Form :=
  .cons i c x p (call ``step #[s.bun, c, x, p.e])

structure Result where
  p : Form
  pf : Expr
  deriving Inhabited

structure Ops where
  zero : Expr
  one : Expr
  negOne : Expr
  add : Expr
  mul : Expr

def initOps : MetaM Ops := do
  let z ← mkNumeral (mkConst ``Real) 0
  let o ← mkNumeral (mkConst ``Real) 1
  return ⟨z, o, ← mkAppM ``Neg.neg #[o],
    (← mkAdd z z).appFn!.appFn!, (← mkMul z z).appFn!.appFn!⟩

structure Cache where
  index : Nat := 1
  atoms : Std.HashMap Name (List (Nat × Expr × Expr)) := ∅
  spaces : Std.HashMap Expr Space := ∅
  parsed : Std.HashMap Expr Result := ∅
  zeros : Std.HashMap Expr Expr := ∅

abbrev M := StateRefT Cache MetaM

def space (ty : Expr) : M Space := do
  if let some s := (← get).spaces[ty]? then return s
  let s ← if ← isDefEq ty (mkConst ``Real) then
      pure (⟨ty, mkConst ``R, true⟩ : Space)
    else
      pure ⟨ty, ← mkAppOptM ``bun #[ty, none, none], false⟩
  modify fun c => { c with spaces := c.spaces.insert ty s }
  return s

def intern (s : Space) (x : Expr) : M (Nat × Expr) := do
  let k := x.getAppFn.constName?.getD .anonymous
  let g := (← get).atoms.getD k []
  for (i, ty, y) in g do
    if x == y || ((← isDefEq ty s.ty) && (← isDefEq y x)) then
      return (i, y)
  let i := (← get).index
  modify fun c => { c with index := i+1, atoms := c.atoms.insert k ((i, s.ty, x) :: g) }
  return (i, x)

def atomForm (o : Ops) (s : Space) (x : Expr) : M Result := do
  if s.isReal then
    return ⟨s.cons 0 x o.one s.nil, call ``scalar #[x]⟩
  let (i, x) ← intern s x
  return ⟨s.cons i o.one x s.nil, call ``atom #[s.bun, x]⟩

partial def sum (o : Ops) (s : Space) (p q : Form) : M Result := withIncRecDepth do
  match p, q with
  | .nil _, _ => return ⟨q, call ``zeroAdd #[s.bun, q.e]⟩
  | _, .nil _ => return ⟨p, call ``addZero #[s.bun, p.e]⟩
  | .cons i c x p' _, .cons j d y q' _ =>
    if i > j then
      let ⟨r,h⟩ ← sum o s p' q
      return ⟨s.cons i c x r, call ``stepLeft #[s.bun, c, x, p'.e, q.e, r.e, h]⟩
    if i < j then
      let ⟨r,h⟩ ← sum o s p q'
      return ⟨s.cons j d y r, call ``stepRight #[s.bun, d, y, p.e, q'.e, r.e, h]⟩
    let ⟨r,h⟩ ← sum o s p' q'
    return ⟨s.cons i (mkApp2 o.add c d) x r,
      call ``stepBoth #[s.bun, c, d, x, p'.e, q'.e, r.e, h]⟩

partial def scale (o : Ops) (s : Space) (a : Expr) (p : Form) : M Result := withIncRecDepth do
  if a == o.one then return ⟨p, call ``scaleOne #[s.bun, p.e]⟩
  match p with
  | .nil _ => return ⟨p, call ``scaleZero #[s.bun, a]⟩
  | .cons i c x p' _ =>
    let ⟨r,h⟩ ← scale o s a p'
    if c == o.one then
      return ⟨s.cons i a x r, call ``scaleStepOne #[s.bun, a, x, p'.e, r.e, h]⟩
    return ⟨s.cons i (mkApp2 o.mul a c) x r,
      call ``scaleStep #[s.bun, a, c, x, p'.e, r.e, h]⟩

partial def applyLinear (o : Ops) (s t : Space) (f hf : Expr)
    (op : Expr → M Result) (p : Form) : M Result := withIncRecDepth do
  match p with
  | .nil _ => return ⟨t.nil, call ``mapZero #[s.bun, t.bun, f, hf]⟩
  | .cons _ a x p' _ =>
    let ⟨v,hv⟩ ← applyLinear o s t f hf op p'
    let ⟨z,hz⟩ ← op x
    let ⟨u,hu⟩ ← scale o t a z
    let ⟨r,hr⟩ ← sum o t u v
    return ⟨r, call ``mapStep #[s.bun, t.bun, f, hf, a, x, p'.e, z.e, u.e,
      v.e, r.e, hz, hu, hv, hr]⟩

def applyBi (o : Ops) (s t g : Space) (b hb : Expr) (p q : Form) : M Result := do
  let f := Expr.lam `x s.ty (mkApp2 b (.bvar 0) q.e) .default
  let hf := call ``left #[s.bun, t.bun, g.bun, b, hb, q.e]
  let op (x : Expr) : M Result :=
    let j := mkApp b x
    let hj := call ``right #[s.bun, t.bun, g.bun, b, hb, x]
    applyLinear o t g j hj (fun y => atomForm o g (mkApp j y)) q
  applyLinear o s g f hf op p

def takeScalar (o : Ops) (x : Expr) (r : Result) : M (Expr × Expr) :=
  match r.p with
  | .nil _ => pure (o.zero, r.pf)
  | .cons 0 c _ (.nil _) _ => pure (c, call ``getScalar #[x, c, r.pf])
  | _ => throwError "Not scalar form"

def minus (o : Ops) (s : Space) (x y : Expr) (rx ry : Result) : M Result := do
  let ⟨p,hp⟩ := rx
  let ⟨q,hq⟩ := ry
  let ⟨n,hn⟩ ← scale o s o.negOne q
  let ⟨r,hr⟩ ← sum o s p n
  return ⟨r, call ``sub #[s.bun, x, p.e, y, q.e, n.e, r.e, hp, hq, hn, hr]⟩

/-! ### Recognition -/

/-- Expose pointwise operations (e.g. a sum of fields at some point). -/
partial def expose (e : Expr) : MetaM Expr :=
  withIncRecDepth <| withTransparency .default do
    let e ← withConfig (fun c => {c with zetaDelta := false}) <| whnfCore e
    let some n := e.getAppFn.constName? | return e
    let unfold : Bool := if let some arity := liftArity? n then
      e.getAppNumArgs > arity
    else n == ``Function.comp || n == ``id
    if unfold then
      if let some x ← unfoldDefinition? e then return ← expose x
    return e

partial def read (o : Ops) (m : Method) (s : Space) (e : Expr) : M Result := withIncRecDepth do
  let e ← Core.betaReduce (← expose e)
  if let some r := (← get).parsed[e]? then return r
  let r ← go e
  modify fun c => { c with parsed := c.parsed.insert e r }
  return r
where
  go (e : Expr) : M Result := do
    let hd := e.getAppFn.constName?.getD .anonymous
    let ar := liftArity? hd == some e.getAppNumArgs
    if ar && (hd == ``Zero.zero ||
        (hd == ``OfNat.ofNat && e.appFn!.appArg!.rawNatLit? == some 0)) then
      return ⟨s.nil, call ``zz #[s.bun]⟩
    let .app f y := e | atomForm o s e
    if ar && hd == ``Neg.neg then
      let ⟨p,hp⟩ ← read o m s y
      let ⟨r,hr⟩ ← scale o s o.negOne p
      return ⟨r, call ``neg #[s.bun, y, p.e, r.e, hp, hr]⟩

    if let .app b x := f then
      if ar && (hd == ``HAdd.hAdd || hd == ``Add.add) then
        let ⟨p,hp⟩ ← read o m s x
        let ⟨q,hq⟩ ← read o m s y
        let ⟨r,hr⟩ ← sum o s p q
        return ⟨r, call ``add #[s.bun, x, p.e, y, q.e, r.e, hp, hq, hr]⟩
      if ar && (hd == ``HSub.hSub || hd == ``Sub.sub) then
        return ← minus o s x y (← read o m s x) (← read o m s y)
      if ar && ((hd == ``HSMul.hSMul || hd == ``SMul.smul) ||
          ((hd == ``HMul.hMul || hd == ``Mul.mul) && s.isReal)) &&
          (← isDefEq (← inferType x) (mkConst ``Real)) then
        let R ← space (mkConst ``Real)
        let (c,hc) ← takeScalar o x (← read o m R x)
        let ⟨p,hp⟩ ← read o m s y
        let ⟨r,hr⟩ ← scale o s c p
        return ⟨r, call ``smul #[s.bun, x, c, y, p.e, r.e, hc, hp, hr]⟩

      if let some rule ← resolve m ``IsBilinearMap #[b] then
        let t ← space (← inferType x)
        let g ← space (← inferType y)
        let ⟨p,hp⟩ ← read o m t x
        let ⟨q,hq⟩ ← read o m g y
        let ⟨r,hr⟩ ← applyBi o t g s b rule.pf p q
        return ⟨r, call ``bi #[t.bun, g.bun, s.bun, b, x, p.e, y, q.e, r.e, hp, hq, hr]⟩
    if let some rule ← resolve m ``IsLinearMap #[f] then
      let t ← space (← inferType y)
      let ⟨p,hp⟩ ← read o m t y
      let ⟨r,hr⟩ ← applyLinear o t s f rule.pf (fun z => atomForm o s (mkApp f z)) p
      return ⟨r, call ``map #[t.bun, s.bun, f, y, p.e, r.e, hp, hr]⟩
    atomForm o s e

def scalarZero (o : Ops) (x : Expr) : M Expr := do
  if let some pf := (← get).zeros[x]? then return pf
  let pf ← arithmetic (← mkEq x o.zero) #[]
  modify fun c => { c with zeros := c.zeros.insert x pf }
  return pf

partial def formZero (o : Ops) (s : Space) (p : Form) : M Expr := withIncRecDepth do
  match p with
  | .nil _ => return call ``zz #[s.bun]
  | .cons _ a x p' _ =>
    let ha ← try scalarZero o a
      catch e => throwError "Coefficient {a} of {x} not shown zero:{indentD e.toMessageData}"
    return call ``doneStep #[s.bun, a, x, p'.e, ha, ← formZero o s p']

def proveIn (goal : Expr) (hs : Array Expr) : M Expr := do
  if goal.hasMVar || hs.any Expr.hasMVar then
    throwError "Resolve metavariables before tollring"
  let some (t,x,y) := goal.consumeMData.headBeta.consumeMData.eq? | throwError "Expected equality"
  let m : Method := {localRules := ← hs.mapM fun h => do
    let t ← instantiateMVars (← inferType h)
    if t.hasMVar then throwError "Unresolved metavariables in type of hint"
    if (keys? t.getForallBody).isNone then throwError "Expected rule"
    return (h,t) }
  let o ← initOps
  let s ← space t
  let ⟨p,hp⟩ ← minus o s x y (← read o m s x) (← read o m s y)
  return call ``done #[s.bun, x, y, p.e, hp, ← formZero o s p]

def prove (goal : Expr) (hs : Array Expr) : MetaM Expr :=
  withImplicit <| (proveIn goal hs).run' {}

open Elab Toll.Tactic Lean.Elab.Tactic Lean.Meta.Tactic

/-- Polynomial normalization with linear and bilinear operations.

* Equality goals in a real module (in Type).
* `tollring`, `tollring [h₁, h₂, ...]`. Hints are linearity rules; also
  uses the toll rule registry (`[toll_rule]`). See Tube.Toll.
* Supports `+ - 0`, real scalar multiplication, and real multiplication.
  Assumes homogeneous operations in the usual instances throughout
  (otherwise expect errors at kernel time). Atoms matched in instances
  transparency, with same head constant for vector atoms.
* Apply pointwise (after `funext` as needed). Exposes e.g. `(f+g) x`
  as `f x + g x`. Does not apply linearity through slot evaluation: for
  `B a b i` register a bilinear operation `B' i a b` instead.
* Coefficients (including results of real-valued linear/bilinear operations)
  handled by real arithmetic (`rarith` or `darith`). E.g. powers or
  rationals can work if not needing further expansions inside.
* Expands expressions into formal linear combinations. Intended for
  fairly small expansions.
-/
scoped syntax &"tollring" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| tollring $[[$hs,*]]?) =>
  closeMainGoalUsing `tollring fun goal _ => do
    let hints ← (hs.map (·.getElems) |>.getD #[]).mapM (fun h => elabTerm h none)
    Ring.prove (← instantiateMVars goal) (← hints.mapM instantiateMVars)

end
end

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) (a : ℝ)
variable (L : E → ℝ) (B : E → E → E)

example : a • (x+y) - a • y = a • x := by tollring

example (h : IsBilinearMap ℝ B) :
    B (x+a • y) (x-a • y) =
      B x x + a • (B y x - B x y) - (a^2) • B y y := by
  tollring [h]

example (hL : IsLinearMap ℝ L) (h : IsBilinearMap ℝ B) :
    B x ((L x - L y) • x) = B (L (x-y) • x) x := by
  tollring [hL, h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Ring
