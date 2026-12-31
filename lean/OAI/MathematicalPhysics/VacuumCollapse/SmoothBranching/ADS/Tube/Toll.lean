module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Arithmetic rules for valuation estimates

In the tube argument many estimates are bookkeeping for *bounded*
maps. The exponents add under composition and products; under
addition of terms one takes the minimum. Here is a tactic to make
this calculus easier in fairly rich settings with different types of
bounds.

## `toll`

Write `toll [h₁, h₂, ...]` (only uses explicit hints and registered rules).
Works for estimates on hypervalues in a finite-dimensional normed
real space, possibly families of them like spacetime fields. These
can be:

* Pointwise size bounds.
* Bounds in norms, e.g. weighted L².
* Estimates for all derivatives at once.
* Such estimates together with assertions like smoothness.

The tactic combines such estimates for *pointwise* operations like a
bilinear coupling. Of course this depends on the rules: e.g. can
multiply L∞ with L², not two L² into L². This file gives a framework
for treating many cases uniformly. See `Tube.Basic` for examples.

### Usage

* Resolve metavariables first.
* Goal: `P v x` for a registered estimate `P`, varying `v : ℝ` and
  value `x`. Or `Gain P v x`, `Ghost P x`, `Mild P x` (respectively:
  strict improvement; all powers; some power). Use these canonical
  spellings, no aliases.
* Hints: proofs of such estimates, for the same kind of data (e.g.,
  on spacetime fields), not necessarily the same target fiber, not
  necessarily the same kind of estimate. Also real arithmetic hints
  as for `darith`. Or rules (e.g. a local linearity lemma).
* Like many algebraic tactics this assumes canonical representations
  and instances throughout, e.g. `+` is same-type vector addition,
  `0` the usual zero, linearity over ℝ, same instances defeq on both
  sides of a match. So misuse can lead to kernel rejection.

### How it works

Deterministic bottom-up synthesis. Terms recognized syntactically,
after some reduction to expose pointwise operations.

* E.g. for field estimates looks at expression evaluated at generic
  ultrafilter index *and* spacetime point. Supports `+`, `-`, `•`
  written as field operations as well.
* If a subterm matches a hint, take the **first** such; otherwise:
  * zero (given the *target* kind);
  * add, sub, neg; pair;
  * pointwise `B x y`, fixed registered bilinear map
    (`IsBilinearMap`). One input can be a constant if the other
    has a bound (treat constant right if both);
  * pointwise registered linear map (`IsLinearMap`);
  * indexing `x i` (finite array, fixed index).
* Binary: try to find rule matching input kinds in this order, else
  in opposite.
* Pair/add/sub: weaken left kind to right if possible, else right to left,
  else both to target kind. Then weaken both grades to the weaker one
  (try right grade first), else try target grade.
* Grade comparison (e.g., matching goal) and rule side conditions use
  `rarith`/`darith`, so make sure to expose any needed exponents
  (e.g. with an equation hint).
* No backtracking to try different inputs to a rule. Sometimes useful
  to make an intermediate bound explicit as another hint.
* For small to moderate expressions and contexts. Beware of expensive
  defeq in particular for composite spaces.

### Registering rules

Each kind of estimate is given a **basket**: the type of generic point
and, polymorphically over finite-dimensional targets, the estimates on
functions out of that type. The basket must certify the usual linear laws.
See `Toll.Basket`.

Use attribute `[toll_rule]`. Conclusions:

* `SyntaxFor` associates a particular surface syntax to the underlying
  basket, point-evaluation method, and witnesses the equivalence.
  Use a lambda for the readout to expose operations. The basket may
  depend on parameters, like a derivative rate.
* `Times` (product law) or `Weaker` (comparison). Optional shift (+)
  in exponent.
* `IsLinearMap ℝ`, `IsBilinearMap ℝ`.

Rules looked up by the head symbol of: estimate; first basket; or (for
linearity) function. Use these syntactic shapes (η ok at head). Then
matching (instances transparency): estimate predicate, both input
baskets, both baskets in `Weaker`, or function itself, respectively.
Unmatched arguments must be instance implicit, real arithmetic, or
further linearity (keep nesting shallow). Use higher priority (e.g.
`[toll_rule 1200]`) to prefer a more specific `Times` rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed

/-! ## Bounds with real exponents -/

variable {α : Type*}

/-- An improvement of a bound (by a definite positive power). -/
def Gain (P : ℝ → α → Prop) (v : ℝ) (x : α) : Prop :=
  ∃ a > v, P a x

/-- Indefinitely good bound. -/
def Ghost (P : ℝ → α → Prop) (x : α) : Prop :=
  ∀ a, P a x

/-- Some bound. -/
def Mild (P : ℝ → α → Prop) (x : α) : Prop :=
  ∃ a, P a x

namespace Toll

/-- Four kinds of estimates. -/
inductive Grade where
  | base (a : ℝ)
  | gain (a : ℝ)
  | ghost
  | mild

namespace Grade

def holds (p : ℝ → Prop) : Grade → Prop
  | base a => p a
  | gain a => ∃ v > a, p v
  | ghost => ∀ v, p v
  | mild => ∃ v, p v

/-- Strength comparison. -/
def stronger : Grade → Grade → Prop
  | ghost, _ | _, mild => True
  | _, ghost | mild, _ => False
  | base a, base b | gain a, base b | gain a, gain b => b ≤ a
  | base a, gain b => b < a

def shift (k : ℝ) : Grade → Grade
  | base a => base (a + k)
  | gain a => gain (a + k)
  | ghost => ghost
  | mild => mild

def combine : Grade → Grade → Grade
  | ghost, _ | _, ghost => ghost
  | mild, _ | _, mild => mild
  | base a, base b => base (a + b)
  | gain a, base b | base a, gain b | gain a, gain b => gain (a + b)

variable {p q r : ℝ → Prop} {a b : Grade}

theorem holds_some (h : holds p a) : ∃ v, p v := by
  cases a with
  | base v => exact ⟨v, h⟩
  | gain v => obtain ⟨w, _, h⟩ := h; exact ⟨w, h⟩
  | ghost => exact ⟨0, h 0⟩
  | mild => exact h

theorem holds_all (h : ∀ v, p v) : holds p a := by
  cases a with
  | base v => exact h v
  | gain v => exact ⟨v + 1, lt_add_one _, h _⟩
  | ghost => exact h
  | mild => exact ⟨0, h 0⟩

theorem weaken (hp : Antitone p) (hab : stronger a b)
    (h : holds p a) : holds p b := by
  match a, b with
  | ghost, _ => exact holds_all h
  | _, mild => exact holds_some h
  | base v, base _ => exact hp hab h
  | base v, gain _ => exact ⟨v, hab, h⟩
  | gain v, base _ =>
    obtain ⟨w, hvw, h⟩ := h
    exact hp (le_trans hab hvw.le) h
  | gain v, gain _ =>
    obtain ⟨w, hvw, h⟩ := h
    exact ⟨w, lt_of_le_of_lt hab hvw, h⟩
  | base _, ghost | gain _, ghost | mild, ghost | mild, base _ | mild, gain _ =>
    exact False.elim hab

theorem mono (hpq : ∀ v, p v → q v) (h : holds p a) : holds q a := by
  cases a with
  | base v => exact hpq v h
  | gain v =>
    obtain ⟨w, hvw, h⟩ := h
    exact ⟨w, hvw, hpq w h⟩
  | ghost => exact fun w => hpq w (h w)
  | mild => obtain ⟨w, h⟩ := h; exact ⟨w, hpq w h⟩

theorem two (hp : Antitone p) (hq : Antitone q) (h : holds p a) (g : holds q a) :
    holds (fun v => p v ∧ q v) a := by
  cases a with
  | base _ => exact ⟨h, g⟩
  | gain v =>
    obtain ⟨w, hvw, h⟩ := h
    obtain ⟨s, hvs, g⟩ := g
    exact ⟨min w s, lt_min hvw hvs, hp (min_le_left ..) h, hq (min_le_right ..) g⟩
  | ghost => exact fun w => ⟨h w, g w⟩
  | mild =>
    obtain ⟨w, h⟩ := h
    obtain ⟨s, g⟩ := g
    exact ⟨min w s, hp (min_le_left ..) h, hq (min_le_right ..) g⟩

theorem shifted (k : ℝ) (hpq : ∀ v, p v → q (v + k)) (h : holds p a) :
    holds q (shift k a) := by
  cases a with
  | base v => exact hpq v h
  | gain v =>
    obtain ⟨w, hvw, h⟩ := h
    exact ⟨_, add_lt_add_left hvw _, hpq w h⟩
  | ghost =>
    intro w
    simpa only [sub_add_cancel] using hpq (w - k) (h _)
  | mild =>
    obtain ⟨w, h⟩ := h
    exact ⟨_, hpq w h⟩

theorem combined (hr : ∀ v w, p v → q w → r (v + w)) (h : holds p a) (g : holds q b) :
    holds r (combine a b) := by
  have hmild : holds r mild := by
    obtain ⟨v, h⟩ := holds_some h
    obtain ⟨w, g⟩ := holds_some g
    exact ⟨_, hr v w h g⟩
  match a, b with
  | ghost, _ =>
    apply holds_all
    obtain ⟨w, g⟩ := holds_some g
    intro s
    simpa only [sub_add_cancel] using hr (s - w) w (h _) g
  | _, ghost =>
    apply holds_all
    obtain ⟨v, h⟩ := holds_some h
    intro s
    simpa only [add_sub_cancel] using hr v (s - v) h (g _)
  | mild, base _ | mild, gain _ | mild, mild
  | base _, mild | gain _, mild => exact hmild
  | base v, base w => exact hr v w h g
  | gain v, base w =>
    obtain ⟨x, hvx, h⟩ := h
    exact ⟨_, add_lt_add_left hvx _, hr x w h g⟩
  | base v, gain w =>
    obtain ⟨y, hwy, g⟩ := g
    exact ⟨_, add_lt_add_right hwy _, hr v y h g⟩
  | gain v, gain w =>
    obtain ⟨x, hvx, h⟩ := h
    obtain ⟨y, hwy, g⟩ := g
    exact ⟨_, add_lt_add hvx hwy, hr x y h g⟩

end Grade

/-! ## Type-uniform estimates -/

/-- Bundle of norms and finite-dimensional space structure. -/
structure Fiber where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  [fd : FiniteDimensional ℝ carrier]

instance : CoeSort Fiber Type := ⟨Fiber.carrier⟩
attribute [instance] Fiber.group Fiber.space Fiber.fd

abbrev fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Fiber := ⟨E⟩

/-- A kind of bound for values indexed by D (e.g. a field). -/
structure Basket (D : Type) where
  test {E : Fiber} : ℝ → (D → E) → Prop
  mono {E : Fiber} {x : D → E} {a b : ℝ} (hle : b ≤ a) : test a x → test b x
  zero {E : Fiber} (a : ℝ) : test a (fun _ => (0 : E))
  add {E : Fiber} {x y : D → E} {a : ℝ} :
    test a x → test a y → test a (fun d => x d + y d)
  map {E F : Fiber} {f : E → F} {x : D → E} {a : ℝ} :
    IsLinearMap ℝ f → test a x → test a (fun d => f (x d))

variable {D : Type}

def bump : Option ℝ → ℝ → ℝ
  | none, a => a
  | some k, a => a + k

/-- Convert bounds, with possible shift of the order. -/
def Weaker (P Q : Basket D) (k : Option ℝ := none) : Prop :=
  ∀ {E : Fiber} {x : D → E} {a : ℝ}, P.test a x → Q.test (bump k a) x

/-- Rule for pointwise products, with possible shift of the order. -/
def Times (P Q S : Basket D) (k : Option ℝ := none) : Prop :=
  ∀ {E F G : Fiber} {f : E → F → G} {x : D → E} {y : D → F} {a b : ℝ},
    IsBilinearMap ℝ f → P.test a x → Q.test b y →
      S.test (bump k (a + b)) (fun d => f (x d) (y d))

/-- Registration of surface syntax and relationship to the underlying basket. -/
def SyntaxFor {X : Type} (est : ℝ → X → Prop) (P : Basket D) (E : Fiber)
    (readout : X → D → E) : Prop :=
  ∀ x a, est a x ↔ P.test a (readout x)

/-- Evaluation of a Grade on a Basket. -/
def At (P : Basket D) (E : Fiber) (a : Grade) (x : D → E) : Prop :=
  a.holds (fun v => P.test v x)

/-! ## Rules used by the tactic -/

def raise (k : Option ℝ) (a : Grade) : Grade :=
  match k with
  | none => a
  | some v => a.shift v

theorem raised (k : Option ℝ) (p q : ℝ → Prop) (hpq : ∀ v, p v → q (bump k v))
    (a : Grade) (h : a.holds p) : (raise k a).holds q := by
  cases k with
  | none => exact Grade.mono hpq h
  | some v => exact Grade.shifted v hpq h

theorem readBound {X : Type} (est : ℝ → X → Prop) (P : Basket D) (E : Fiber)
    (r : X → D → E) (h : SyntaxFor est P E r) (a : Grade) (x : X) :
    a.holds (fun v => est v x) → At P E a (r x) := Grade.mono fun v => (h x v).mp

theorem writeBound {X : Type} (est : ℝ → X → Prop) (P : Basket D) (E : Fiber)
    (r : X → D → E) (h : SyntaxFor est P E r) (a : Grade) (x : X) :
    At P E a (r x) → a.holds (fun v => est v x) := Grade.mono fun v => (h x v).mpr

namespace Laws

theorem mono (P : Basket D) (E : Fiber) (a b : Grade) (x : D → E) (hab : a.stronger b)
    (hx : At P E a x) : At P E b x :=
  Grade.weaken (fun _ _ h => P.mono h) hab hx

theorem cast (P Q : Basket D) (k : Option ℝ) (E : Fiber) (a : Grade)
    (x : D → E) (hpq : Weaker P Q k) (hx : At P E a x) :
    At Q E (raise k a) x :=
  raised _ _ _ (fun _ h => hpq h) _ hx

theorem zero (P : Basket D) (E : Fiber) (a : Grade) : At P E a (fun _ => 0) :=
  Grade.holds_all fun _ => P.zero _

theorem add (P : Basket D) (E : Fiber) (a : Grade)
    (x y : D → E) (hx : At P E a x) (hy : At P E a y) :
    At P E a (fun d => x d + y d) :=
  Grade.mono (fun _ h => P.add h.1 h.2)
    (Grade.two (fun _ _ => P.mono) (fun _ _ => P.mono) hx hy)

theorem map (P : Basket D) (E F : Fiber) (a : Grade)
    (f : E → F) (hf : IsLinearMap ℝ f) (x : D → E) (hx : At P E a x) :
    At P F a (fun d => f (x d)) :=
  Grade.mono (fun _ => P.map hf) hx

theorem neg (P : Basket D) (E : Fiber) (a : Grade)
    (x : D → E) (hx : At P E a x) : At P E a (fun d => - x d) :=
  map P E E a (- ·) ⟨fun _ _ => neg_add _ _, fun _ _ => (smul_neg ..).symm⟩ x hx

theorem sub (P : Basket D) (E : Fiber) (a : Grade)
    (x y : D → E) (hx : At P E a x) (hy : At P E a y) :
    At P E a (fun d => x d - y d) := by
  simpa only [sub_eq_add_neg] using add _ _ _ x _ hx (neg _ _ _ y hy)

theorem pair (P : Basket D) (E F : Fiber) (a : Grade)
    (x : D → E) (y : D → F) (hx : At P E a x) (hy : At P F a y) :
    At P (fiber (E × F)) a (fun d => (x d, y d)) := by
  let G := fiber (E × F)
  let f : E → G := fun v => (v, 0)
  let g : F → G := fun v => (0, v)
  have hf : IsLinearMap ℝ f := ⟨fun _ _ => Prod.ext rfl (zero_add _).symm,
    fun _ _ => Prod.ext rfl (smul_zero _).symm⟩
  have hg : IsLinearMap ℝ g := ⟨fun _ _ => Prod.ext (zero_add _).symm rfl,
    fun _ _ => Prod.ext (smul_zero _).symm rfl⟩
  have he : (fun d => f (x d) + g (y d)) = (fun d => (x d, y d)) :=
    funext fun _ => Prod.ext (add_zero _) (zero_add _)
  rw [← he]
  exact add P G a _ _ (map _ _ _ _ f hf x hx) (map _ _ _ _ g hg y hy)

theorem times (P Q S : Basket D) (k : Option ℝ)
    (ht : Times P Q S k)
    (E F G : Fiber) (a b : Grade) (f : E → F → G)
    (hf : IsBilinearMap ℝ f) (x : D → E) (y : D → F)
    (hx : At P E a x) (hy : At Q F b y) :
    At S G (raise k (a.combine b)) (fun d => f (x d) (y d)) :=
  raised _ (fun v => S.test (bump k v) (fun d => f (x d) (y d))) _
    (fun _ h => h) _ (Grade.combined (fun _ _ => ht hf) hx hy)

theorem flip (P Q S : Basket D) (k : Option ℝ)
    (ht : Times P Q S k) : Times Q P S k := by
  intro E F G f x y a b hf hx hy
  have hg : IsBilinearMap ℝ (fun y x => f x y) :=
    ⟨fun _ _ _ => hf.add_right .., fun _ _ _ => hf.smul_right ..,
     fun _ _ _ => hf.add_left .., fun _ _ _ => hf.smul_left ..⟩
  rw [add_comm]
  exact @ht F E G (fun y x => f x y) y x b a hg hy hx

theorem left (P : Basket D) (E F G : Fiber) (a : Grade)
    (f : E → F → G) (hf : IsBilinearMap ℝ f) (x : D → E) (y : F)
    (hx : At P E a x) :
    At P G a (fun d => f (x d) y) :=
  map _ _ _ _ (fun v => f v y) ⟨fun _ _ => hf.add_left .., fun _ _ => hf.smul_left ..⟩ x hx

theorem right (P : Basket D) (E F G : Fiber) (a : Grade)
    (f : E → F → G) (hf : IsBilinearMap ℝ f) (x : E) (y : D → F)
    (hy : At P F a y) :
    At P G a (fun d => f x (y d)) :=
  map _ _ _ _ (f x) ⟨fun _ _ => hf.add_right .., fun _ _ => hf.smul_right ..⟩ y hy

theorem index (P : Basket D) (ι : Type) [Fintype ι] (E : Fiber) (a : Grade)
    (i : ι) (x : D → ι → E) (hx : At P (fiber (ι → E)) a x) :
    At P E a (fun d => x d i) :=
  map P (fiber (ι → E)) E a (· i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ x hx

end Laws

end Toll

end
end

public meta section

namespace Toll.Tactic
open scoped DecArith RealArith

open Lean Meta

/-! ### Rule registry -/

structure Entry where
  kind : Name
  key : Name
  priority : Nat
  rule : Name
  deriving Inhabited

abbrev Table := NameMap (NameMap (List Entry))

def Table.get (t : Table) (kind key : Name) : List Entry :=
  ((t.find? kind).bind (·.find? key)).getD []

def tableInsert (t : Table) (e : Entry) : Table :=
  let inner := (t.find? e.kind).getD {}
  let es := t.get e.kind e.key
  t.insert e.kind <| inner.insert e.key <|
    (es.takeWhile (·.priority > e.priority)) ++ [e] ++ (es.dropWhile (·.priority > e.priority))

initialize ext : SimpleScopedEnvExtension Entry Table ←
  registerSimpleScopedEnvExtension {initial := {}, addEntry := tableInsert}

/-- Application fields used for matching and lookup keying (first). -/
def keys? (e : Expr) : Option (Name × Array Expr) :=
  let n := e.getAppFn.constName?.getD .anonymous
  let k := e.getAppNumArgs
  if n == ``SyntaxFor && k == 6 then
    some (n, #[e.getArg! 2])
  else if (n == ``Weaker && k == 4) || (n == ``Times && k == 5) then
    some (n, #[e.getArg! 1, e.getArg! 2])
  else if (n == ``IsLinearMap && k == 9) || (n == ``IsBilinearMap && k == 12) then
    some (n, #[e.appArg!])
  else none

def lookupKey (e : Expr) : Name :=
  e.consumeMData.eta.getAppFn.constName?.getD .anonymous

scoped syntax (name := toll_rule) &"toll_rule" (ppSpace (prio <|> ident))? : attr
attribute [macro toll_rule] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``toll_rule
  descr := "toll rule"
  add := fun rule stx k => do
    if isPrivateName rule && k != .local then
      throwError "Use local attribute on private declaration"
    let p ← Attribute.Builtin.getPrio stx
    let some (kind, keys) := keys? (← getConstInfo rule).type.getForallBody
      | throwError "Not a toll rule"
    let key := lookupKey keys[0]!
    if key.isAnonymous then
      throwError "Expected head symbol (for toll to look up)"
    ext.add ⟨kind, key, p, rule⟩ k
}

/-! ### Grade comparison -/

def call (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n) args

open Lean.Elab in
/-- Run decimal arithmetic on real inequalities, in an isolated
`TermElabM` (as in `runTactic`). -/
def arithmetic (goal : Expr) (hints : Array Expr) : MetaM Expr :=
  withTransparency .default <| withEnableInfoTree false do
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let sci (x : Expr) :=
      (x.find? (·.isConstOf ``OfScientific.ofScientific)).isSome
    let go : TermElabM (List MVarId) := Term.withoutErrToSorry <| Term.withSynthesize do
      let decimal ← if sci goal then pure true else
        hints.anyM fun h => return sci (← inferType h)
      let hs ← hints.mapM Term.exprToSyntax
      let code ← if decimal then
        `(tactic| darith [$hs,*])
      else
        `(tactic| rarith [$hs,*])
      Tactic.run g.mvarId! <| Tactic.withoutRecover (Tactic.evalTactic code)
    let ([], _) ← go.run | throwError "Arithmetic left goals"
    instantiateMVars g

structure GradeView where
  tag : Name
  level : Option Expr

def gradeView (e : Expr) : MetaM GradeView := do
  match_expr e with
  | Grade.base v => return ⟨``Grade.base, some v⟩
  | Grade.gain v => return ⟨``Grade.gain, some v⟩
  | Grade.ghost => return ⟨``Grade.ghost, none⟩
  | Grade.mild => return ⟨``Grade.mild, none⟩
  | _ => throwError "Expected grade, got {e}"

def stronger (a b : Expr) (hints : Array Expr) : MetaM Expr := do
  let ⟨s, l⟩ ← gradeView a
  let ⟨t, m⟩ ← gradeView b
  if s == ``Grade.ghost || t == ``Grade.mild then
    return mkConst ``True.intro
  let (some x, some y) := (l, m) | throwError "Grade {a} not strong enough for {b}"
  let strict := s == ``Grade.base && t == ``Grade.gain
  if !strict && (← isDefEq x y) then
    return ← mkAppM ``le_refl #[y]
  arithmetic (← mkAppM (if strict then ``LT.lt else ``LE.le) #[y, x]) hints

def raiseExpr (k a : Expr) : MetaM Expr :=
  withTransparency .default <| whnf <| call ``raise #[k, a]

/-! ### Applicable rules -/

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Tactic

structure Applied where
  concl : Expr
  pf : Expr

structure Method where
  /-- Extra rules as proof terms; can be e.g. a local linearity hypothesis. -/
  localRules : Array (Expr × Expr) := #[]
  arithmeticHints : Array Expr := #[]

/-- Apply a rule by matching its keys and resolving prerequisites
(instances, arithmetic, or recursively linearity). No metavariables
on input. -/
partial def resolve (m : Method) (kind : Name) (keys : Array Expr)
    (depth : Nat := 0) : MetaM (Option Applied) :=
  withIncRecDepth do
    if depth ≥ 12 then
      throwError "Too many nested toll rules"
    let apply (e ty : Expr) : MetaM Applied := do
      let (xs, bis, concl) ← forallMetaTelescope ty
      let some (kind', pats) := keys? concl | throwError "Not a toll rule"
      unless kind == kind' do throwError "Rule kind mismatch"
      for pat in pats, key in keys do
        unless ← isDefEq pat key do
          throwError "Mismatch: {pat} with {key}"
      for x in xs, bi in bis do
        let g := x.mvarId!
        if !(← g.isAssigned) then
          let t ← instantiateMVars (← g.getType)
          if t.hasExprMVar then
            throwError "Unresolved metavariables in toll rule side condition:{indentExpr t}"
          let pf ← if bi.isInstImplicit then synthInstance t
            else if let some (k, keys') := keys? t then do
              let some r ← resolve m k keys' (depth + 1)
                | throwError "No rule for side condition:{indentExpr t}"
              unless ← isDefEq r.concl t do
                throwError "Side condition failed:{indentExpr t}"
              pure r.pf
            else arithmetic t m.arithmeticHints
          g.assign pf
      let pf ← instantiateMVars (mkAppN e xs)
      if pf.hasMVar then
        throwError "Toll rule left metavariables"
      return ⟨← instantiateMVars concl, pf⟩
    let attempt (e t : Expr) : MetaM (Option Applied) := do
      let saved ← Meta.saveState
      match ← observing (apply e t) with
      | .ok r =>
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Tactic] "Matched {r.concl}"
        return some r
      | .error e' =>
        saved.restore
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Tactic] "Failed {e}: {e'.toMessageData}"
        return none
    for (e, t) in m.localRules do
      if let some (k, _) := keys? t.getForallBody then
        if k == kind then
          if let some r ← attempt e t then return some r
    for r in (ext.getState (← getEnv)).get kind (lookupKey keys[0]!) do
      if !(← getEnv).contains r.rule then continue
      let e ← mkConstWithFreshMVarLevels r.rule
      if let some r ← attempt e (← inferType e) then return some r
    return none

/-! ### Reified proof data -/

structure Claim where
  basket : Expr
  fiber : Expr
  grade : Expr
  /-- Value of type D → E. -/
  value : Expr

structure Proven extends Claim where
  pf : Expr

structure Surface extends Claim where
  dom : Expr
  /-- Arguments to `readBound`/`writeBound` -/
  args : Array Expr

def parse (t : Expr) : MetaM Surface := do
  let (est, grade, x) ← decode t
  let some r ← resolve {} ``SyntaxFor #[est]
    | throwError "No SyntaxFor rule for {est}"
  let #[d, _, _, p, e, readout] := r.concl.getAppArgs
    | throwError "Bad SyntaxFor rule"
  return ⟨⟨p, e, grade, mkApp readout x⟩, d, r.concl.getAppArgs ++ #[r.pf, grade, x]⟩
where
  decode (t : Expr) : MetaM (Expr × Expr × Expr) := do
    let t := t.headBeta.consumeMData
    match_expr t with
    | Gain _ p v x => return (p, call ``Grade.gain #[v], x)
    | Ghost _ p x => return (p, mkConst ``Grade.ghost, x)
    | Mild _ p x => return (p, mkConst ``Grade.mild, x)
    | _ =>
      let .app (.app p v) x := t | throwError "Not an estimate:{indentExpr t}"
      return (p, call ``Grade.base #[v], x)

/-! ### Combining bounds -/

structure Context extends Method where
  dom : Expr
  targetBasket : Expr
  targetGrade : Expr

def Context.law (c : Context) (n : Name) (args : Array Expr) : Expr :=
  mkAppN (call n #[c.dom]) args

namespace Context

variable (c : Context)

def cast? (p : Proven) (basket : Expr) : MetaM (Option Proven) := do
  if ← isDefEq p.basket basket then return some p
  let some r ← resolve c.toMethod ``Weaker #[p.basket, basket] | return none
  let k := r.concl.appArg!
  let a ← raiseExpr k p.grade
  let pf := c.law ``Laws.cast #[p.basket, basket, k, p.fiber, p.grade, p.value, r.pf, p.pf]
  return some { p with basket, grade := a, pf }

def weaken (p : Proven) (b : Expr) : MetaM Proven := do
  if ← isDefEq p.grade b then return p
  let h ← stronger p.grade b c.arithmeticHints
  let pf := c.law ``Laws.mono #[p.basket, p.fiber, p.grade, b, p.value, h, p.pf]
  return { p with grade := b, pf }

def send (p : Proven) (basket grade : Expr) : MetaM Proven := do
  let some p ← c.cast? p basket
    | throwError "Cannot cast from {p.basket} to {basket}"
  try c.weaken p grade
  catch e => throwError "Cannot weaken grade {p.grade} to {grade}:{indentD e.toMessageData}"

def alignBasket (p q : Proven) : MetaM (Proven × Proven) := do
  if let some p ← c.cast? p q.basket then return (p, q)
  if let some q ← c.cast? q p.basket then return (p, q)
  if let some p ← c.cast? p c.targetBasket then
    if let some q ← c.cast? q c.targetBasket then return (p, q)
  throwError "Cannot join baskets {p.basket}, {q.basket}"

def align (p q : Proven) : MetaM (Proven × Proven) := do
  let (p, q) ← c.alignBasket p q
  if let some p ← observing? (c.weaken p q.grade) then return (p, q)
  if let some q ← observing? (c.weaken q p.grade) then return (p, q)
  if let some p ← observing? (c.weaken p c.targetGrade) then
    if let some q ← observing? (c.weaken q c.targetGrade) then return (p, q)
  throwError "Cannot order grades {p.grade}, {q.grade}"

def timesRule (p q : Expr) : MetaM (Expr × Expr × Expr) := do
  if let some r ← resolve c.toMethod ``Times #[p, q] then
    return (r.concl.appFn!.appArg!, r.concl.appArg!, r.pf)
  if let some r ← resolve c.toMethod ``Times #[q, p] then
    let s := r.concl.appFn!.appArg!
    let k := r.concl.appArg!
    return (s, k, c.law ``Laws.flip #[q, p, s, k, r.pf])
  throwError "No Times rule for {p} × {q}"

end Context

/-! ### Pointwise expression recognition -/

def liftArity? (n : Name) : Option Nat :=
  if #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HSMul.hSMul].contains n then some 6
  else if #[``Add.add, ``Sub.sub, ``Mul.mul].contains n then some 4
  else if #[``Neg.neg, ``OfNat.ofNat].contains n then some 3
  else if n == ``SMul.smul then some 5
  else if n == ``Zero.zero then some 2
  else none

/-- Expose computation at a point, e.g.
`(f+g) i` becomes `f i + g i` if `i` depends on the point. -/
partial def present (d e : Expr) : MetaM Expr :=
  withIncRecDepth <| withTransparency .default do
    let e ← withConfig (fun c => {c with zetaDelta := false}) <| whnfCore e
    let some n := e.getAppFn.constName? | return e
    let unfold := if let some arity := liftArity? n then
      e.getAppNumArgs > arity && d.occurs e.appArg!
    else n == ``Function.comp || n == ``id
    if unfold then
      if let some x ← unfoldDefinition? e then return ← present d x
    return e

def presentValue (d value : Expr) : MetaM Expr := do
  present d (← Core.betaReduce (mkApp value d))

def fiberFor (d ty : Expr) : MetaM Expr := do
  if d.occurs ty then
    throwError "Dependent fiber: {ty}"
  mkAppOptM ``fiber #[ty, none, none, none]

/-- Given the target expression at a generic point d, produce a bound
as a function of the point. -/
partial def infer (c : Context) (hints : Array (Expr × Proven)) (d e : Expr) : MetaM Proven :=
  withIncRecDepth do
    let e ← Core.betaReduce (← present d e)
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Tactic] "Term: {e}"
    for (x, p) in hints do
      if x.getAppFn == e.getAppFn && (← isDefEq x e) then
        return p
    let recur := infer c hints d
    let val := Expr.lam `d c.dom (e.abstract #[d]) .default
    let output : MetaM Expr := do fiberFor d (← inferType e)

    let hd := e.getAppFn.constName?.getD .anonymous
    if hd == ``Prod.mk && e.getAppNumArgs == 4 then
      let (p, q) ← c.align (← recur e.appFn!.appArg!) (← recur e.appArg!)
      let pf := c.law ``Laws.pair
        #[p.basket, p.fiber, q.fiber, p.grade, p.value, q.value, p.pf, q.pf]
      return ⟨⟨p.basket, ← output, p.grade, val⟩, pf⟩
    if hd == ``Neg.neg && e.getAppNumArgs == 3 then
      let p ← recur e.appArg!
      let pf := c.law ``Laws.neg #[p.basket, p.fiber, p.grade, p.value, p.pf]
      return { p with value := val, pf }
    if (#[``HAdd.hAdd, ``HSub.hSub].contains hd && e.getAppNumArgs == 6) ||
        (#[``Add.add, ``Sub.sub].contains hd && e.getAppNumArgs == 4) then
      let (p, q) ← c.align (← recur e.appFn!.appArg!) (← recur e.appArg!)
      let pf := c.law (if hd == ``HAdd.hAdd || hd == ``Add.add then
          ``Laws.add else ``Laws.sub)
        #[p.basket, p.fiber, p.grade, p.value, q.value, p.pf, q.pf]
      return { p with value := val, pf }
    if (hd == ``Zero.zero && e.getAppNumArgs == 2) ||
        (hd == ``OfNat.ofNat && e.getAppNumArgs == 3 &&
          e.appFn!.appArg!.rawNatLit? == some 0) then
      let f ← output
      let a := mkConst ``Grade.ghost
      return ⟨⟨c.targetBasket, f, a, val⟩, c.law ``Laws.zero #[c.targetBasket, f, a]⟩

    let .app op y := e | throwError "No bound for {e}"
    if let .app f x := op then
      if !d.occurs f then
        if let some r ← resolve c.toMethod ``IsBilinearMap #[f] then
          let g ← output
          if !d.occurs x && d.occurs y then
            let q ← recur y
            let fx ← fiberFor d (← inferType x)
            let pf := c.law ``Laws.right
              #[q.basket, fx, q.fiber, g, q.grade, f, r.pf, x, q.value, q.pf]
            return ⟨⟨q.basket, g, q.grade, val⟩, pf⟩
          let p ← recur x
          if !d.occurs y then
            let fy ← fiberFor d (← inferType y)
            let pf := c.law ``Laws.left
              #[p.basket, p.fiber, fy, g, p.grade, f, r.pf, p.value, y, p.pf]
            return ⟨⟨p.basket, g, p.grade, val⟩, pf⟩
          let q ← recur y
          let (s, k, ht) ← c.timesRule p.basket q.basket
          let pf := c.law ``Laws.times #[p.basket, q.basket, s, k, ht, p.fiber,
            q.fiber, g, p.grade, q.grade, f, r.pf, p.value, q.value, p.pf, q.pf]
          let a ← raiseExpr k (call ``Grade.combine #[p.grade, q.grade])
          return ⟨⟨s, g, a, val⟩, pf⟩
    if !d.occurs op then
      if let some r ← resolve c.toMethod ``IsLinearMap #[op] then
        let p ← recur y
        let g ← output
        let pf := c.law ``Laws.map #[p.basket, p.fiber, g, p.grade, op, r.pf, p.value, p.pf]
        return ⟨⟨p.basket, g, p.grade, val⟩, pf⟩
    if !d.occurs y && d.occurs op then
      let t ← whnf (← inferType op)
      if t.isArrow then
        let ι := t.bindingDomain!
        let p ← recur op
        let fin ← synthInstance (← mkAppM ``Fintype #[ι])
        let g ← output
        let pf := c.law ``Laws.index #[p.basket, ι, fin, g, p.grade, y, p.value, p.pf]
        return ⟨⟨p.basket, g, p.grade, val⟩, pf⟩
    throwError "No bound or recognized operation for {e}"

def isArithmetic (p : Expr) : Bool :=
  let n := p.getAppFn.constName?.getD .anonymous
  #[``Eq, ``LE.le, ``GE.ge, ``LT.lt, ``GT.gt, ``And, ``Not].contains n

def prove (goal : Expr) (hints : Array Expr) : MetaM Expr :=
  withImplicit do
    if goal.hasMVar || hints.any Expr.hasMVar then
      throwError "Resolve metavariables before calling toll"
    let target ← parse goal
    let mut m : Method := {}
    let mut bounds := #[]
    for h in hints do
      let t ← instantiateMVars (← inferType h)
      if t.hasMVar then throwError "Resolve metavariables in hint type before calling toll"
      if isArithmetic t then
        m := { m with arithmeticHints := m.arithmeticHints.push h }
      else if (keys? t.getForallBody).isSome then
        m := { m with localRules := m.localRules.push (h, t) }
      else
        let b ← parse t
        unless ← isDefEq b.dom target.dom do
          throwError "Domain mismatch in hint {h}"
        bounds := bounds.push
          (⟨b.toClaim, call ``readBound (b.args.push h)⟩ : Proven)
    let c : Context := ⟨m, target.dom, target.basket, target.grade⟩
    let bs := bounds
    let p ← withLocalDeclD `pt target.dom fun d => do
      let bs ← bs.mapM fun b => do return (← presentValue d b.value, b)
      let p ← infer c bs d (← presentValue d target.value)
      let p : Proven := {
        basket := ← instantiateMVars p.basket
        fiber := ← instantiateMVars p.fiber
        grade := ← instantiateMVars p.grade
        value := ← instantiateMVars p.value
        pf := ← instantiateMVars p.pf
      }
      if [p.basket, p.fiber, p.grade, p.value, p.pf].any (fun e => d.occurs e || e.hasMVar) then
        throwError "Unexpected metavariable or point dependence in result"
      return p
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Tactic] "Inferred {p.basket} at {p.grade}"
    let p ← c.send p target.basket target.grade
    return call ``writeBound (target.args.push p.pf)

open Elab Toll.Tactic Lean.Elab.Tactic Lean.Meta.Tactic

/-- Arithmetic of bounds. See module documentation. -/
scoped elab &"toll" " [" hs:term,* "]" : tactic =>
  closeMainGoalUsing `toll fun goal _ => do
    let hints ← hs.getElems.mapM (fun h => elabTerm h none)
    prove (← instantiateMVars goal) (← hints.mapM instantiateMVars)

end Toll.Tactic
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
