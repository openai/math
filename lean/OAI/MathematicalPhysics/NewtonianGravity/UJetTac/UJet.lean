module

public import OAI.MathematicalPhysics.NewtonianGravity.UltraJets
public import OAI.MathematicalPhysics.NewtonianGravity.UCont
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Ultrajet tactics

Two tactics using the calculus in `Estimates.{UCont,UltraJets}` to automate
routine differentiation and bounds in an ultrapower. Intended to be fast,
predictable, and not too clever!

## Usage

* `ujet [h₁, h₂, ...]` proves goals `UCont k f x`, `Jets s k f x w`,
  or `Good s k f x w`, by decomposing the expression for `f` and using
  the given hints for its unknown parts.
  In Jets/Good mode it computes a weight from the leaves up;
  at the end we can weaken to the desired bound.
* `ujet! [h₁, ...]` tries to impose weight 1 at **every** step.
  Use if everything is ≼ 1 and you only need bound 1.
* `udiff [h₁, ...]` rewrites derivative expressions `ud f x v` in the goal,
  using the same kind of decomposition. Also `udiff [...] at h` (one hypothesis).
  The formula isn't simplified (may want `simp` afterwards, e.g. for zeros).
  Rewrites simultaneously, only outermost saturated occurrences free of loose
  variables. Does not close the goal.
* In all cases the brackets can be omitted if no hints. The tactic can produce
  side goals, e.g. `a ≼⟦s⟧ b`. Handles only very trivial ones,
  leaving others to the user (`trop` may be useful).

```
open OAI.MathematicalPhysics.NewtonianGravity Ul
open scoped Gauge

variable [World] {s : Gauge (Ul ℝ)} {f g : Ul ℝ → Ul ℝ} {x v w : Ul ℝ}

example (hf : Good s ⊤ f x 1) (hg : Good s ⊤ g (f x) w)
    (hx : un x ≼⟦s⟧ 1) :
    Good s ⊤ (fun y => g (f y) * y) x w := by
  ujet [hf, hg]
  exact hx

example (hf : Good s ⊤ f x 1) (hg : UCont 1 g (f x)) :
    ud (fun y => g (f y) * y) x v =
      ud g (f x) (ud f x v) * x + g (f x) * v := by
  udiff [hf, hg]
  rfl
```

## Rules

Syntax-driven on functions, after βζ-reducing the input.
**No unfolding definitions**, even local. For a task at function `f`,
say with body `b` in the variable `y`, try in order:

1. Exact hint for `f` (see below).
2. Constant (if `b` doesn't mention `y`) or identity (if `b` is `y`).
3. Supported operators: `+`, `-`, `*`, `•`, `/`, inv, ^ℕ,
   `pair`, `fst`, `snd`, `uclm`, following e.g. `Jets.add`, `Jets.pair`, etc.
   Also:
   * For `ufderiv φ y`, recurse at order increased by one (φ independent of y).
     Its directional derivative is left as is.
   * For `ud`, expand as `uclm` of `ufderiv`.
4. Composition fallback: if `g (p y)` (only the last argument varies), recurse
   on `p`, then on `g`. In particular this allows applying hints for the outer
   function `g`. Use named uncurried functions of one argument.

**Hints** should have type `Good`, `Jets` or `UCont`. Exact hint means same
function (same head and defeq at instances transparency), same or stronger
mode (`Good` ⇒ `Jets` ⇒ `UCont`; `udiff` only needs `UCont`),
and same gauge if needed. Prefers a hint matching the current point, then uses
left-to-right order. If the point doesn't match the chosen hint exactly,
leaves a goal for equality of points (or closeness, for a `Good` hint).
Also weakens the differentiability order by producing a side goal as needed.
On matching a hint when differentiating, we don't expand this derivative.

**Weights** in Jets/Good mode:

* Exact hint: its weight. Constant: `un` of that constant.
* Identity: 1, requires `un x` ≼ 1. (For larger centers you can supply a hint.)
* Addition, subtraction, pairing: the common weight if syntactically equal,
  else max of their absolute values.
* Composition: weight of outer; requires inner weight ≼ 1.
* Multiplicative ops (`*`, `/`, inv, ^ℕ): apply same op on weights.
  Also multiply weights for `•` and `uclm`. Simplifies 1 * _, _ * 1, _ / 1,
  1⁻¹, and 1 ^ _ if syntactically 1.
* In `ujet!`, every step is followed by weakening to weight 1 if different.

## Caveats

* Use standard instances, supported notation (no heterogeneity other than
  scalar multiplication by `Ul ℝ`), and no holes in goal or hints. Avoid
  dependent types. As usual with rewrites, the motive must typecheck.
* Matching/unification and generated terms assume conventional instance paths.
  In other situations (e.g. diamonds or reducibility issues) lemma application
  or type checking can still fail or be slow. Expensive typeclass search can
  be significant with nested CLMs for example.
* Leave some slack for syntactic differences (definitionally equal versions, e.g.
  from hints; this can affect side goals). Complex compositions can also lead
  to expensive defeq checks.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.UJetTac

public section
noncomputable section

open Ul
open scoped Gauge

variable [World] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Gauge (Ul ℝ)} {k : ℕ∞} {x v : Ul E} {a b : Ul ℝ}
  {f : Ul E → Ul F} {u : Ul F}

/-! ### Helpers for directional derivative computations -/

/-- Combined proof object for derivative computations. -/
structure Has (f : Ul E → Ul F) (x v : Ul E) (u : Ul F) : Prop where
  cont : UCont 1 f x
  eq : ud f x v = u

namespace Has

theorem leaf (hf : UCont 1 f x) (v : Ul E) : Has f x v (ud f x v) :=
  ⟨hf, rfl⟩

protected theorem id (v x : Ul E) : Has (fun y => y) x v v :=
  ⟨.id, ud_id ..⟩

theorem const (v x : Ul E) (c : Ul F) : Has (fun _ => c) x v 0 :=
  ⟨.const _, ud_const ..⟩

theorem post {g : Ul F → Ul G} {w : Ul G}
    (hf : Has f x v u) (hg : Has g (f x) u w) :
    Has (fun y => g (f y)) x v w :=
  ⟨hf.cont.post hg.cont, by rw [ud_post hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem add {g : Ul E → Ul F} {w : Ul F} (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => f y + g y) x v (u + w) :=
  ⟨hf.cont.add hg.cont, by rw [ud_add hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem sub {g : Ul E → Ul F} {w : Ul F} (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => f y - g y) x v (u - w) :=
  ⟨hf.cont.sub hg.cont, by rw [ud_sub hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem neg (hf : Has f x v u) :
    Has (fun y => -f y) x v (-u) :=
  ⟨hf.cont.neg, by rw [ud_neg hf.cont, hf.eq]⟩

theorem mul {f g : Ul E → Ul ℝ} {u w : Ul ℝ}
    (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => f y * g y) x v (u * g x + f x * w) :=
  ⟨hf.cont.mul hg.cont, by rw [ud_mul hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem smul {f : Ul E → Ul ℝ} {u : Ul ℝ} {g : Ul E → Ul F} {w : Ul F}
    (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => f y • g y) x v (u • g x + f x • w) :=
  ⟨hf.cont.smul hg.cont, by rw [ud_smul hf.cont hg.cont, hf.eq, hg.eq]⟩

protected theorem pair {g : Ul E → Ul G} {w : Ul G} (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => pair (f y) (g y)) x v (pair u w) :=
  ⟨hf.cont.pair hg.cont, by rw [ud_pair hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem fst {f : Ul E → Ul (F × G)} {u : Ul (F × G)} (hf : Has f x v u) :
    Has (fun y => (f y).fst) x v u.fst :=
  ⟨hf.cont.fst, by rw [ud_fst hf.cont, hf.eq]⟩

theorem snd {f : Ul E → Ul (F × G)} {u : Ul (F × G)} (hf : Has f x v u) :
    Has (fun y => (f y).snd) x v u.snd :=
  ⟨hf.cont.snd, by rw [ud_snd hf.cont, hf.eq]⟩

protected theorem uclm {f : Ul E → Ul (F →L[ℝ] G)} {u : Ul (F →L[ℝ] G)}
    {g : Ul E → Ul F} {w : Ul F} (hf : Has f x v u) (hg : Has g x v w) :
    Has (fun y => uclm (f y) (g y)) x v (uclm u (g x) + uclm (f x) w) :=
  ⟨hf.cont.uclm hg.cont, by rw [ud_uclm hf.cont hg.cont, hf.eq, hg.eq]⟩

theorem pow {f : Ul E → Ul ℝ} {u : Ul ℝ} (hf : Has f x v u) (n : ℕ) :
    Has (fun y => f y ^ n) x v ((n : Ul ℝ) * f x ^ (n - 1) * u) :=
  ⟨hf.cont.pow n, by rw [ud_pow hf.cont n, hf.eq]⟩

theorem inv {f : Ul E → Ul ℝ} {u : Ul ℝ} (hf : Has f x v u) (hx : f x ≠ 0) :
    Has (fun y => (f y)⁻¹) x v (-u / f x ^ 2) :=
  ⟨hf.cont.inv hx, by rw [ud_inv hf.cont hx, hf.eq]⟩

theorem div {f g : Ul E → Ul ℝ} {u w : Ul ℝ}
    (hf : Has f x v u) (hg : Has g x v w) (hx : g x ≠ 0) :
    Has (fun y => f y / g y) x v ((u * g x - f x * w) / g x ^ 2) :=
  ⟨hf.cont.div hg.cont hx, by rw [ud_div hf.cont hg.cont hx, hf.eq, hg.eq]⟩

end Has

/-! ### Helpers for weights and automation -/

theorem leMaxLeft (s : Gauge (Ul ℝ)) (a b : Ul ℝ) :
    a ≼⟦s⟧ max |a| |b| :=
  s.of_abs_le ((le_max_left _ _).trans (le_abs_self _))

theorem leMaxRight (s : Gauge (Ul ℝ)) (a b : Ul ℝ) :
    b ≼⟦s⟧ max |a| |b| :=
  s.of_abs_le ((le_max_right _ _).trans (le_abs_self _))

omit [NormedSpace ℝ E] in
theorem zero_le_unit (s : Gauge (Ul ℝ)) (x : Ul E) (h : x = 0) :
    un x ≼⟦s⟧ 1 := by
  subst x
  have : un (0 : Ul E) = 0 := by transfer; exact norm_zero
  rw [this]
  exact s.zero_le _

omit [World] in
theorem order_top (k : ℕ∞) : k ≤ ⊤ := le_top

omit [World] in
theorem order_succ (k : ℕ∞) : 1 ≤ k + 1 :=
  le_add_self

/-! ### Wrappers with convenient explicit arguments -/

namespace C

theorem move (h : UCont k f x) (y : Ul E) (hy : y = x) : UCont k f y := hy.symm ▸ h

theorem lower (h : UCont k f x) (l : ℕ∞) (hl : l ≤ k) : UCont l f x := h.of_le hl

theorem ident (k : ℕ∞) (x : Ul E) : UCont k (fun y => y) x := .id

theorem const (k : ℕ∞) (x : Ul E) (c : Ul F) : UCont k (fun _ => c) x := .const _

theorem deriv (h : UCont k f x) (l : ℕ∞) (hl : l + 1 ≤ k) :
    UCont l (ufderiv f) x :=
  h.fderiv hl

end C

namespace J

theorem move (h : Jets s k f x a) (y : Ul E) (hy : y = x) :
    Jets s k f y a :=
  hy.symm ▸ h

theorem lower (h : Jets s k f x a) (l : ℕ∞) (hl : l ≤ k) :
    Jets s l f x a :=
  h.of_le hl

theorem weaken (h : Jets s k f x a) (b : Ul ℝ) (hab : a ≼⟦s⟧ b) :
    Jets s k f x b :=
  h.mono hab

theorem unit (h : Jets s k f x a) (ha : a ≼⟦s⟧ 1) : Jets s k f x 1 :=
  h.mono ha

theorem ident (s : Gauge (Ul ℝ)) (k : ℕ∞) (x : Ul E) (hx : un x ≼⟦s⟧ 1) :
    Jets s k (fun y => y) x 1 :=
  .id hx

theorem const (s : Gauge (Ul ℝ)) (k : ℕ∞) (x : Ul E) (c : Ul F) :
    Jets s k (fun _ => c) x (un c) :=
  .const _

theorem deriv (h : Jets s k f x a) (l : ℕ∞) (hl : l + 1 ≤ k) :
    Jets s l (ufderiv f) x a :=
  h.fderiv hl

theorem addMax {g : Ul E → Ul F} (hf : Jets s k f x a) (hg : Jets s k g x b) :
    Jets s k (fun y => f y + g y) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).add (hg.mono (leMaxRight ..))

theorem subMax {g : Ul E → Ul F} (hf : Jets s k f x a) (hg : Jets s k g x b) :
    Jets s k (fun y => f y - g y) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).sub (hg.mono (leMaxRight ..))

theorem pairMax {g : Ul E → Ul G} (hf : Jets s k f x a) (hg : Jets s k g x b) :
    Jets s k (fun y => pair (f y) (g y)) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).pair (hg.mono (leMaxRight ..))

theorem oneMul (h : Jets s k f x (1 * a)) : Jets s k f x a := by
  rwa [one_mul] at h

theorem mulOne (h : Jets s k f x (a * 1)) : Jets s k f x a := by
  rwa [mul_one] at h

theorem onePow {n : ℕ} (h : Jets s k f x (1 ^ n)) : Jets s k f x 1 := by
  rwa [one_pow] at h

theorem divOne (h : Jets s k f x (a / 1)) : Jets s k f x a := by
  rwa [div_one] at h

theorem invOne (h : Jets s k f x 1⁻¹) : Jets s k f x 1 := by
  rwa [inv_one] at h

end J

namespace G

theorem move (h : Good s k f x a) (y : Ul E) (hy : un (y - x) ≺⟦s⟧ 1) :
    Good s k f y a :=
  h.shift hy

theorem lower (h : Good s k f x a) (l : ℕ∞) (hl : l ≤ k) :
    Good s l f x a :=
  h.of_le hl

theorem weaken (h : Good s k f x a) (b : Ul ℝ) (hab : a ≼⟦s⟧ b) :
    Good s k f x b :=
  h.mono hab

theorem unit (h : Good s k f x a) (ha : a ≼⟦s⟧ 1) : Good s k f x 1 :=
  h.mono ha

theorem ident (s : Gauge (Ul ℝ)) (k : ℕ∞) (x : Ul E) (hx : un x ≼⟦s⟧ 1) :
    Good s k (fun y => y) x 1 :=
  .id hx

theorem const (s : Gauge (Ul ℝ)) (k : ℕ∞) (x : Ul E) (c : Ul F) :
    Good s k (fun _ => c) x (un c) :=
  .const _

theorem deriv (h : Good s k f x a) (l : ℕ∞) (hl : l + 1 ≤ k) :
    Good s l (ufderiv f) x a :=
  h.fderiv hl

theorem addMax {g : Ul E → Ul F} (hf : Good s k f x a) (hg : Good s k g x b) :
    Good s k (fun y => f y + g y) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).add (hg.mono (leMaxRight ..))

theorem subMax {g : Ul E → Ul F} (hf : Good s k f x a) (hg : Good s k g x b) :
    Good s k (fun y => f y - g y) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).sub (hg.mono (leMaxRight ..))

theorem pairMax {g : Ul E → Ul G} (hf : Good s k f x a) (hg : Good s k g x b) :
    Good s k (fun y => pair (f y) (g y)) x (max |a| |b|) :=
  (hf.mono (leMaxLeft ..)).pair (hg.mono (leMaxRight ..))

theorem oneMul (h : Good s k f x (1 * a)) : Good s k f x a := by
  rwa [one_mul] at h

theorem mulOne (h : Good s k f x (a * 1)) : Good s k f x a := by
  rwa [mul_one] at h

theorem onePow {n : ℕ} (h : Good s k f x (1 ^ n)) : Good s k f x 1 := by
  rwa [one_pow] at h

theorem divOne (h : Good s k f x (a / 1)) : Good s k f x a := by
  rwa [div_one] at h

theorem invOne (h : Good s k f x 1⁻¹) : Good s k f x 1 := by
  rwa [inv_one] at h

end G

end

end

open Lean Meta Elab Tactic

public meta section

/-! ### Replacing derivative expressions in a goal -/

-- Maximal saturated applications not depending on local binders.
def occurrences (head : Name) (arity : Nat) (type : Expr) : MetaM (Array Expr) := do
  let visit (e : Expr) : StateT (Array Expr) MetaM Bool := do
    if !e.hasLooseBVars && e.isAppOfArity head arity then
      modify (·.push e)
      return false
    return true
  return (← (type.forEach' visit).run #[]).2

-- Simultaneous replacement using a single, nondependent congruence motive.
def rewriteMany (type : Expr) (froms tos proofs : Array Expr) : MetaM (Expr × Expr) := do
  let motive ← withLocalDeclsD (froms.map fun e => (`z, fun _ => inferType e)) fun zs => do
    let replacements := Std.HashMap.ofArray (froms.zip zs)
    mkLambdaFVars zs (type.replace fun e => replacements[e]?)
  -- May fail for dependent occurrences.
  check motive
  let eqProof ← proofs.foldlM mkCongr (← mkEqRefl motive)
  return (motive.beta tos, eqProof)

/-! ### Internal tasks -/

-- A task is to provide a proof in one of the four modes. For jets/good modes,
-- the output of the algorithm also determines a bound (the weight). In diff
-- mode, it determines a directional derivative.
inductive Mode where
  | cont (k : Expr)
  | jets (g k : Expr)
  | good (g k : Expr)
  | diff (v : Expr)
  deriving BEq, Hashable, Inhabited

structure Task where
  mode : Mode
  f : Expr
  x : Expr
  deriving BEq, Hashable, Inhabited

-- βζ-normalize input functions. Do not unfold local declarations.
def normalize (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun
    | .mdata _ b => return .done b
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | e => return if e.isHeadBetaTarget then .visit e.headBeta else .done e)

-- Input: βζ-normalized. Output under a binder (#0).
def body (f : Expr) : Expr := f.beta #[.bvar 0]

def headOf (f : Expr) : Name ⊕ Expr :=
  match (body f).getAppFn with
  | .const n _ => .inl n
  | h => .inr h

structure Hint where
  task : Task
  head : Name ⊕ Expr
  proof : Expr

structure Ctx where
  hints : Array Hint
  /-- Try to make all bounds 1. -/
  bounded : Bool

structure State where
  cache : Std.HashMap Task Expr := {}
  goals : Array MVarId := #[]
  side : Std.HashMap Expr Expr := {}

abbrev M := ReaderT Ctx (StateRefT State MetaM)

def mkTask (type : Expr) : MetaM Task := do
  match_expr type.consumeMData with
  | UCont _ _ _ _ _ _ _ k f x => return ⟨.cont k, ← normalize f, x⟩
  | Jets _ _ _ _ _ _ _ g k f x _ => return ⟨.jets g k, ← normalize f, x⟩
  | Good _ _ _ _ _ _ _ g k f x _ => return ⟨.good g k, ← normalize f, x⟩
  | _ => throwError "Expected UCont, Jets or Good, got{indentExpr type}"

def mkOne : MetaM Expr :=
  mkNumeral (mkConst ``ENat) 1

/-- Compare expressions without assigning any metavariables. -/
def same (x y : Expr) : MetaM Bool :=
  if x == y then return true else
    withNewMCtxDepth <| withReducibleAndInstances <| isDefEq x y

-- A side condition the tactic handles without user intervention.
def trivial? (prop : Expr) : MetaM (Option Expr) := do
  match_expr prop with
  | LE.le _ _ a b =>
    -- Order condition on ℕ∞.
    if b.isAppOf ``Top.top then test (← mkAppM ``order_top #[a])
    else if a == b then test (← mkAppM ``le_refl #[a])
    else
      match_expr b with
      | HAdd.hAdd _ _ _ _ k one =>
        if a.nat? == some 1 && one.nat? == some 1 then test (← mkAppM ``order_succ #[k])
        else return none
      | _ => return none
  | Gauge.LE _ _ _ _ s a b =>
    if a == b then return ← test (← mkAppM ``Gauge.LE.refl #[s, a])
    if a.isAppOf ``Ul.un && b.nat? == some 1 then
      let x := a.appArg!
      if x.nat? == some 0 then
        let p ← mkAppM ``zero_le_unit #[s, x]
        return ← test (← mkAppM' p #[← mkEqRefl x])
    return none
  | _ => return none
where
  test (p : Expr) : MetaM (Option Expr) := do
    return if ← same (← inferType p) prop then some p else none

-- Handle or leave a side condition.
def sideGoal (raw : Expr) : M Expr := do
  let prop ← Core.betaReduce raw
  if let some proof := (← get).side[prop]? then return proof
  if let some proof ← trivial? prop then return proof
  let goal ← mkFreshExprSyntheticOpaqueMVar prop
  modify fun s => { s with goals := s.goals.push goal.mvarId!, side := s.side.insert prop goal }
  return goal

-- Similar to mkAppM. Fast path for these lemmas:
-- infer class arguments by matching proof types where possible, instead
-- of running typeclass search at every node. Synthetic-opaque metavars +
-- withAssignableSyntheticOpaque let unification instantiate them, without
-- eagerly using synthPending. As in mkAppM these temporary variables are
-- scoped by withNewMCtxDepth.
def fastApp (n : Name) (xs : Array Expr) : MetaM Expr := withNewMCtxDepth do
  let c ← mkConstWithFreshMVarLevels n
  let mut type ← inferType c
  let mut args := #[]
  let mut insts := #[]
  let mut idx := 0
  for _ in [:type.getNumHeadForalls] do
    if h : idx < xs.size then
      let d := type.bindingDomain!.instantiateRev args
      let bi := type.binderInfo
      if bi.isExplicit then
        unless ← withAssignableSyntheticOpaque <| isDefEqI d (← inferType xs[idx]) do failure
        args := args.push xs[idx]
        idx := idx + 1
      else
        let mv ← mkFreshExprSyntheticOpaqueMVar d
        if bi.isInstImplicit then insts := insts.push mv
        args := args.push mv
      type := type.bindingBody!
  if idx != xs.size then failure
  for mv in insts do
    unless ← mv.mvarId!.isAssigned do
      let inst ← synthInstance (← inferType mv)
      unless ← withAssignableSyntheticOpaque <| isDefEq mv inst do failure
  let p ← instantiateMVars (mkAppN c args)
  if ← hasAssignableMVar p then failure
  return p

def app (n : Name) (xs : Array Expr) : MetaM Expr := fastApp n xs <|> mkAppM n xs

-- Apply a lemma and generate subgoals. After `args`, the lemma's type
-- is a telescope of side conditions, avoiding synthesis on proof arguments.
def rule (thmName : Name) (args : Array Expr) : M Expr := do
  let mut proof ← app thmName args
  let mut type ← inferType proof
  for _ in [:type.getNumHeadForalls] do
    let goal ← sideGoal type.bindingDomain!
    proof := mkApp proof goal
    type := type.bindingBody!.instantiate1 goal
  return proof

def Mode.gauge? : Mode → Option Expr
  | .jets g _ | .good g _ => some g
  | _ => none

def Mode.order : Mode → MetaM Expr
  | .jets _ k | .good _ k | .cont k => return k
  | .diff .. => mkOne

/-! ### Hints -/

-- First hint with same function and sufficient strength; prefer matching center.
def findHint? (t : Task) : M (Option Hint) := do
  let head := headOf t.f
  let mut first := none
  for hint in (← read).hints do
    if t.mode matches .good .. then
      unless hint.task.mode matches .good .. do continue
    if let some g := t.mode.gauge? then
      let some g' := hint.task.mode.gauge? | continue
      unless ← same g g' do continue
    if head != hint.head then continue
    unless ← same t.f hint.task.f do continue
    if ← same t.x hint.task.x then return some hint
    if first.isNone then first := some hint
  return first

def Mode.pick (mode : Mode) (c j g d : Name) : Name :=
  match mode with
  | .cont .. => c
  | .jets .. => j
  | .good .. => g
  | .diff .. => d

-- Move hint to desired center and order, project to requested mode.
def useHint (t : Task) (hint : Hint) : M Expr := do
  let m := hint.task.mode
  let mut p := hint.proof
  unless ← same t.x hint.task.x do
    p ← rule (m.pick ``C.move ``J.move ``G.move ``C.move) #[p, t.x]
  let k ← t.mode.order
  unless ← same k (← m.order) do
    p ← rule (m.pick ``C.lower ``J.lower ``G.lower ``C.lower) #[p, k]
  if t.mode matches .good .. then return p
  if m matches .good .. then
    p ← rule ``Good.jets #[p]
  if t.mode matches .jets .. then return p
  if m.gauge?.isSome then
    p ← rule ``Jets.ucont #[p]
  if let .diff v := t.mode then
    p ← rule ``Has.leaf #[p, v]
  return p

/-! ### Syntax-directed proof builder -/

-- Weight (or derivative) is last argument when present.
def output (proof : Expr) : MetaM Expr := do
  return (← instantiateMVars (← inferType proof)).consumeMData.appArg!

def Mode.forWeight (mode : Mode) (j g : Name) : Name :=
  if mode matches .jets .. then j else g

-- Weaken to a desired weight.
def weaken (proof : Expr) (mode : Mode) (w : Expr) : M Expr := do
  if ← same w (← output proof) then return proof
  rule (mode.forWeight ``J.weaken ``G.weaken) #[proof, w]

-- Require bound 1 in jets/good modes.
def unit (mode : Mode) (proof : Expr) : M Expr := do
  if mode.gauge?.isNone || (← output proof).nat? == some 1 then return proof
  rule (mode.forWeight ``J.unit ``G.unit) #[proof]

-- Treatment of the output weight after applying an operation.
inductive Adjust where
  | keep
  | maxUnlessEq (maxJ maxG : Name)
  | mul
  | div
  | inv
  | pow

-- Elementary operations with a fixed number of trailing arguments.
structure Op where
  arity : Nat
  thmName : Name
  adjust : Adjust

def op? (head : Name) (mode : Mode) : Option Op :=
  match head with
  | ``HAdd.hAdd =>
    some ⟨2, mode.pick ``UCont.add ``Jets.add ``Good.add ``Has.add,
      .maxUnlessEq ``J.addMax ``G.addMax⟩
  | ``HSub.hSub =>
    some ⟨2, mode.pick ``UCont.sub ``Jets.sub ``Good.sub ``Has.sub,
      .maxUnlessEq ``J.subMax ``G.subMax⟩
  | ``Neg.neg =>
    some ⟨1, mode.pick ``UCont.neg ``Jets.neg ``Good.neg ``Has.neg,
      .keep⟩
  | ``HMul.hMul =>
    some ⟨2, mode.pick ``UCont.mul ``Jets.mul ``Good.mul ``Has.mul,
      .mul⟩
  | ``HSMul.hSMul =>
    some ⟨2, mode.pick ``UCont.smul ``Jets.smul ``Good.smul ``Has.smul,
      .mul⟩
  | ``Ul.pair =>
    some ⟨2, mode.pick ``UCont.pair ``Jets.pair ``Good.pair ``Has.pair,
      .maxUnlessEq ``J.pairMax ``G.pairMax⟩
  | ``Ul.fst =>
    some ⟨1, mode.pick ``UCont.fst ``Jets.fst ``Good.fst ``Has.fst,
      .keep⟩
  | ``Ul.snd =>
    some ⟨1, mode.pick ``UCont.snd ``Jets.snd ``Good.snd ``Has.snd,
      .keep⟩
  | ``uclm =>
    some ⟨2, mode.pick ``UCont.uclm ``Jets.uclm ``Good.uclm ``Has.uclm,
      .mul⟩
  | ``HPow.hPow =>
    some ⟨1, mode.pick ``UCont.pow ``Jets.pow ``Good.pow ``Has.pow,
      .pow⟩
  | ``Inv.inv =>
    some ⟨1, mode.pick ``UCont.inv ``Jets.inv ``Good.inv ``Has.inv,
      .inv⟩
  | ``HDiv.hDiv =>
    some ⟨2, mode.pick ``UCont.div ``Jets.div ``Good.div ``Has.div,
      .div⟩
  | _ => none

-- Apply an elementary operation rule and (for multiplicative operations)
-- simplify the output weight if a factor is 1.
def Op.apply (op : Op) (m : Mode) (args : Array Expr) : M Expr := do
  if m.gauge?.isNone then return ← rule op.thmName args
  if let .maxUnlessEq maxJ maxG := op.adjust then
    if (← output args[0]!) != (← output args[1]!) then
      return ← rule (m.forWeight maxJ maxG) args
  let p ← rule op.thmName args
  match op.adjust with
  | .mul =>
    if ← one args[0]! then return ← rule (m.forWeight ``J.oneMul ``G.oneMul) #[p]
    if ← one args[1]! then return ← rule (m.forWeight ``J.mulOne ``G.mulOne) #[p]
  | .div =>
    if ← one args[1]! then return ← rule (m.forWeight ``J.divOne ``G.divOne) #[p]
  | .inv =>
    if ← one args[0]! then return ← rule (m.forWeight ``J.invOne ``G.invOne) #[p]
  | .pow =>
    if ← one args[0]! then return ← rule (m.forWeight ``J.onePow ``G.onePow) #[p]
  | _ => pure ()
  return p
where
  one (p : Expr) : MetaM Bool := do return (← output p).nat? == some 1

def Task.inputs (t : Task) : Array Expr :=
  match t.mode with
  | .cont k => #[k, t.x]
  | .jets g k | .good g k => #[g, k, t.x]
  | .diff v => #[v, t.x]

def idProof (t : Task) : M Expr :=
  rule (t.mode.pick ``C.ident ``J.ident ``G.ident ``Has.id) t.inputs

def constProof (t : Task) (c : Expr) : M Expr :=
  rule (t.mode.pick ``C.const ``J.const ``G.const ``Has.const) (t.inputs.push c)

def mlambda (t : Task) (b : Expr) : MetaM Expr := do
  return .lam `x (← inferType t.x) b .default

def raiseOrder (mode : Mode) : MetaM Mode := do
  let k ← mode.order
  let k' ← if k.isAppOf ``Top.top then pure k else mkAppM ``HAdd.hAdd #[k, ← mkOne]
  return match mode with
  | .jets g _ => .jets g k'
  | .good g _ => .good g k'
  | _ => .cont k'

-- If saturated ufderiv taking the variable itself at the last slot.
def deriv? (b : Expr) : Option Expr :=
  if b.isAppOfArity ``ufderiv 9 && b.appArg! == .bvar 0 && !b.appFn!.hasLooseBVars then
    some b.appFn!.appArg!
  else none

-- Unfold `ud` only when at head.
def unfoldUd? (b : Expr) : MetaM (Option Expr) := do
  unless b.isAppOfArity ``ud 10 do return none
  let info ← getConstInfo ``ud
  let value ← instantiateValueLevelParams info b.getAppFn.constLevels!
  return some (value.beta b.getAppArgs)

def derivProof (t : Task) (pf : Expr) : M Expr := do
  let p ← rule (t.mode.pick ``C.deriv ``J.deriv ``G.deriv ``C.deriv) #[pf, ← t.mode.order]
  if let .diff v := t.mode then rule ``Has.leaf #[p, v]
  else return p

def compProof (t : Task) (pf pg : Expr) : M Expr := do
  let pf' ← unit t.mode pf
  rule (t.mode.pick ``UCont.post ``Jets.post ``Good.post ``Has.post) #[pf', pg]

/--
Bottom-up, no backtracking. Each recursive call returns a fully applied lemma
(up to side conditions). We infer next types/arguments with `fastApp`/`mkAppM`. In
particular, if we misidentified notation (e.g. a heterogeneous overload),
either lemma application or reconciliation with the goal at the end can fail.
-/
partial def solve (t : Task) : M Expr := withIncRecDepth do
  if let some p := (← get).cache[t]? then return p
  let p ← step ()
  let p ← if (← read).bounded then unit t.mode p else pure p
  modify fun s => { s with cache := s.cache.insert t p }
  return p
where
  step (_ : Unit) : M Expr := do
    if let some h ← findHint? t then return ← useHint t h
    let b := body t.f
    if !b.hasLooseBVars then return ← constProof t b
    if b == .bvar 0 then return ← idProof t
    if let some b' ← unfoldUd? b then
      return ← solve { t with f := ← mlambda t b' }
    if let some f := deriv? b then
      let pf ← solve { t with f, mode := ← raiseOrder t.mode }
      return ← derivProof t pf
    if let some head := b.getAppFn.constName? then
      if let some op := op? head t.mode then
        let mut args := b.getAppArgs
        if args.size < op.arity + (if op.adjust matches .pow then 1 else 0) then
          throwError "Too few arguments in{indentExpr t.f}"
        let mut params := #[]
        if op.adjust matches .pow then
          if args.back!.hasLooseBVars then
            throwError "Expected fixed parameter in{indentExpr t.f}"
          params := #[args.back!]
          args := args.pop
        let mut proofs := #[]
        for arg in args[(args.size - op.arity):] do
          proofs := proofs.push (← solve { t with f := ← mlambda t arg })
        return ← op.apply t.mode (proofs ++ params)

    -- Composition fallback: last argument is the only varying one.
    if let .app g arg := b then
      if !g.hasLooseBVars && arg != .bvar 0 then
        let pf ← solve { t with f := ← mlambda t arg }
        let mode ← if t.mode matches .diff .. then pure (.diff (← output pf)) else pure t.mode
        let pg ← solve { mode, f := g, x := arg.instantiate1 t.x }
        return ← compProof t pf pg
    throwError "No hint or rule for{indentExpr t.f}"

/-! ### Frontends -/

abbrev Hints := Option (Syntax.TSepArray `term ",")

def context (hs : Hints) (bounded := false) : TacticM Ctx := do
  let mut hints := #[]
  if let some hs := hs then
    for h in hs.getElems do
      let hint ← withRef h do
        let proof ← elabTerm h none
        ensureHasNoMVars proof
        let task ← mkTask (← instantiateMVars (← inferType proof))
        pure { task, proof, head := headOf task.f : Hint }
      hints := hints.push hint
  return { hints, bounded }

def jetProof (goal : MVarId) : M Unit := do
  let type ← instantiateMVars (← goal.getType)
  if type.hasExprMVar then throwError "Expected metavariable-free type"
  let t ← mkTask type
  let mut proof ← solve t
  if t.mode.gauge?.isSome then proof ← weaken proof t.mode type.consumeMData.appArg!
  let actual ← inferType proof
  unless ← isDefEq actual type do
    throwError "Constructed type mismatch: got{indentExpr actual}"
  goal.checkNotAssigned `ujet
  unless ← goal.checkedAssign proof do throwError "Could not assign jet result"

def evalUJet (hs : Hints) (bounded := false) : TacticM Unit := withMainContext do
  let ctx ← context hs bounded
  liftMetaTactic fun goal => do
    let (_, s) ← (jetProof goal ctx).run {}
    return s.goals.toList

def udOccurrences (type : Expr) : MetaM (Array Expr) :=
  occurrences ``ud 10 type

def diffOne (e : Expr) : M Expr := do
  match_expr e with
  | ud _ _ _ _ _ _ _ f x v =>
    rule ``Has.eq #[← solve ⟨.diff v, ← normalize f, x⟩]
  | _ => throwError "Expected ud occurrence"

def diffGoal (goal : MVarId) (atHyp : Option FVarId) : M MVarId := do
  let type ← match atHyp with
    | some h => h.getType
    | none => goal.getType
  let type ← instantiateMVars type
  if type.hasExprMVar then throwError "Expected metavariable-free type"
  let es ← udOccurrences type
  if es.isEmpty then throwError "Did not find any saturated ud occurrence"
  let mut proofs := #[]
  let mut rhss := #[]
  for e in es do
    let proof ← diffOne e
    let some (_, lhs, rhs) := (← inferType proof).eq? | throwError "Expected equality"
    unless ← isDefEq lhs e do
      throwError "Constructed LHS mismatch: got{indentExpr lhs}\ninstead of{indentExpr e}"
    proofs := proofs.push proof
    rhss := rhss.push (← Core.betaReduce rhs)
  let (newType, eqProof) ← rewriteMany type es rhss proofs
  match atHyp with
  | some h => return (← goal.replaceLocalDecl h newType eqProof).mvarId
  | none => goal.replaceTargetEq newType eqProof

def evalUDiff (hs : Hints) (hyp : Option Ident) : TacticM Unit := withMainContext do
  let ctx ← context hs
  let atHyp ← hyp.mapM fun h => getFVarId h
  liftMetaTactic fun goal => do
    let (goal', s) ← (diffGoal goal atHyp ctx).run {}
    return goal' :: s.goals.toList

/-- Prove Good/Jets/UCont goals. See module doc for hint and weight rules. -/
syntax &"ujet" (" [" term,* "]")? : tactic

/-- Variant of `ujet` trying to use weight 1 throughout. -/
syntax &"ujet!" (" [" term,* "]")? : tactic

/-- Expand `ud` expressions. Hints as for `ujet`. -/
syntax &"udiff" (" [" term,* "]")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| ujet $[[$hs,*]]?) => evalUJet hs
elab_rules : tactic
  | `(tactic| ujet! $[[$hs,*]]?) => evalUJet hs true
elab_rules : tactic
  | `(tactic| udiff $[[$hs,*]]? $[at $h]?) => evalUDiff hs h

end

end OAI.MathematicalPhysics.NewtonianGravity.UJetTac
