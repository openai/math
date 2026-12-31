module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public meta import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Engine

/-!
# The `cd` and `fd` tactics

Small, predictable tactics tailored for derivative calculations in our project
(normed spaces). Based on theorem application; extensible.

* `cd [hf, hg]` proves local regularity properties.
* `fd [hf, hg]` rewrites directional derivatives.

Like `simp only`: list your hypotheses (any terms proving regularity of functions)
explicitly. They are treated as new primitives. See examples at bottom.

## `cd`

* Target `ContDiffAt`, `DifferentiableAt`, `ContDiff`, `Differentiable`, `AnalyticAt`.
  The last goes via `ContDiffAt` of order `ω`.
* Also `HasDerivAt` and `HasFDerivAt`. `HasFDerivAt` leaves a
  `∀ v, computed v = proposed v` goal.
* Leave off list if empty. May leave side goals (including the original target
  if stuck).
* More properties can be registered in other files.

## `fd`

* Computes values of `fderiv 𝕜 f x v` and `deriv f x`. Rewrites
  outermost occurrences (under applications only; no binders).
* Also `fd ... at h`. To differentiate an eventual identity, try
  `have h' := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ h v; fd ... at h'`.
* Also `fd lhs ...` (or `rhs`): rewrite on one side only.
* Leaves the rewritten goal first (closes it on reflexivity for `Eq`,
  when rewriting the target), then any side goals.
* May make no progress if no rule applies (and leave differentiability
  goals).
* If function is a primitive `f` composed with `g`, derives formula
  `fderiv 𝕜 f y w` where `w` is the computed derivative of `g`,
  `y` is the point from your hypothesis (leaves `g x = y` as side goal
  if not defeq). If primitive is supplied by a `HasFDerivAt` hypothesis,
  derives `f' w` instead (`HasDerivAt`: `w • f'`).

## Primitives

Each hypothesis (term without holes) adds a function `f` as a new primitive.

* `ContDiffAt`, `ContDiff` or `AnalyticAt` allows using `f` in both
  `C^n` and derivative calculations (`AnalyticAt` requires completeness
  to derive `C^n`). `DifferentiableAt`, `Differentiable`, `HasFDerivAt`
  or `HasDerivAt` allows derivative calculations.
* May have leading `∀` if the parameters can be inferred from `f`
  (or base point; or are proof obligations). Use `@hf` if necessary
  to avoid filling in implicit arguments.
* Composition: for instance
  `hf : ContDiffAt ℝ 2 (fun p => F p.1 p.2) (a, b)` lets us handle
  `fun x => F (g x) (h x)`: we extract the inner function
  `fun x => (g x, h x)` and recurse. Also if `g x` or `h x` is
  constant; also nested pairs.
* The inner function must be inferable by pattern-matching the body:
  e.g., `hf : ContDiffAt ℝ 2 (fun p => F p.1 c) (a, b)` is NOT useful
  (second slot not inferred).
* Leave point equalities (inner function applied to base point = primitive
  base point) as goals if not defeq. Also order inequalities (tries defeq
  and closed `decide`, and simple rules for sums/top). No backtracking if side goals unsolved.
* **First matching primitive wins**, even if the point or order
  doesn't match. If you need the same function at different points, try
  a `∀ y ∈ s, ...` hypothesis.

## Scope

* Arithmetic operations, projections, pairs, continuous linear maps, finite
  sums and finite Pi types, nested `fderiv` and `deriv`.
  βζ, product eta and projection reduction, and saturated `id`, `Function.comp`,
  `Function.curry`, `Function.uncurry`.
* Other operations may be registered elsewhere.

* Generally syntax-directed only: e.g., use `fun x => f x + g x`, not
  `f + g` or `fun x => (f + g) x`. Use `change`, `unfold` or `simp only`
  to normalize before calling.
* Tricky patterns can confuse unification; e.g., using both `p` and `p.1`
  in a primitive may result in unwanted unfolding during packing, so that
  heads no longer match. If needed, manually do one composition step.
  Also beware loops if an extracted inner function matches the same pattern
  (e.g., pair permutation).
* `set_option trace.AutoDiff true` to debug.
  Also if typeclass failures consider `set_option maxSynthPendingDepth 3`
  and `set_option synthInstance.maxSize 512`.

## Extension

Use `@[ad_rule]` on new compositional lemmas (see examples throughout):
conclude e.g. `ContDiffAt` to support `cd`; conclude `FD` to support
`fd` and differentiability via `cd`. `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.FD 𝕜 f x v w` means
`f` differentiable at `x` and `fderiv 𝕜 f x v = w`.
Supports local/scoped attributes too.

* Ordinary rule is applied backwards by unifying the conclusion with target.
  For `FD` the last argument is an *output*, to be computed. Only input
  arguments (all but last) used in matching.
* Premises that are registered properties (possibly under foralls) are handled
  recursively. Inputs must be determined by matching the conclusion or by
  outputs of earlier premises. Other premises become side goals; also tries
  reflexivity for `Eq`, and simple order comparisons marked with `Below`.
  Non-instance parameters must be inferable like this; avoid dependencies on
  proofs. Instances are synthesized right after matching the conclusion.
* Ordinary rules indexed by head and number of arguments of the normalized
  body (apply function to a variable); also refine `DFunLike.coe` by type
  head. Constant arguments in pattern (not depending on that variable)
  expected constant syntactically.

* Matching via `isDefEq` (reducible). Prefer higher-order patterns. Write
  the conclusion already normalized.
* Other rule kinds, in decreasing order of priority:
  - `ad_rule const`: if whole body is constant.
  - `ad_rule lift hf g`: composition rule, used to lift primitive
    hypothesis `hf`. If inner function argument name `g` specified,
    pack product slots by eta-expanding its metavariable according to
    product projections used by the primitive. See `cdLocal`.
  - Ordinary rules.
  - `ad_rule app f`: Pi application special case (see `cdApp`).
  - `ad_rule fallback` (any key); `ad_rule leaf` same but leave all
    proof premises to the user.
* Within each bucket: by priority (optional trailing natural number, default
  1000; higher first; tie: more recently added first). Except lifts consider
  primitive hypotheses in order first.

Generalization: `@[ad_prop offset arity]` on new property; add `out` flag if
last argument is output. `offset` counts from the end (1 = last input),
specifying the function argument used for indexing. `arity` says how many
arguments to apply it to, to get the body (expected non-dependent function);
in packing for lift rules we look at product projections on the last of those
arguments to the primitive. `cd` works for all registered properties.

See `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.Engine` for engine.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
open scoped ContDiff

attribute [ad_prop 2 1] ContDiffAt DifferentiableAt
attribute [ad_prop 1 1] ContDiff Differentiable
attribute [ad_prop 3 1] HasFDerivAt

-- Marker for order side conditions that should try a small automatic solver.
abbrev Below (k n : ℕ∞ω) : Prop := k ≤ n

theorem Below.same (k : ℕ∞ω) : Below k k := le_rfl

def Below.test (k n : ℕ∞ω) : Bool := decide (k ≤ n)

theorem Below.byTest (k n : ℕ∞ω) (h : Below.test k n = true) : Below k n :=
  of_decide_eq_true h

abbrev Below.plus : ℕ∞ω → ℕ∞ω → ℕ∞ω := (· + ·)
abbrev Below.top : ℕ∞ω := ω

theorem Below.top_right (l : ℕ∞ω) : Below l ω := le_top
theorem Below.left (l a b : ℕ∞ω) (h : Below l a) : Below l (a+b) :=
  h.trans le_self_add
theorem Below.right (l a b : ℕ∞ω) (h : Below l b) : Below l (a+b) :=
  h.trans le_add_self
theorem Below.add (x y a b : ℕ∞ω) (h : Below x a) (h' : Below y b) :
    Below (x+y) (a+b) :=
  add_le_add h h'

-- Interface for producing rewrites.
@[ad_prop 1 0 out]
abbrev OutEq {α : Sort*} (a b : α) : Prop := a = b

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {x v : X} {n k : ℕ∞ω}

variable (𝕜) in
/-- Differentiability and the image of *one* direction under the derivative. -/
@[ad_prop 3 1 out]
structure FD (f : X → E) (x v : X) (w : E) : Prop where
  diff : DifferentiableAt 𝕜 f x
  eqn : fderiv 𝕜 f x v = w

section
variable {f : X → E} {w : E}

@[ad_rule]
theorem rewriteFD (h : FD 𝕜 f x v w) : OutEq (fderiv 𝕜 f x v) w := h.eqn

@[ad_rule]
theorem rewriteDeriv {g : 𝕜 → E} {t : 𝕜} (h : FD 𝕜 g t 1 w) :
    OutEq (deriv g t) w := h.eqn

@[ad_rule fallback]
theorem diff_of_FD (h : FD 𝕜 f x 0 w) : DifferentiableAt 𝕜 f x := h.diff

@[ad_rule leaf 0]
theorem FD.leaf (h : DifferentiableAt 𝕜 f x) : FD 𝕜 f x v (fderiv 𝕜 f x v) :=
  ⟨h, rfl⟩

theorem FD.mk' {L : X →L[𝕜] E} (h : HasFDerivAt f L x) (hw : L v = w) :
    FD 𝕜 f x v w := ⟨h.differentiableAt, h.fderiv ▸ hw⟩

@[ad_rule fallback]
theorem cdGlobal (h : ∀ x, ContDiffAt 𝕜 n f x) : ContDiff 𝕜 n f :=
  contDiff_iff_contDiffAt.2 h

@[ad_rule fallback]
theorem diffGlobal (h : ∀ x, DifferentiableAt 𝕜 f x) : Differentiable 𝕜 f := h

@[ad_rule fallback]
theorem hasFD_of_FD {L : X →L[𝕜] E} {D : X → E}
    (h : ∀ v, FD 𝕜 f x v (D v)) (hD : ∀ v, D v = L v) : HasFDerivAt f L x := by
  have hl : fderiv 𝕜 f x = L := ContinuousLinearMap.ext (fun v => (h v).eqn.trans (hD v))
  exact hl ▸ (h 0).diff.hasFDerivAt
end

/-! ### Composition with supplied primitives -/

section
variable {g : X → E} {f : E → F} {y w : E}

@[ad_rule lift hf g]
theorem cdLocal (hf : ContDiffAt 𝕜 k f y) (hg : ContDiffAt 𝕜 n g x)
    (he : g x = y) (hk : Below n k) :
    ContDiffAt 𝕜 n (fun x => f (g x)) x := by
  subst y
  exact (hf.of_le hk).comp x hg

@[ad_rule lift hf g]
theorem cdFixed (hf : ContDiff 𝕜 k f) (hg : ContDiffAt 𝕜 n g x) (hk : Below n k) :
    ContDiffAt 𝕜 n (fun x => f (g x)) x :=
  cdLocal hf.contDiffAt hg rfl hk

@[ad_rule lift hf g]
theorem FD.compHas {L : E →L[𝕜] F} (hf : HasFDerivAt f L y)
    (hg : FD 𝕜 g x v w) (he : g x = y) :
    FD 𝕜 (fun x => f (g x)) x v (L w) := by
  subst y
  exact .mk' (hf.comp x hg.diff.hasFDerivAt) (congrArg L hg.eqn)

@[ad_rule lift hf g]
theorem FD.compDiff (hf : DifferentiableAt 𝕜 f y)
    (hg : FD 𝕜 g x v w) (he : g x = y) :
    FD 𝕜 (fun x => f (g x)) x v (fderiv 𝕜 f y w) :=
  FD.compHas hf.hasFDerivAt hg he

@[ad_rule lift hf g]
theorem FD.compGlobal (hf : Differentiable 𝕜 f)
    (hg : FD 𝕜 g x v w) :
    FD 𝕜 (fun x => f (g x)) x v (fderiv 𝕜 f (g x) w) :=
  FD.compDiff (hf _) hg rfl

@[ad_rule lift hf g]
theorem FD.compLocal (hf : ContDiffAt 𝕜 k f y)
    (hg : FD 𝕜 g x v w) (he : g x = y) (hk : Below 1 k) :
    FD 𝕜 (fun x => f (g x)) x v (fderiv 𝕜 f y w) :=
  FD.compDiff ((hf.of_le hk).differentiableAt one_ne_zero) hg he

@[ad_rule lift hf g]
theorem FD.compFixed (hf : ContDiff 𝕜 k f)
    (hg : FD 𝕜 g x v w) (hk : Below 1 k) :
    FD 𝕜 (fun x => f (g x)) x v (fderiv 𝕜 f (g x) w) :=
  FD.compLocal hf.contDiffAt hg rfl hk
end

/-! ### Built-in rules -/

attribute [ad_rule const] contDiffAt_const

@[ad_rule]
theorem cdId : ContDiffAt 𝕜 n (fun x => x) x := contDiffAt_id

@[ad_rule const]
theorem FD.const (b : E) : FD 𝕜 (fun _ => b) x v 0 :=
  .mk' (hasFDerivAt_const b x) rfl

@[ad_rule]
theorem FD.id : FD 𝕜 (fun x => x) x v v := .mk' (hasFDerivAt_id x) rfl

attribute [ad_rule] ContDiffAt.prodMk ContDiffAt.fst ContDiffAt.snd
  ContDiffAt.add ContDiffAt.sub ContDiffAt.neg

theorem FD.has {f : X → E} {w : E} (h : FD 𝕜 f x v w) :
    HasFDerivAt f (fderiv 𝕜 f x) x := h.diff.hasFDerivAt

@[ad_rule]
theorem FD.pair {f : X → E} {g : X → F} {a : E} {b : F}
    (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun x => (f x, g x)) x v (a, b) :=
  .mk' (hf.has.prodMk hg.has) (congrArg₂ Prod.mk hf.eqn hg.eqn)

@[ad_rule]
theorem FD.fst {f : X → E × F} {a : E × F} (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun x => (f x).1) x v a.1 :=
  .mk' hf.has.fst (congrArg Prod.fst hf.eqn)

@[ad_rule]
theorem FD.snd {f : X → E × F} {a : E × F} (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun x => (f x).2) x v a.2 :=
  .mk' hf.has.snd (congrArg Prod.snd hf.eqn)

section
variable {f g : X → E} {a b : E}

@[ad_rule]
theorem FD.add (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun x => f x + g x) x v (a + b) :=
  .mk' (hf.has.add hg.has) (congrArg₂ (· + ·) hf.eqn hg.eqn)

@[ad_rule 1100]
theorem FD.add_const (hf : FD 𝕜 f x v a) (c : E) :
    FD 𝕜 (fun x => f x + c) x v a :=
  .mk' (hf.has.add_const c) hf.eqn

@[ad_rule 1100]
theorem FD.const_add (hf : FD 𝕜 f x v a) (c : E) :
    FD 𝕜 (fun x => c + f x) x v a :=
  .mk' (hf.has.const_add c) hf.eqn

@[ad_rule]
theorem FD.sub (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun x => f x - g x) x v (a - b) :=
  .mk' (hf.has.sub hg.has) (congrArg₂ (· - ·) hf.eqn hg.eqn)

@[ad_rule 1100]
theorem FD.sub_const (hf : FD 𝕜 f x v a) (c : E) :
    FD 𝕜 (fun x => f x - c) x v a :=
  .mk' (hf.has.sub_const c) hf.eqn

@[ad_rule 1100]
theorem FD.const_sub (hf : FD 𝕜 f x v a) (c : E) :
    FD 𝕜 (fun x => c - f x) x v (-a) :=
  .mk' (hf.has.const_sub c) (congrArg Neg.neg hf.eqn)

@[ad_rule]
theorem FD.neg (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun x => -f x) x v (-a) :=
  .mk' hf.has.neg (congrArg Neg.neg hf.eqn)

end

attribute [ad_rule] ContDiffAt.mul

section
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : X → A} {a b : A}

@[ad_rule]
theorem FD.mul (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun x => f x * g x) x v (a * g x + f x * b) :=
  .mk' (hf.has.mul' hg.has) (by rw [← hf.eqn, ← hg.eqn]; exact add_comm ..)

@[ad_rule 1100]
theorem FD.mul_const (hf : FD 𝕜 f x v a) (c : A) :
    FD 𝕜 (fun x => f x * c) x v (a * c) :=
  .mk' (hf.has.mul_const' c) (congrArg (· * c) hf.eqn)

@[ad_rule 1100]
theorem FD.const_mul (hf : FD 𝕜 f x v a) (c : A) :
    FD 𝕜 (fun x => c * f x) x v (c * a) :=
  .mk' (hf.has.const_mul c) (congrArg (c * ·) hf.eqn)

-- General smul fallback.
variable [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E] {z : X → E} {w : E}

@[ad_rule]
theorem cdSMul_gen (hf : ContDiffAt 𝕜 n f x) (hz : ContDiffAt 𝕜 n z x) :
    ContDiffAt 𝕜 n (fun x => f x • z x) x :=
  hf.smul hz

@[ad_rule]
theorem FD.smul_gen (hf : FD 𝕜 f x v a) (hz : FD 𝕜 z x v w) :
    FD 𝕜 (fun x => f x • z x) x v (a • z x + f x • w) :=
  .mk' (hf.has.smul hz.has) (by rw [← hf.eqn, ← hz.eqn]; exact add_comm ..)

end

section
variable {f : X → 𝕜} {a : 𝕜} {z : X → E} {w : E}

-- Fast path for the common case of scalars in the ground field, avoiding typeclass search.
@[ad_rule 1100]
theorem cdSMul (hf : ContDiffAt 𝕜 n f x) (hz : ContDiffAt 𝕜 n z x) :
    ContDiffAt 𝕜 n (fun x => f x • z x) x :=
  cdSMul_gen hf hz

@[ad_rule 1100]
theorem FD.smul (hf : FD 𝕜 f x v a) (hz : FD 𝕜 z x v w) :
    FD 𝕜 (fun x => f x • z x) x v (a • z x + f x • w) :=
  FD.smul_gen hf hz

@[ad_rule 1200]
theorem FD.smul_const (hf : FD 𝕜 f x v a) (c : E) :
    FD 𝕜 (fun x => f x • c) x v (a • c) :=
  .mk' (hf.has.smul_const c) (congrArg (· • c) hf.eqn)

@[ad_rule 1200]
theorem FD.const_smul (hz : FD 𝕜 z x v w) (c : 𝕜) :
    FD 𝕜 (fun x => c • z x) x v (c • w) :=
  .mk' (hz.has.const_smul c) (congrArg (c • ·) hz.eqn)

end

attribute [ad_rule] ContDiffAt.pow
attribute [ad_rule 1100] ContDiffAt.div_const

@[ad_rule]
theorem FD.pow {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {f : X → A} {a : A} (hf : FD 𝕜 f x v a) (m : ℕ) :
    FD 𝕜 (fun x => f x ^ m) x v (m * f x ^ (m - 1) * a) :=
  .mk' (hf.has.pow m) (by rw [← nsmul_eq_mul, ← hf.eqn]; rfl)

section
variable {K : Type*} [NormedField K] [NormedAlgebra 𝕜 K]
  {f g : X → K} {a b : K}

@[ad_rule]
theorem cdInv (hf : ContDiffAt 𝕜 n f x) (h : f x ≠ 0) :
    ContDiffAt 𝕜 n (fun x => (f x)⁻¹) x :=
  hf.inv h

@[ad_rule]
theorem cdDiv (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) (h : g x ≠ 0) :
    ContDiffAt 𝕜 n (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[ad_rule]
theorem FD.inv (hf : FD 𝕜 f x v a) (h : f x ≠ 0) :
    FD 𝕜 (fun x => (f x)⁻¹) x v (-(a / f x ^ 2)) := by
  rw [div_eq_mul_inv, ← inv_pow, sq, mul_left_comm, ← mul_assoc]
  exact FD.compHas (hasFDerivAt_inv' h) hf rfl

@[ad_rule]
theorem FD.div (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) (h : g x ≠ 0) :
    FD 𝕜 (fun x => f x / g x) x v ((a * g x - f x * b) / g x ^ 2) := by
  rw [sub_div, sq, mul_div_mul_right _ _ h, mul_div_assoc, sub_eq_add_neg, ← mul_neg]
  simp only [div_eq_mul_inv]
  simpa only [sq, div_eq_mul_inv] using hf.mul (hg.inv h)

@[ad_rule 1200]
theorem FD.div_const (hf : FD 𝕜 f x v a) (c : K) :
    FD 𝕜 (fun x => f x / c) x v (a / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

@[ad_rule 1100]
theorem FD.const_div (hg : FD 𝕜 g x v b) (c : K) (h : g x ≠ 0) :
    FD 𝕜 (fun x => c / g x) x v (-(c * b / g x ^ 2)) := by
  simpa only [zero_mul, zero_sub, neg_div] using (FD.const c).div hg h

end

/-! ### Continuous linear maps -/

attribute [ad_rule] ContDiffAt.clm_apply ContDiffAt.clm_comp

section
variable (L : F →L[𝕜] G) (e : F ≃L[𝕜] G)
  {z : X → F} {w : F}
  {f : X → F →L[𝕜] G} {a : F →L[𝕜] G}
  {g : X → E →L[𝕜] F} {b : E →L[𝕜] F}

@[ad_rule 1100]
theorem cdCLM (hz : ContDiffAt 𝕜 n z x) :
    ContDiffAt 𝕜 n (fun x => L (z x)) x :=
  L.contDiff.contDiffAt.comp x hz

@[ad_rule]
theorem cdCLE (hz : ContDiffAt 𝕜 n z x) :
    ContDiffAt 𝕜 n (fun x => e (z x)) x :=
  e.contDiff.contDiffAt.comp x hz

@[ad_rule]
theorem FD.clm_apply (hf : FD 𝕜 f x v a) (hz : FD 𝕜 z x v w) :
    FD 𝕜 (fun x => f x (z x)) x v (a (z x) + f x w) :=
  .mk' (hf.has.clm_apply hz.has) (by rw [← hf.eqn, ← hz.eqn]; exact add_comm ..)

@[ad_rule 1100]
theorem FD.const_clm (hz : FD 𝕜 z x v w) :
    FD 𝕜 (fun x => L (z x)) x v (L w) :=
  FD.compHas L.hasFDerivAt hz rfl

@[ad_rule]
theorem FD.const_cle (hz : FD 𝕜 z x v w) :
    FD 𝕜 (fun x => e (z x)) x v (e w) :=
  hz.const_clm e.toContinuousLinearMap

@[ad_rule 1100]
theorem FD.clm_const (hf : FD 𝕜 f x v a) (c : F) :
    FD 𝕜 (fun x => f x c) x v (a c) :=
  hf.const_clm (ContinuousLinearMap.apply 𝕜 G c)

@[ad_rule]
theorem FD.clm_comp (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun x => (f x).comp (g x)) x v (a.comp (g x) + (f x).comp b) :=
  .mk' (hf.has.clm_comp hg.has) (by rw [← hf.eqn, ← hg.eqn]; exact add_comm ..)

end

/-! ### Nested derivatives -/

section
variable {f : E → F} {g : X → E} {w : E} {h : X → E → F}

attribute [ad_rule] ContDiffAt.fderiv_succ

@[ad_rule 1100]
theorem cdFDeriv_fixed (hf : ContDiffAt 𝕜 (n + 1) f (g x))
    (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun x => fderiv 𝕜 f (g x)) x :=
  hf.fderiv_right_succ.comp x hg

@[ad_rule 1100]
theorem FD.fderiv_fixed (hf : ContDiffAt 𝕜 2 f (g x)) (hg : FD 𝕜 g x v w) :
    FD 𝕜 (fun x => fderiv 𝕜 f (g x)) x v (fderiv 𝕜 (fderiv 𝕜 f) (g x) w) :=
  FD.compLocal (hf.fderiv_right (m := 1) le_rfl) hg rfl le_rfl

@[ad_rule]
theorem FD.fderiv_joint
    (hh : ContDiffAt 𝕜 1 (fun p : X × E => fderiv 𝕜 (h p.1) p.2) (x, g x))
    (hg : FD 𝕜 g x v w) :
    FD 𝕜 (fun x => fderiv 𝕜 (h x) (g x)) x v
      (fderiv 𝕜 (fun p : X × E => fderiv 𝕜 (h p.1) p.2) (x, g x) (v, w)) :=
  FD.compLocal hh (FD.id.pair hg) rfl le_rfl

end

section
variable {f : 𝕜 → F} {g : X → 𝕜} {w : 𝕜} {h : X → 𝕜 → F}

@[ad_rule 1100]
theorem cdDeriv_fixed (hf : ContDiffAt 𝕜 (n + 1) f (g x))
    (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun x => deriv f (g x)) x :=
  (cdFDeriv_fixed hf hg).clm_apply (contDiffAt_const (c := 1))

@[ad_rule]
theorem cdDeriv_joint (hh : ContDiffAt 𝕜 (n + 1) (Function.uncurry h) (x, g x))
    (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun x => deriv (h x) (g x)) x :=
  (hh.fderiv_succ hg).clm_apply (contDiffAt_const (c := 1))

@[ad_rule 1100]
theorem FD.deriv_fixed (hf : ContDiffAt 𝕜 1 (deriv f) (g x)) (hg : FD 𝕜 g x v w) :
    FD 𝕜 (fun x => deriv f (g x)) x v (fderiv 𝕜 (deriv f) (g x) w) :=
  FD.compLocal hf hg rfl le_rfl

@[ad_rule]
theorem FD.deriv_joint
    (hh : ContDiffAt 𝕜 1 (fun p : X × 𝕜 => deriv (h p.1) p.2) (x, g x))
    (hg : FD 𝕜 g x v w) :
    FD 𝕜 (fun x => deriv (h x) (g x)) x v
      (fderiv 𝕜 (fun p : X × 𝕜 => deriv (h p.1) p.2) (x, g x) (v, w)) :=
  FD.compLocal hh (FD.id.pair hg) rfl le_rfl

end

/-! ### Finite sums and products -/

attribute [ad_rule] ContDiffAt.sum

@[ad_rule]
theorem FD.sum {ι : Type*} {s : Finset ι} {f : ι → X → E} {w : ι → E}
    (hf : ∀ i ∈ s, FD 𝕜 (f i) x v (w i)) :
    FD 𝕜 (fun x => ∑ i ∈ s, f i x) x v (∑ i ∈ s, w i) :=
  .mk' (HasFDerivAt.fun_sum (fun i hi => (hf i hi).has)) (by
    rw [sum_apply]
    exact Finset.sum_congr rfl (fun i hi => (hf i hi).eqn))

section
variable {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace 𝕜 (H i)]
    {g : (i : ι) → X → H i} {w : (i : ι) → H i} {f : X → (i : ι) → H i}

@[ad_rule]
theorem cdPi (hg : ∀ i, ContDiffAt 𝕜 n (g i) x) :
    ContDiffAt 𝕜 n (fun x i => g i x) x :=
  contDiffAt_pi.mpr hg

@[ad_rule app f]
theorem cdApp (hf : ContDiffAt 𝕜 n f x) (i : ι) :
    ContDiffAt 𝕜 n (fun x => f x i) x :=
  contDiffAt_pi.mp hf i

@[ad_rule]
theorem FD.pi (hg : ∀ i, FD 𝕜 (g i) x v (w i)) :
    FD 𝕜 (fun x i => g i x) x v w :=
  .mk' (hasFDerivAt_pi.mpr (fun i => (hg i).has)) (funext fun i => (hg i).eqn)

@[ad_rule app f]
theorem FD.app (hf : FD 𝕜 f x v w) (i : ι) :
    FD 𝕜 (fun x => f x i) x v (w i) :=
  hf.const_clm (ContinuousLinearMap.proj i)

end

variable (𝕜) in
/-- Differentiate an identity in one direction. Follow up with `fd ... at h`. -/
theorem diffEq {f g : X → E} (h : Filter.EventuallyEq (nhds x) f g) (v : X) :
    fderiv 𝕜 f x v = fderiv 𝕜 g x v :=
  DFunLike.congr_fun h.fderiv_eq v

/-! ### Other targets -/

attribute [ad_prop 3 1] HasDerivAt
attribute [ad_prop 2 1] AnalyticAt

@[ad_rule fallback]
theorem hasDeriv_of_FD {f : 𝕜 → E} {x : 𝕜} {w w' : E}
    (hf : FD 𝕜 f x 1 w) (he : w = w') :
    HasDerivAt f w' x :=
  (hf.eqn.trans he) ▸ hf.has.hasDerivAt

@[ad_rule lift hf g]
theorem FD.compDeriv {f : 𝕜 → E} {g : X → 𝕜} {y b : 𝕜} {w : E}
    (hf : HasDerivAt f w y) (hg : FD 𝕜 g x v b) (he : g x = y) :
    FD 𝕜 (fun x => f (g x)) x v (b • w) :=
  FD.compHas hf.hasFDerivAt hg he

attribute [ad_rule fallback] ContDiffAt.analyticAt

section
variable {f : E → F} {g : X → E} {y b : E}

@[ad_rule lift hf g]
theorem cdAnalytic [CompleteSpace F] (hf : AnalyticAt 𝕜 f y)
    (hg : ContDiffAt 𝕜 n g x) (he : g x = y) :
    ContDiffAt 𝕜 n (fun x => f (g x)) x :=
  cdLocal hf.contDiffAt hg he (Below.same n)

@[ad_rule lift hf g]
theorem FD.compAnalytic (hf : AnalyticAt 𝕜 f y)
    (hg : FD 𝕜 g x v b) (he : g x = y) :
    FD 𝕜 (fun x => f (g x)) x v (fderiv 𝕜 f y b) :=
  FD.compDiff hf.differentiableAt hg he

end

end OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

end

/-! ### Examples -/

open scoped ContDiff

section
variable (f : ℝ → ℝ → ℝ) (x v : ℝ)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x+x, x))
include hf

example : ContDiffAt ℝ 2 (fun y => f (y+y) y) x := by
  cd [hf]

example : DifferentiableAt ℝ (fun y => f (y+y) y) x := by
  cd [hf]

example : fderiv ℝ (fun y => f (y+y) y) x v =
    fderiv ℝ (Function.uncurry f) (x+x,x) (v+v,v) := by
  fd lhs [hf]

example (a : ℝ) (ha : a = x + x) :
    ContDiffAt ℝ 2 (fun y => f a y) x := by
  cd [hf]
  rw [ha]

end

example : ContDiff ℝ ∞ (fun x : ℝ => (x, x * x)) := by
  cd

example (g : ℝ → ℝ) (hg : Differentiable ℝ g) (x : ℝ)
    (h : Filter.EventuallyEq (nhds x) (fun x => g x + x) (fun _ => 0)) :
    fderiv ℝ g x x + x = 0 := by
  have h' := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ h x
  fd [hg] at h'
  exact h'
