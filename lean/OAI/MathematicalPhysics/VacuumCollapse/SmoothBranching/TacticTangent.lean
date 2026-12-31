module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# A tactic for directional derivative calculations

See `tangent_deriv`. Like `smooth_at`, driven mostly by syntax.

```lean
sb_fix_matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

example (A : V 4 → Mat 4 4) (x : V 4) (i : Fin 4)
    (h : DifferentiableAt ℝ A x) :
    pd i (fun y => A y * (A y)ᵀ) x =
      pd i A x * (A x)ᵀ + A x * (pd i A x)ᵀ := by
  tangent_deriv
  · rfl
  · exact h

example (f : ℝ → V 4) (x : ℝ) (h : ContDiffAt ℝ 4 f x) :
    deriv (fun y => ∑ i, deriv f y i) x = ∑ i, deriv (deriv f) x i := by
  tangent_deriv (disch := apply ContDiffAt.differentiableAt_one; smooth_at; decide)
  rfl

noncomputable def actionSq (A : Mat 4 4) (v : V 4) := A *ᵥ (A *ᵥ v)

theorem actionSq_rule {A : V 4 → Mat 4 4} {f : V 4 → V 4} {B : Mat 4 4} {x v u : V 4}
    (h : HasTan x v A B) (h' : HasTan x v f u) :
    HasTan x v (fun y => actionSq (A y) (f y))
      (B *ᵥ (A x *ᵥ f x) + A x *ᵥ (B *ᵥ f x + A x *ᵥ u)) := by
  unfold actionSq
  tangent_deriv [h, h']
  rfl

example (A : V 4 → Mat 4 4) (x v : V 4)
    (h : DifferentiableAt ℝ A x) (B : Mat 4 4) (hb : fderiv ℝ A x v = B) :
    fderiv ℝ (fun y => actionSq (A y) y) x v =
      B *ᵥ (A x *ᵥ x) + A x *ᵥ (B *ᵥ x + A x *ᵥ v) := by
  tangent_deriv [actionSq_rule]
  · rw [hb]
  · exact h
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

public section

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A step in a `tangent_deriv` computation.
Certifies that `f` is differentiable at `x` with directional derivative `a`. -/
structure HasTan (x v : E) (f : E → F) (a : F) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : fderiv ℝ f x v = a

namespace HasTan
open SmoothBranching.Extensions

variable {x v : E} {f g : E → F} {a b : F} {h : E → G} {c : G}

theorem of_diff (hf : DifferentiableAt ℝ f x) :
    HasTan x v f (fderiv ℝ f x v) := ⟨hf, rfl⟩

theorem const (x v : E) (a : F) : HasTan x v (fun _ => a) 0 where
  diff := differentiableAt_const a
  eq := by rw [fderiv_const_apply]; rfl

theorem id (x v : E) : HasTan x v (fun y => y) v :=
  ⟨differentiableAt_id, by rw [fderiv_fun_id]; rfl⟩

theorem comp {g : F → G} (hf : HasTan x v f a) (hg : HasTan (f x) a g c) :
    HasTan x v (fun y => g (f y)) c := by
  refine ⟨hg.diff.comp x hf.diff, ?_⟩
  rw [fderiv_fun_comp x hg.diff hf.diff, ContinuousLinearMap.comp_apply, hf.eq, hg.eq]

theorem clm (L : F →L[ℝ] G) (hf : HasTan x v f a) :
    HasTan x v (fun y => L (f y)) (L a) :=
  hf.comp ⟨L.differentiableAt, by rw [L.fderiv]⟩

theorem add (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (fun y => f y + g y) (a + b) := by
  refine ⟨hf.diff.add hg.diff, ?_⟩
  rw [← hf.eq, ← hg.eq, fderiv_fun_add hf.diff hg.diff]; rfl

theorem neg (hf : HasTan x v f a) : HasTan x v (fun y => -f y) (-a) := by
  refine ⟨hf.diff.neg, ?_⟩
  rw [← hf.eq, fderiv_fun_neg]; rfl

theorem sub (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (fun y => f y - g y) (a - b) := by
  refine ⟨hf.diff.sub hg.diff, ?_⟩
  rw [← hf.eq, ← hg.eq, fderiv_fun_sub hf.diff hg.diff]; rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem bilinear {B : F → G → H}
    (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (hf : HasTan x v f a) (hh : HasTan x v h c) :
    HasTan x v (fun y => B (f y) (h y)) (B a (h x) + B (f x) c) where
  diff := hB.differentiableAt_comp hf.diff hh.diff
  eq := by rw [hB.fderiv_comp_apply hf.diff hh.diff, hf.eq, hh.eq]

theorem smul {s : E → ℝ} {t : ℝ} (hs : HasTan x v s t) (hf : HasTan x v f a) :
    HasTan x v (fun y => s y • f y) (t • f x + s x • a) :=
  bilinear isBoundedBilinearMap_smul hs hf

variable {r s : E → ℝ} {t u : ℝ}

theorem mul (hr : HasTan x v r t) (hs : HasTan x v s u) :
    HasTan x v (fun y => r y * s y) (t * s x + r x * u) :=
  hr.smul hs

theorem sum {ι : Type*} {f : ι → E → F} {a : ι → F} (s : Finset ι)
    (hf : ∀ i, HasTan x v (f i) (a i)) :
    HasTan x v (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const ..
  | @insert i s hs ih => simp only [Finset.sum_insert hs]; exact (hf i).add ih

theorem chain {g : ℝ → ℝ} {c : ℝ} (hs : HasTan x v s u) (hg : HasDerivAt g c (s x)) :
    HasTan x v (fun y => g (s y)) (c * u) :=
  hs.comp ⟨hg.differentiableAt, by rw [hg.hasFDerivAt.fderiv, mul_comm]; rfl⟩

theorem pow (hs : HasTan x v s u) (n : ℕ) :
    HasTan x v (fun y => s y ^ n) (n * s x ^ (n - 1) * u) :=
  hs.chain (hasDerivAt_pow _ _)

theorem inv (hs : HasTan x v s u) (hn : s x ≠ 0) :
    HasTan x v (fun y => (s y)⁻¹) (-(s x ^ 2)⁻¹ * u) :=
  hs.chain (hasDerivAt_inv hn)

theorem div_const (hr : HasTan x v r t) (c : ℝ) :
    HasTan x v (fun y => r y / c) (t / c) := by
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using hr.mul (const x v c⁻¹)

theorem div (hr : HasTan x v r t) (hs : HasTan x v s u) (hn : s x ≠ 0) :
    HasTan x v (fun y => r y / s y) (t * (s x)⁻¹ + r x * (-(s x ^ 2)⁻¹ * u)) := by
  simp only [div_eq_mul_inv]
  exact hr.mul (hs.inv hn)

theorem exp (hs : HasTan x v s u) :
    HasTan x v (fun y => Real.exp (s y)) (Real.exp (s x) * u) :=
  hs.chain (Real.hasDerivAt_exp _)

theorem sin (hs : HasTan x v s u) :
    HasTan x v (fun y => Real.sin (s y)) (Real.cos (s x) * u) :=
  hs.chain (Real.hasDerivAt_sin _)

theorem cos (hs : HasTan x v s u) :
    HasTan x v (fun y => Real.cos (s y)) (-Real.sin (s x) * u) :=
  hs.chain (Real.hasDerivAt_cos _)

theorem log (hs : HasTan x v s u) (hn : s x ≠ 0) :
    HasTan x v (fun y => Real.log (s y)) ((s x)⁻¹ * u) :=
  hs.chain (Real.hasDerivAt_log hn)

theorem sqrt (hs : HasTan x v s u) (hn : s x ≠ 0) :
    HasTan x v (fun y => Real.sqrt (s y)) ((1 / (2 * Real.sqrt (s x))) * u) :=
  hs.chain (Real.hasDerivAt_sqrt hn)

theorem prod (hf : HasTan x v f a) (hh : HasTan x v h c) :
    HasTan x v (fun y => (f y, h y)) (a, c) := by
  have H := hf.diff.hasFDerivAt.prodMk hh.diff.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [← hf.eq, ← hh.eq, H.fderiv]; rfl

theorem fst {f : E → F × G} {a : F × G} (hf : HasTan x v f a) :
    HasTan x v (fun y => (f y).1) a.1 :=
  hf.clm (ContinuousLinearMap.fst ℝ F G)

theorem snd {f : E → F × G} {a : F × G} (hf : HasTan x v f a) :
    HasTan x v (fun y => (f y).2) a.2 :=
  hf.clm (ContinuousLinearMap.snd ℝ F G)

theorem tx {n : ℕ} {f : E → V n} {a : V n} (hs : HasTan x v s u) (hf : HasTan x v f a) :
    HasTan x v (fun y => tx (s y) (f y)) (tx u a) :=
  (hs.prod hf).clm (txCLE n).toContinuousLinearMap

theorem sp {n : ℕ} {f : E → V (n+1)} {a : V (n+1)} (hf : HasTan x v f a) :
    HasTan x v (fun y => sp (f y)) (sp a) :=
  hf.clm (spCLM n)

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

theorem pi {f : m → E → F} {a : m → F} (hf : ∀ i, HasTan x v (f i) (a i)) :
    HasTan x v (fun y i => f i y) a := by
  refine ⟨differentiableAt_pi.mpr (fun i => (hf i).diff), ?_⟩
  rw [fderiv_pi (fun i => (hf i).diff)]
  exact funext (fun i => (hf i).eq)

theorem eval {f : E → m → F} {a : m → F} (hf : HasTan x v f a) (i : m) :
    HasTan x v (fun y => f y i) (a i) :=
  hf.clm (ContinuousLinearMap.proj i)

theorem matrix_of {f : E → m → n → ℝ} {a : m → n → ℝ} (hf : HasTan x v f a) :
    HasTan x v (fun y => Matrix.of (f y)) (Matrix.of a) :=
  hf

-- For a lambda explicitly returning a matrix.

theorem matrix_intro {f : m → E → n → ℝ} {a : Matrix m n ℝ}
    (hf : ∀ i, HasTan x v (f i) (a i)) :
    HasTan x v (fun y i => f i y : E → Matrix m n ℝ) a :=
  pi hf

variable {M : E → Matrix m n ℝ} {A : Matrix m n ℝ}

theorem matrix_eval (hf : HasTan x v M A) (i : m) :
    HasTan x v (fun y => M y i) (A i) :=
  eval hf i

theorem transpose (hf : HasTan x v M A) :
    HasTan x v (fun y => (M y)ᵀ) Aᵀ :=
  hf.clm transposeL

theorem matrix_mul {N : E → Matrix n p ℝ} {B : Matrix n p ℝ}
    (hf : HasTan x v M A) (hg : HasTan x v N B) :
    HasTan x v (fun y => M y * N y) (A * N x + M x * B) :=
  bilinear isBoundedBilinearMap_matrix_mul hf hg

theorem mulVec {f : E → n → ℝ} {a : n → ℝ}
    (hf : HasTan x v M A) (hg : HasTan x v f a) :
    HasTan x v (fun y => M y *ᵥ f y) (A *ᵥ f x + M x *ᵥ a) :=
  bilinear isBoundedBilinearMap_matrix_mulVec hf hg

theorem dot {f g : E → m → ℝ} {a b : m → ℝ}
    (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (fun y => f y ⬝ᵥ g y) (a ⬝ᵥ g x + f x ⬝ᵥ b) :=
  bilinear isBoundedBilinearMap_dotProduct hf hg

variable {N : E → Matrix n n ℝ} {B : Matrix n n ℝ}

theorem trace (hf : HasTan x v N B) :
    HasTan x v (fun y => (N y).trace) B.trace :=
  hf.clm (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap

theorem matrix_inv [DecidableEq n] (hf : HasTan x v N B) (hn : (N x).det ≠ 0) :
    HasTan x v (fun y => (N y)⁻¹) (-((N x)⁻¹ * B * (N x)⁻¹)) :=
  hf.comp ⟨differentiableAt_matrix_inv hn, fderiv_matrix_inv hn _⟩

theorem det [DecidableEq n] (hf : HasTan x v N B) :
    HasTan x v (fun y => (N y).det) ((B * (N x).adjugate).trace) :=
  hf.comp ⟨differentiable_det _, fderiv_det_apply _ _⟩

theorem cle (L : F ≃L[ℝ] G) (hf : HasTan x v f a) :
    HasTan x v (fun y => L (f y)) (L a) :=
  hf.clm L.toContinuousLinearMap

theorem clm_apply {g : E → F →L[ℝ] G} {b : F →L[ℝ] G}
    (hg : HasTan x v g b) (hf : HasTan x v f a) :
    HasTan x v (fun y => g y (f y)) (b (f x) + g x a) :=
  bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).isBoundedBilinearMap hg hf

theorem clm_comp {g : E → G →L[ℝ] H} {f : E → F →L[ℝ] G}
    {b : G →L[ℝ] H} {a : F →L[ℝ] G}
    (hg : HasTan x v g b) (hf : HasTan x v f a) :
    HasTan x v (fun y => (g y).comp (f y)) (b.comp (f x) + (g x).comp a) :=
  bilinear (ContinuousLinearMap.compL ℝ F G H).isBoundedBilinearMap hg hf

theorem ite (p : Prop) [Decidable p] (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (fun y => if p then f y else g y) (if p then a else b) := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hf
  · simpa only [ite_eq_right hp] using hg

theorem add_pi (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (f + g) (a + b) := hf.add hg

theorem sub_pi (hf : HasTan x v f a) (hg : HasTan x v g b) :
    HasTan x v (f - g) (a - b) := hf.sub hg

theorem neg_pi (hf : HasTan x v f a) :
    HasTan x v (-f) (-a) := hf.neg

theorem smul_pi (hs : HasTan x v s u) (hf : HasTan x v f a) :
    HasTan x v (s • f) (u • f x + s x • a) := hs.smul hf

theorem const_smul_pi (r : ℝ) (hf : HasTan x v f a) :
    HasTan x v (r • f) (r • a) := by
  change HasTan x v (fun y => r • f y) _
  simpa only [zero_smul, zero_add] using (const x v r).smul hf

theorem mul_pi (hr : HasTan x v r t) (hs : HasTan x v s u) :
    HasTan x v (r * s) (t * s x + r x * u) := hr.mul hs

theorem zero_pi (x v : E) : HasTan x v (0 : E → F) 0 :=
  const x v 0

theorem certificate (h : HasTan x v f a) (w : F) :
    HasTan x v f w = (a = w) :=
  propext ⟨fun h' => h.eq.symm.trans h'.eq, fun he => he ▸ h⟩

end HasTan

end

meta section
namespace TangentTactic

open Lean Meta

/-!
### Indexed rules and matching

Adapts `smooth_at` for HasTan rules. A request for a derivative is a
partial application `HasTan x v f` (missing last argument). It must
already be fully determined. Match rules against the request; the
final argument, the result of differentiation, is instead determined
by processing the rule premises in order. Each HasTan premise in
turn should have the first three inputs determined at the point it is
processed, with its final argument typically still unknown.
There is also satisfaction (no output argument) mode. `msmooth` and
`mtangent` use the same engine.
-/

public section

structure ArrayRules where
  /-- Request argument specifying the function codomain. Needed to recognize matrices. -/
  codomain : Nat
  pi : Name
  eval : Name
  matrix : Name
  matrixEval : Name

/-- In satisfaction mode, a grade index (argument number) and weakening lemma.
Lemma has same universe parameters as judgment and argument order:
all args (including desired grade), available grade, proof for available,
condition (e.g. desired ≤ available). -/
structure Weaken where
  arg : Nat
  via : Name

/-- Config for a judgment. Argument positions are zero based, counting implicit args.
Use with judgments of declared type syntactically ending in Prop.
As in our examples: universe parameters should already be determined by
arguments before the focus; if using weakening, no argument should have
type depending on the grade; configure a small arity. -/
structure Judgment where
  /-- Constant name -/
  name : Name
  /-- Argument position of the function driving rule lookup -/
  focus : Nat
  /-- Expected arity of that function -/
  arity : Nat := 1
  /-- During matching, require matching this many leading parameters without
  any extra instance synthesis -/
  rigid : Nat := 0
  /-- Check this initial segment of parameters (e.g. dimensions)
  just after the rest of the leading parameters. -/
  delay : Nat := 0
  /-- Special rule for syntactic constants -/
  constRule? : Option Name := none
  /-- Special rule for identity -/
  idRule? : Option Name := none
  /-- Fallback rules before decomposition, e.g. to switch judgment -/
  fallback : List Name := []
  /-- Decomposition of application (at last argument) -/
  compHeadFirst : List Name := []
  comp : List Name := []
  array? : Option ArrayRules := none
  weaken? : Option Weaken := none

structure Engine where
  judgments : List Judgment
  builtin : List Name := []
  /-- Judgment aliases to delta-expand (at end of binder telescope). -/
  expand : List Name := []
  /-- Retain proof binders when abstracting unmet premises. -/
  keepHyps : Bool := false

/-- Additional notation for directional derivative. -/
structure Alias where
  name : Name
  /-- Number of arguments just before the function and point to retain
  (the rest can be inferred). -/
  keep : Nat

/--
Derivative rewrite mode. Use one judgment, ending with arguments x v f output,
and with associated lemmas like HasTan.of_diff, HasTan.eq, HasTan.certificate.
-/
structure Derivative where
  atom : Name
  equality : Name
  certificate : Name
  /-- Base derivative (e.g. fderiv; application to a direction is via DFunLike.coe) -/
  base : Name
  /-- Extra base derivative argument also used in judgment immediately before x -/
  parameter? : Option Nat := none
  aliases : List Alias := []

end

structure Sig extends Judgment where
  size : Nat
  output : Bool

-- Reduce just enough to recognize a function at the head of a lambda body.

def headStep? (e : Expr) : Option Expr :=
  let push (f : Expr) := some (mkAppN f e.getAppArgs)
  match e.getAppFn with
  | .mdata _ f => push f
  | .letE _ _ v b _ => push (b.instantiate1 v)
  | .lam .. => if e.isApp then some e.headBeta else none
  | .const ``Function.comp _ =>
    match e.getAppArgs.toList with
    | _ :: _ :: _ :: f :: g :: x :: rest => some (rest.foldl mkApp (mkApp f (mkApp g x)))
    | _ => none
  | .const ``id _ =>
    match e.getAppArgs.toList with
    | _ :: x :: rest => some (rest.foldl mkApp x)
    | _ => none
  | _ => none

def reduceHead (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:128] do
    let some e' := headStep? e | break
    e := e'
  return e

def Sig.req? (s : Sig) (t : Expr) : Option Expr :=
  let t := t.consumeMData
  if t.isAppOfArity s.name s.size then
    some (if s.output then t.appFn! else t)
  else none

abbrev Sigs := List Sig

def req? (sigs : Sigs) (t : Expr) : Option (Sig × Expr) :=
  sigs.findSome? fun s => (s.req? t).map (s, ·)

-- Weak-head-reduced body of requested function with arity many fresh bound variables.

def Sig.body (s : Sig) (r : Expr) : Expr :=
  let f := (r.getArg! s.focus).liftLooseBVars 0 s.arity
  reduceHead (mkAppN f ((Array.range s.arity).reverse.map Expr.bvar))

abbrev Key := Name × Expr × Nat

def key (s : Sig) (e : Expr) : Key :=
  let head :=
    match e.getAppFn with
    | .const n _ => mkConst n
    | .fvar i => mkFVar i
    | .bvar i => Expr.bvar i
    | _ => mkSort 0 -- lambdas etc.
  (s.name, head, e.getAppNumArgs)

structure Rules where
  sigs : Sigs
  expand : List Name
  table : Std.HashMap Key (Array Expr) := {}

partial def expandAux (names : List Name) (t : Expr) : MetaM Expr := withIncRecDepth do
  let t := t.consumeMData
  checkSystem "judgment"
  if let .forallE n d b i := t then
    return mkForall n i d (← expandAux names b)
  let .const n us := t.getAppFn | return t
  unless names.contains n do return t
  let .defnInfo info ← getConstInfo n | throwError "expected definition for {n}"
  let e := info.value.instantiateLevelParams info.levelParams us
  expandAux names (e.beta t.getAppArgs)

def expand (rules : Rules) (t : Expr) : MetaM Expr :=
  if rules.expand.isEmpty then pure t else expandAux rules.expand t

def builtin : List Name := [
  ``HasTan.add, ``HasTan.sub, ``HasTan.neg, ``HasTan.mul,
  ``HasTan.matrix_mul, ``HasTan.div_const, ``HasTan.div, ``HasTan.inv,
  ``HasTan.matrix_inv, ``HasTan.smul, ``HasTan.pow, ``HasTan.sum,
  ``HasTan.exp, ``HasTan.log, ``HasTan.sqrt, ``HasTan.sin,
  ``HasTan.cos, ``HasTan.prod, ``HasTan.fst, ``HasTan.snd,
  ``HasTan.tx, ``HasTan.sp, ``HasTan.matrix_of, ``HasTan.transpose,
  ``HasTan.mulVec, ``HasTan.dot, ``HasTan.trace, ``HasTan.det,
  ``HasTan.clm, ``HasTan.clm_apply, ``HasTan.clm_comp, ``HasTan.cle,
  ``HasTan.ite, ``HasTan.add_pi, ``HasTan.sub_pi, ``HasTan.neg_pi,
  ``HasTan.const_smul_pi, ``HasTan.smul_pi, ``HasTan.mul_pi, ``HasTan.zero_pi]

-- Rules are local hypotheses, or constants without level arguments.

def addRule (rules : Rules) (rule : Expr) (optional := false) : MetaM Rules := do
  let t ←
    if let .const n _ := rule then pure (← getConstInfo n).type
    else instantiateMVars (← inferType rule)
  unless t.hasExprMVar do
    let t ← expand rules t
    if let some (s, r) := req? rules.sigs t.getForallBody then
      let k := key s (s.body r)
      return {rules with table := rules.table.insert k ((rules.table.getD k #[]).push rule)}
  if optional then return rules
  throwError "expected rule concluding judgment without metavariables"

def numArgs (n : Name) : MetaM Nat := do return (← getConstInfo n).type.getForallArity

def mkRules (cfg : Engine) (extra : Array Expr) (output locals : Bool) : MetaM Rules := do
  let sigs ← cfg.judgments.mapM fun j => do
    let size ← numArgs j.name
    let inputs := if output then size - 1 else size
    unless j.focus < inputs && j.weaken?.all (fun w => !output && w.arg < inputs) &&
        j.array?.all (fun a => a.codomain < inputs) do
      throwError "invalid argument index in judgment {j.name}"
    return { j with size, output : Sig }
  let mut rules : Rules := { sigs, expand := cfg.expand }
  for r in extra do rules ← addRule rules r
  if locals then
    for i in (← getLCtx).getFVarIds.reverse do
      unless (← i.getDecl).isImplementationDetail do rules ← addRule rules (mkFVar i) true
  for n in cfg.builtin do rules ← addRule rules (mkConst n)
  return rules

structure Step where
  rule : Expr
  args : Array Expr -- metavariables
  out : Expr -- derivative output; for satisfaction we put the request itself
  weaken? : Option Expr

-- Work under the arguments to the request's function.

def Sig.withArgs {α : Type} (s : Sig) (r : Expr) (k : Array Expr → MetaM α) : MetaM α := do
  let f := r.getBoundedAppFn (r.getAppNumArgs - s.focus)
  let .forallE _ t _ _ := (← inferType f).consumeMData | throwError "expected binder"
  go s.arity t #[]
where
  go : Nat → Expr → Array Expr → MetaM α
  | 0, _, xs => k xs
  | n+1, t, xs => do
    let .forallE _ d b _ ← whnf t | throwError "expected function argument"
    withLocalDeclD `x d fun x => go n (b.instantiate1 x) (xs.push x)

def parts (k : Nat) (e : Expr) : Array Expr :=
  (e.getBoundedAppArgs k).push (e.getBoundedAppFn k)

/--
Try one rule. Match the bodies under lambda, unifying the last
`k` app arguments separately before the function itself. Usually `k` is
the number of app args; smaller for e.g. composition. This nudges unification
towards the higher-order patterns we have in mind.
-/
def matchRule (rules : Rules) (s : Sig) (g e : Expr) (k : Nat) (rule : Expr)
    (headFirst := false) : MetaM Step := do
  let rule ← if let .const n _ := rule then mkConstWithFreshMVarLevels n else pure rule
  let t ← expand rules (← instantiateMVars (← inferType rule))
  let (args, bis, type) ← forallMetaTelescope t
  let some pat := s.req? type | failure
  let pp := parts k (s.body pat)
  let qq := parts k e
  guard (pp.size == qq.size)
  for p in pp, q in qq do
    guard (!q.hasLooseBVars || p.hasLooseBVars)
    if p.consumeMData.isBVar then guard (reduceHead q).isBVar
    if s.arity > 1 then
      for i in [:s.arity] do guard (!q.hasLooseBVar i || p.hasLooseBVar i)
  let synth : MetaM Unit := do
    for a in args, bi in bis do
      let m := a.mvarId!
      if bi.isInstImplicit && !(← m.isAssigned) then
        m.withContext do
          let type ← instantiateMVars (← m.getType)
          if !type.hasExprMVar then
            if let .some v ← trySynthInstance type then guard (← isDefEq a v)
  let unify (p q : Expr) : MetaM Unit := do
    unless ← isDefEq p q do
      synth
      guard (← isDefEq p q)
  -- Match parameters, function, then remaining arguments and grade.
  let patArgs := pat.getAppArgs
  let gArgs := g.getAppArgs
  let arg (i : Nat) : MetaM Unit := do
    unless s.weaken?.any (·.arg == i) do
      if i < s.rigid then guard (← isDefEq patArgs[i]! gArgs[i]!)
      else unify patArgs[i]! gArgs[i]!
  let d := min s.focus s.delay
  for i in [d:s.focus] do arg i
  for i in [:d] do arg i
  s.withArgs g fun xs => do
    if headFirst then unify (pp.back!.instantiateRev xs) (qq.back!.instantiateRev xs)
    for p in pp, q in qq do unify (p.instantiateRev xs) (q.instantiateRev xs)
  for i in [s.focus+1:gArgs.size] do arg i
  let mut weaken? := none
  if let some w := s.weaken? then
    unless ← isDefEqD patArgs[w.arg]! gArgs[w.arg]! do
      let f := mkAppN (mkConst w.via g.getAppFn.constLevels!) gArgs
      weaken? := some (mkApp f patArgs[w.arg]!)
  synth
  for a in args, bi in bis do
    if bi.isInstImplicit then guard (!(← instantiateMVars a).hasExprMVar)
    else if !s.output then
      -- In satisfaction mode, all data should be determined already,
      -- leaving only independent proof premises.
      if ← a.mvarId!.isAssigned then guard (!(← instantiateMVars a).hasExprMVar)
      else
        let t ← instantiateMVars (← inferType a)
        guard (!t.hasExprMVar)
        guard (← isProp t)
  let out := if s.output then type.consumeMData.appArg! else g
  return { rule, args, out, weaken? }

def step? (rules : Rules) (s : Sig) (r : Expr) : MetaM (Option Step) := do
  let e := s.body r
  let special (k : Nat) (n : Name) := observing? <| matchRule rules s r e k (mkConst n)
  if !e.hasLooseBVars then
    if let some n := s.constRule? then return ← special 0 n
  if s.arity == 1 && e.isBVar then
    if let some n := s.idRule? then return ← special 0 n
  for rule in rules.table.getD (key s e) #[] do
    if let some step ← observing? <| matchRule rules s r e e.getAppNumArgs rule then
      return some step
  -- Fallback decompositions.
  for n in s.fallback do
    if let some step ← special 0 n then return some step
  let isMatrix (t : Expr) : MetaM Bool := do
    return (← withImplicit (whnf t)).isAppOf ``Matrix
  match e with
  | .lam .. =>
    let some a := s.array? | return none
    special 0 (if ← isMatrix (r.getArg! a.codomain) then a.matrix else a.pi)
  | .app f z =>
    if !z.hasLooseBVars then
      let some a := s.array? | return none
      let mat ← s.withArgs r fun xs => do
        isMatrix (← inferType (f.instantiateRev xs))
      special 1 (if mat then a.matrixEval else a.eval)
    else if !f.hasLooseBVars && !(reduceHead z).isBVar then
      for n in s.compHeadFirst do
        if let some step ← observing? <| matchRule rules s r e 1 (mkConst n) true then
          return some step
      s.comp.findSomeM? (special 1)
    else return none
  | _ => return none

/-! ### Solver -/

structure Style where
  name : Name
  args : Array Expr
  x : Expr
  v : Expr
  deriving BEq, Hashable

structure Ctx where
  rootLCtx : LocalContext
  rootInsts : LocalInstances
  rules : Rules
  atom? : Option Name
  keepHyps : Bool
  /-- The binders traversed so far since the root, in reverse order. -/
  vars : List Expr := []
  style : Option Style := none

structure Result where
  val : Expr -- derivative or rewritten term; request in satisfaction mode
  proof : Expr
  deriving Inhabited

abbrev Cache (α : Type) := Std.HashMap (List Expr × Expr) α

structure State where
  holes : Std.HashMap Expr Expr := {}
  debt : Array MVarId := #[]
  solving : Std.HashMap (List Expr × Expr × Option Style) (Option Result) := {}
  visit : Cache (Option Result) := {}
  may : Std.HashMap Expr Bool := {}

abbrev M := ReaderT Ctx (StateT State MetaM)

def under {α : Type} (xs : Array Expr) (k : M α) : M α :=
  withReader (fun ctx => { ctx with vars := xs.foldl (fun l x => x :: l) ctx.vars }) k

def closed (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  if t.hasExprMVar then throwError "unexpected metavariable in {t}"
  return t

-- Abstract debts to the root context, so repeated debts under various binders
-- can be shared. The hole itself does not depend on any introduced binder.

def owe (t : Expr) : M Expr := do
  let ctx ← read
  let mut t ← Core.betaReduce (← closed t)
  let mut args := []
  for x in ctx.vars do
    if t.containsFVar x.fvarId! || (ctx.keepHyps && (← isProp (← inferType x))) then
      t ← mkForallFVars #[x] t
      args := x :: args
  t ← closed t
  let hole ←
    if let some h := (← get).holes[t]? then
      pure h
    else
      withLCtx ctx.rootLCtx ctx.rootInsts do
        if t.hasLooseBVars ||
            (collectFVars {} t).fvarIds.any (fun i => !ctx.rootLCtx.contains i) then
          throwError "internal error abstracting premise"
        unless ← isProp t do throwError "unresolved non-proof argument of type {t}"
        let h ← mkFreshExprSyntheticOpaqueMVar t
        modify fun s => { s with holes := s.holes.insert t h, debt := s.debt.push h.mvarId! }
        pure h
  return mkAppN hole args.toArray

-- Like mkAppM here, inferring leading parameters, specifying a known suffix.
-- Work in the usual metavariable context, unifying each instance solution.

def mkAppSuffix (name : Name) (xs : Array Expr) (leave : Nat := 0) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels name
  let t ← inferType f
  let (args, bis, rest) ← forallMetaBoundedTelescope t (t.getForallArity - leave - xs.size)
  let mut ty := rest
  for x in xs do
    let .forallE _ d b _ := ty.consumeMData | throwError "expected more arguments to {name}"
    unless ← isDefEqD d (← inferType x) do
      throwError "expected {d} as argument to {name}"
    ty := b.instantiate1 x
  for a in args, bi in bis do
    if bi.isInstImplicit then
      let inst ← synthInstance (← closed (← inferType a))
      unless ← isDefEqD a inst do throwError "instance mismatch building {name}"
  closed (mkAppN f (args ++ xs))

def atom (sig : Sig) (r : Expr) : M Result := do
  let some n := (← read).atom? | return ⟨r, ← owe r⟩
  let b := mkAppN (mkConst n r.getAppFn.constLevels!) r.getAppArgs
  let .forallE _ t conclusion _ ← inferType b | throwError "expected forall"
  let h ← owe t
  let .app _ val := conclusion.consumeMData | throwError "expected output"
  if let some s := (← read).style then
    if s.x == r.getArg! (sig.size-4) && s.v == r.getArg! (sig.size-3) then
      let a ← mkAppSuffix s.name (s.args ++ #[r.appArg!, s.x])
      unless ← isDefEqD a val do throwError "cannot use {a} for {val}; check instances"
      return ⟨a, mkApp b h⟩
  return ⟨val, mkApp b h⟩

-- Process recursive premises in order: a premise type ending in
-- judgment gives a request, possibly with unification metavariable(s) for its
-- output. After processing these, all data arguments must be filled in,
-- and other missing arguments give debts.
-- Premise proofs should occur nowhere else in the rule type. Rather
-- than solving proof mvars, we insert their arguments in the final
-- application. Debt holes thus also stay out of unification.

def step (recCall : Sig → Expr → M Result) (s : Step) : M Result := do
  let rules := (← read).rules
  let proofs ← s.args.mapM fun a => do
    let m := a.mvarId!
    if ← m.isAssigned then return none
    let t ← expand rules (← instantiateMVars (← m.getType))
    if (req? rules.sigs t.getForallBody).isNone then return none
    forallTelescope t fun xs t => under xs do
      let some (j, r) := req? rules.sigs t | throwError "expected judgment"
      for x in xs do discard <| closed (← inferType x)
      let res ← recCall j (← closed r)
      if j.output then
        let out := t.consumeMData.appArg!
        unless ← isDefEqD out res.val do throwError "cannot unify {out} with {res.val}"
      return some (← mkLambdaFVars xs res.proof)
  let out ← closed s.out
  let mut args := #[]
  for a in s.args, proof? in proofs do
    let m := a.mvarId!
    if let some proof := proof? then
      args := args.push proof
    else if ← m.isAssigned then
      args := args.push (← closed a)
    else
      args := args.push (← owe (← m.getType))
  let p := mkAppN s.rule args
  if let some w := s.weaken? then
    let wp := mkApp (← closed w) p
    let .forallE _ cond _ _ := (← inferType wp).consumeMData | throwError "expected condition"
    return ⟨out, mkApp wp (← owe cond)⟩
  return ⟨out, p⟩

partial def solve (j : Sig) (r : Expr) : M Result := mapMetaM withIncRecDepth do
  checkSystem "judgment"
  let ctx ← read
  let key := (ctx.vars, r, ctx.style)
  if let some hit := (← get).solving[key]? then
    if let some v := hit then return v
    else throwError "cyclic rules at {r}"
  modify fun s => { s with solving := s.solving.insert key none }
  let res ←
    if let some s ← step? ctx.rules j r then step solve s
    else atom j r
  modify fun s => { s with solving := s.solving.insert key (some res) }
  return res

-- Satisfaction mode, solving a judgment goal (possibly ∀ ...).

def satisfy (t : Expr) : M Result := do
  let rules := (← read).rules
  forallTelescope (← expand rules t) fun xs r => under xs do
    let some (j, r) := req? rules.sigs r | throwError "expected judgment"
    let some s ← step? rules j r | throwError "no applicable rule"
    return ⟨t, ← mkLambdaFVars xs (← step solve s).proof⟩

/-! ### Derivative rewrite mode -/

structure DConfig extends Derivative where
  sig : Sig
  size : Nat
  notations : List (Alias × Nat)

def mkDConfig (rules : Rules) (d : Derivative) : MetaM DConfig := do
  let [sig] := rules.sigs | throwError "expected one derivative judgment"
  let size ← numArgs d.base
  unless sig.size ≥ 4 && size ≥ 2 && d.parameter?.all (fun i => i < size && sig.size ≥ 5) do
    throwError "invalid derivative configuration"
  let notations ← d.aliases.mapM fun a => do
    let k ← numArgs a.name
    unless k ≥ a.keep + 2 do throwError "invalid derivative alias {a.name}"
    return (a, k)
  return { d with sig, size, notations }

-- Solve a derivative rewrite at the root. Need decomposition here
-- (an atom wouldn't change the term).

def root (d : DConfig) (e df v : Expr) (notation? : Option (Name × Array Expr)) :
    M (Option Result) := do
  let ctx ← read
  let x := df.appArg!
  let args := d.parameter?.toArray.map df.getArg!
  let r ← mkAppSuffix d.sig.name (args ++ #[x, v, df.appFn!.appArg!]) 1
  let some s ← step? ctx.rules d.sig r | return none
  let style := notation?.map fun (name, args) => { name, args, x, v : Style }
  let res ← withReader (fun ctx => {ctx with style}) (step solve s)
  let eq := mkApp (mkAppN (mkConst d.equality r.getAppFn.constLevels!) r.getAppArgs) res.val
  let .forallE _ _ (.app (.app _ lhs) _) _ ← inferType eq | throwError "expected equality"
  unless ← isDefEqD lhs e do
    throwError "not a directional derivative (check instances): {e}"
  return some ⟨← Core.betaReduce res.val, mkApp eq res.proof⟩

partial def may (d : DConfig) (e : Expr) : M Bool := mapMetaM withIncRecDepth do
  checkSystem "tangent_deriv"
  if let some v := (← get).may[e]? then return v
  let v ← match e with
    | .const n _ =>
      pure (n == d.base || d.aliases.any (·.name == n))
    | .app f a => may d f <||> may d a
    | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b => may d b
    | _ => pure false
  modify fun s => { s with may := s.may.insert e v }
  return v

def applied? (d : DConfig) (e : Expr) : Option (Expr × Expr) := do
  guard <| e.isAppOfArity ``DFunLike.coe 6
  let df := e.appFn!.appArg!.consumeMData
  guard <| df.isAppOfArity d.base d.size
  return (df, e.appArg!)

def noted? (d : DConfig) (e : Expr) : Option (Name × Array Expr) := do
  let (a, _) ← d.notations.find? (fun (a, k) => e.isAppOfArity a.name k)
  return (a.name, e.appFn!.appFn!.getBoundedAppArgs a.keep)

partial def unfoldNotation (d : DConfig) (e : Expr) :
    MetaM (Expr × Expr) := withIncRecDepth do
  let df ← withDefault <| unfoldDefinition e
  if let some p := applied? d df then return p
  unless (noted? d df).isSome do throwError "expected derivative, got {df}"
  unfoldNotation d df

-- The visitor returns, on progress, the new expression and a proof of
-- equality. Does not descend through a fully applied derivative.

def app (d : DConfig) (recCall : Expr → M (Option Result)) (e : Expr) :
    M (Option Result) := do
  if let some (df, v) := applied? d e then return ← root d e df v none
  if let some n := noted? d e then
    let (df, v) ← unfoldNotation d e
    return ← root d e df v (some n)
  if e.isHeadBetaTarget then return ← recCall e.headBeta
  -- Skip unapplied derivative.
  if e.isAppOfArity d.base d.size then return none
  let f := e.appFn!
  let a := e.appArg!
  match ← recCall f, ← recCall a with
  | none, none => return none
  | some r, none =>
    return some ⟨mkApp r.val a, ← withDefault (mkCongrFun r.proof a)⟩
  | none, some s =>
    return some ⟨mkApp f s.val, ← withDefault (mkCongrArg f s.proof)⟩
  | some r, some s =>
    return some ⟨mkApp r.val s.val, ← withDefault (mkCongr r.proof s.proof)⟩

def binder (recCall : Expr → M (Option Result)) (lam : Bool)
    (n : Name) (a b : Expr) (bi : BinderInfo) : M (Option Result) :=
  withLocalDecl n bi a fun x => under #[x] do
    let old := b.instantiate1 x
    let some r ← recCall old | return none
    let p ← mkLambdaFVars #[x] r.proof
    let c := r.val.abstract #[x]
    let f := mkLambda n bi a b
    let g := mkLambda n bi a c
    let u ← getLevel a
    if lam then
      let t ← inferType old
      let v ← getLevel t
      let β ← mkLambdaFVars #[x] t
      return some ⟨g, mkApp5 (mkConst ``funext [u, v]) a β f g p⟩
    else
      unless ← isProp old do throwError "rewriting under ∀ is only supported for Prop"
      return some ⟨mkForall n bi a c, mkApp4 (mkConst ``forall_congr [u]) a f g p⟩

partial def visit (d : DConfig) (e : Expr) : M (Option Result) := mapMetaM withIncRecDepth do
  checkSystem "tangent_deriv"
  unless ← may d e do return none
  let key := ((← read).vars, e)
  if let some v := (← get).visit[key]? then return v
  let v ← match e with
    | .app .. => app d (visit d) e
    | .lam n a b bi => binder (visit d) true n a b bi
    | .forallE n a b bi => binder (visit d) false n a b bi
    | .mdata _ b => visit d b
    | _ => pure none
  modify fun s => { s with visit := s.visit.insert key v }
  return v

-- Convenience for proving custom rules.

def transformGoal (d : DConfig) (t : Expr) (cert : Bool) : M (Option Result) := do
  if cert then
    if let some r := d.sig.req? t then
      let res ← solve d.sig r
      let cert := mkAppN (mkConst d.certificate r.getAppFn.constLevels!) r.getAppArgs
      let w := t.consumeMData.appArg!
      let .forallE _ F _ _ ← inferType r | throwError "expected output type"
      let eq := mkApp3 (mkConst ``Eq [← getLevel F]) F (← Core.betaReduce res.val) w
      return some ⟨eq, mkApp3 cert res.val res.proof w⟩
  visit d t

/-! ### Tactic frontend -/

def run (goal : MVarId) (at? : Option FVarId) (engine : Engine) (d? : Option Derivative)
    (rules : Array Expr) (semi locals : Bool) : MetaM (List MVarId × Array MVarId) :=
  goal.withContext do
    let ctx := {
      rootLCtx := ← getLCtx
      rootInsts := ← getLocalInstances
      rules := ← mkRules engine rules d?.isSome locals
      atom? := d?.map (·.atom)
      keepHyps := engine.keepHyps
    }
    let t ← closed (← if let some h := at? then h.getType else goal.getType)
    let solveGoal : M Result := do
      let some d := d? | return ← satisfy t
      let d ← mkDConfig ctx.rules d
      let some res ← transformGoal d t at?.isNone | throwError "no progress"
      return res
    let (r, state) ← withTransparency (if semi then .default else .implicit)
      (solveGoal ctx {})
    let proof ← instantiateMVars r.proof
    let val ← closed r.val
    for p in #[proof, val] do
      if p.hasLooseBVars || (collectFVars {} p).fvarIds.any (fun i => !ctx.rootLCtx.contains i) then
        throwError "internal error (free variable)"
    let holes : Std.HashSet MVarId := state.debt.foldl (fun s i => s.insert i) {}
    if (Expr.collectMVars {} proof).result.any (fun i => !holes.contains i) then
      throwError "internal error (unexpected metavariable)"
    if d?.isSome then
      let goal ← if let some h := at? then do
          pure (← goal.replaceLocalDecl h val proof).mvarId
        else goal.replaceTargetEq val proof
      return ([goal], state.debt)
    if at?.isSome then throwError "rewrite only supported in derivative mode"
    goal.assign proof
    return ([], state.debt)

open Lean.Elab Tactic

def evalCore (engine : Engine) (d? : Option Derivative) (rules : Array Ident)
    (semi locals : Bool) (tac : Option Syntax) (h : Option Ident) :
    TacticM Unit := focus do
  let (main, debt) ← withMainContext do
    let rules ← rules.mapM fun id => do
      let some e ← Term.resolveId? id (withInfo := true) | throwErrorAt id "unknown identifier"
      match e with
      | .const n _ => return mkConst n
      | .fvar .. => return e
      | _ => throwErrorAt id "expected lemma name"
    run (← getMainGoal) (← h.mapM getFVarId) engine d? rules semi locals
  if let some tac := tac then
    let mut todo := main.toArray
    for hole in debt do
      unless ← hole.isAssigned do
        setGoals [hole]
        evalTactic tac
        todo := todo ++ (← getUnsolvedGoals).toArray
    setGoals todo.toList
  else
    setGoals (main ++ debt.toList)

public def evalSatisfy (engine : Engine) (rules : Array Ident) (semi locals : Bool) :
    TacticM Unit :=
  evalCore engine none rules semi locals none none

public def evalDerivative (engine : Engine) (d : Derivative) (rules : Array Ident) (semi : Bool)
    (tac : Option Syntax) (h : Option Ident) : TacticM Unit :=
  evalCore engine (some d) rules semi false tac h

def flatEngine : Engine where
  judgments := [{
    name := ``HasTan
    focus := 8
    rigid := 2
    constRule? := some ``HasTan.const
    idRule? := some ``HasTan.id
    comp := [``HasTan.comp]
    array? := some {
      codomain := 1
      pi := ``HasTan.pi
      eval := ``HasTan.eval
      matrix := ``HasTan.matrix_intro
      matrixEval := ``HasTan.matrix_eval
    }
  }]
  builtin := builtin

def flatDerivative (extra : Option Name) : Derivative where
  atom := ``HasTan.of_diff
  equality := ``HasTan.eq
  certificate := ``HasTan.certificate
  base := ``fderiv
  aliases := [⟨``pd, 1⟩, ⟨``deriv, 0⟩] ++ extra.toList.map (⟨·, 1⟩)

public section

/--
Expand directional derivatives on real normed spaces.

* `tangent_deriv`: rewrites outermost `pd i f x`, `deriv f x`, `fderiv ℝ f x v`
  throughout the target; e.g. under sums. Leaves subgoals after the main goal
  (differentiability at the required points for opaque functions;
  nonvanishing for inverses; etc.). Fails if no applicable rule anywhere;
  like other rewrites, a rule needn't actually change the result.
* `tangent_deriv [r,s,...]` supplies extra rules before builtins.
  Each identifier should be a lemma/local hypothesis ending in
  `HasTan x v f a`: `f` differentiable at `x` with directional derivative `a`.
* Special case: for target `HasTan x v f a`, the tactic instead reduces to
  `b = a` where `b` is the derivative it computes (or just
  `fderiv ℝ f x v` for opaque `f`). This can help prove new rules.
* Full syntax `tangent_deriv semireducible (along := D) (disch := tac) [rules] at h`.
  Each option independent:
  * More unification transparency for rule matching (can be slow).
  * Additional derivative notion `D i f x`, like `pd`: must unfold in
    one step to `fderiv ℝ f x v` for some `v`, with exactly those explicit
    arguments, and general in codomain. Use fully applied.
  * Try `tac` on each side goal (it should succeed there, may leave subgoals).
  * Rewrite in hypothesis `h` instead of the target.

Details:

* Like `smooth_at`: head reduction under one lambda (beta, let-expression,
  `id`, composition); then syntactic constant or identity; given rules;
  builtins; fallback decompositions (vector or matrix by lambda; evaluation
  at constant index; composition in last argument); else opaque.
  No backtracking after rule matched.
* Rules indexed on head/arity of lambda body. Match via unification,
  generally `.implicit` transparency. After matching `x v f`, all data
  needed for the rule should be determined except its recursive derivative
  outputs. Premises of form `HasTan y w g ?a` (possibly under binders)
  recurse to compute `?a`, in binder order of the premises; at each step
  `y w g` must already be known. Remaining premises/proof arguments give
  side goals (proofs should not occur in the rule body/dependencies).
* Builtins include basic real arithmetic, real vector space operations,
  finite sums, matrix operations (real, elementwise norm; use `sb_fix_matrix`),
  pairs, `tx`, `sp`, CLM application, some elementary functions.
  `open scoped FastInstances FastInstances.Elementwise FastInstances.Normed`
  as appropriate often helps speed.
* Intended on ordinary goals with coherent instances, no metavariables,
  no recursive calls. Rewrites in nondependent applications, lambda and
  forall bodies, not generally e.g. lets. Supply reasonably small, syntactically
  well-behaved terms/rules. As usual, some inputs can result in large terms,
  timeout, etc. The derivative expression must be explicit (`fderiv`
  applied to a direction). For opaque leaves, tries to keep the original
  notation if direction and point haven't changed.
-/
scoped syntax &"tangent_deriv" (&" semireducible")?
  (atomic(" (" &"along") " := " ident ")")? (" (" &"disch" " := " tacticSeq ")")?
  (" [" ident,* "]")? (&" at " ident)? : tactic

elab_rules : tactic
| `(tactic| tangent_deriv $[semireducible%$semi]? $[(along := $extra)]?
      $[(disch := $tac)]? $[[$rules,*]]? $[at $h]?) => do
  let extra ← withMainContext do
    extra.mapM (fun i => realizeGlobalConstNoOverloadWithInfo i)
  evalDerivative flatEngine (flatDerivative extra) ((rules.map (·.getElems)).getD #[])
    semi.isSome (tac.map (·.raw)) h

end
end TangentTactic
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
