module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Test fields

Closure lemmas and partial differentiation.

`stencil [hf, hg, ...]`: certify `Test`, `Fine` (smooth where
needed), or compute all partials. The engine is the `Stencil`
predicate; it's implemented by a tiny syntax-directed recursion
using closure rules for Cartesian expressions.

* Supply hints on atomic fields: `Test`, `Fine`, precomputed
  `Stencil` (all on same U), or `ContDiff ℝ ∞`. No binders.
  Matching is syntactic (also tries .implicit defeq for same head).
* Unfold definitions first. Writes answers directly in the form
  produced by the rules, so normalize input if that matters.
* Syntax: constants, coordinate x, pointwise +, -, scalar multiplication,
  real multiplication, real division by *constant*, square, pairs and
  projections, lambdas and projections for vectors, Matrix.of and rows,
  finite sums. Also D itself, not composed with a change of variables;
  when differentiating expressions containing D this treats each D-field
  as an atomic block for derivative purposes.
  Write expressions on values, not operations on functions. Head beta
  and let (within term); no general unfolding.
* Tracks a test flag crudely (e.g. in a product, either factor a test
  suffices). Finite arrays need a uniform flag among components.
* For computing partials, use `apply usingStencil U f` then in the first
  goal (a `Stencil`), unfold as needed and use the tactic. In the next
  goal you can use the `Stencil` (e.g. `.eval` computes D).

```
example (U : Set X3) (f : X3 → M3) (a : X3 → ℝ)
    (hf : Test U f) (ha : Fine U a) :
    Test U (fun x => Matrix.of fun i j => ∑ k, a x * D f x i j k * x k) := by
  apply usingStencil U (fun x => Matrix.of fun i j => ∑ k, a x * D f x i j k * x k)
  · stencil [hf, ha]
  · intro h
    exact h.test
```

`slab_bound`: like `vgrow` but also with rules e.g. for sums,
norms of lambdas, Matrix.of, entries, real inner products.
For sums over finite nonempty ι, it automatically probes a large
representative instead of unfolding all terms. Like `vgrow`,
for canonical instances and small goals; no unfolding and can
miss rules particularly with multiple ways of writing a vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

@[expose] noncomputable section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {U V : Set X3} {f g : X3 → A} {a : X3 → ℝ} {x : X3}

/-- Smooth where needed (punctual convention). -/
def Fine (U : Set X3) (f : X3 → A) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞ f x

theorem Fine.of (h : ContDiff ℝ ∞ f) : Fine U f := fun _ _ => h.contDiffAt

theorem Fine.mono (h : Fine U f) (hv : V ⊆ U) : Fine V f := fun _ hx => h _ (hv hx)

theorem Fine.diff (h : Fine U f) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (h x hx).differentiableAt (by decide)

theorem smoothAt_D (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (D f) x :=
  contDiffAt_pi.mpr fun _ => (h.fderiv_right (by decide)).clm_apply contDiffAt_const

theorem Fine.der (h : Fine U f) : Fine U (D f) := fun _ hx => smoothAt_D (h _ hx)

theorem D_congr (h : f =ᶠ[𝓝 x] g) : D f x = D g x := by
  funext i
  rw [D, D, h.fderiv_eq]

theorem D_zero : D (0 : X3 → A) = 0 := by
  ext x i
  exact pd_zero

namespace Test

theorem fine (h : Test U f) : Fine U f := Fine.of h.smooth

theorem diff (h : Test U f) (x : X3) : DifferentiableAt ℝ f x :=
  h.smooth.contDiffAt.differentiableAt (by decide)

theorem compact (h : Test U f) : IsCompact (tsupport f) := h.cpt

theorem mono (h : Test U f) (hv : U ⊆ V) : Test V f :=
  ⟨h.smooth, h.cpt, h.sub.trans hv⟩

theorem integrable (h : Test U f) : Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.cpt

theorem off (h : Test U f) (hx : x ∉ U) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hu => hx (h.sub hu))

theorem eq_zero (h : Test U f) (hx : x ∉ U) : f x = 0 := (h.off hx).self_of_nhds

theorem of_support {K : Set X3} (sm : Fine U f)
    (hc : IsCompact K) (hu : K ⊆ U) (off : ∀ x ∉ K, f x = 0) :
    Test U f := by
  have s : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by by_contra h; exact hx (off x h)) hc.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    hc.of_isClosed_subset (isClosed_tsupport _) s, s.trans hu⟩
  by_cases h : x ∈ tsupport f
  · exact sm x (hu (s h))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

theorem via (h : Test U f) {k : X3 → B} (sm : Fine U k)
    (off : ∀ x, f x = 0 → k x = 0) : Test U k :=
  of_support sm h.compact h.sub fun x hx => off x (image_eq_zero_of_notMem_tsupport hx)

theorem der (h : Test U f) : Test U (D f) :=
  of_support h.fine.der h.compact h.sub fun x hx => by
    rw [D_congr (notMem_tsupport_iff_eventuallyEq.mp hx), D_zero]
    rfl

theorem zero : Test U (0 : X3 → A) :=
  of_support (.of contDiff_const) isCompact_empty (Set.empty_subset _) fun _ _ => rfl

theorem add (h : Test U f) (k : Test U g) : Test U (f + g) :=
  ⟨h.smooth.add k.smooth, h.cpt.add k.cpt,
    (tsupport_add f g).trans (Set.union_subset h.sub k.sub)⟩

theorem smul (h : Test U f) (c : ℝ) : Test U (c • f) :=
  h.via (.of (contDiff_const.smul h.smooth)) fun x hx => by rw [Pi.smul_apply, hx, smul_zero]

theorem domain : LinearDomain (Test (A := A) U) :=
  ⟨zero, fun c _ _ hx hy => (smul hx c).add hy⟩

theorem neg (h : Test U f) : Test U (-f) := domain.neg h

theorem sub' (h : Test U f) (k : Test U g) : Test U (f - g) := domain.sub h k

theorem mix (h : Test U f) (c : ℝ) (k : Test U g) : Test U (c • f + g) := (h.smul c).add k

theorem prod (h : Test U f) {g : X3 → B} (k : Test U g) :
    Test U (fun x => (f x, g x)) := by
  refine of_support (.of (h.smooth.prodMk k.smooth)) (h.compact.union k.compact)
    (Set.union_subset h.sub k.sub) fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (f := f) (fun hy => hx (.inl hy)),
    image_eq_zero_of_notMem_tsupport (f := g) (fun hy => hx (.inr hy))]
  rfl

variable {ι : Type} [Fintype ι] {F : ι → X3 → A}

theorem pi (h : ∀ i, Test U (F i)) : Test U (fun x i => F i x) :=
  of_support (.of (contDiff_pi.mpr fun i => (h i).smooth)) (isCompact_iUnion fun i => (h i).compact)
    (Set.iUnion_subset fun i => (h i).sub) fun _ hx =>
      funext fun i => image_eq_zero_of_notMem_tsupport (f := F i) (fun hy => hx (Set.mem_iUnion.mpr ⟨i, hy⟩))

theorem sum (h : ∀ i, Test U (F i)) : Test U (fun x => ∑ i, F i x) := by
  have : Test U (∑ i, F i) := domain.submodule.sum_mem fun i _ => h i
  simpa only [← Finset.sum_apply] using this

theorem fst {G : X3 → A × B} (h : Test U G) : Test U (fun x => (G x).1) :=
  h.via (.of h.smooth.fst) fun _ hx => congrArg Prod.fst hx

theorem snd {G : X3 → A × B} (h : Test U G) : Test U (fun x => (G x).2) :=
  h.via (.of h.smooth.snd) fun _ hx => congrArg Prod.snd hx

theorem get {G : X3 → ι → A} (h : Test U G) (i : ι) : Test U (fun x => G x i) :=
  h.via (.of (contDiff_pi.mp h.smooth i)) fun _ hx => congrFun hx i

end Test

/-! ## Stencil computation

Toy calculus for Cartesian expressions here and in the mass lemma.
A stencil certifies a field as
* smooth where needed,
* with given partial derivatives there,
* flagged supported or not.

This lets us account for support, smoothness and derivatives
in a single pass. See `stencil` below. -/

structure Stencil (U : Set X3) (f : X3 → A) (flag : Bool) (grad : X3 → I3 → A) : Prop where
  fine : Fine U f
  pd_eq : ∀ ⦃x⦄, x ∈ U → ∀ i, pd i f x = grad x i
  supported : flag = true → Test U f

namespace Stencil

variable {p q : Bool} {d e : X3 → I3 → A}

theorem test (h : Stencil U f true d) : Test U f := h.supported rfl

theorem eval (h : Stencil U f p d) (hx : x ∈ U) : D f x = d x := funext (h.pd_eq hx)

theorem diff (h : Stencil U f p d) (hx : x ∈ U) : DifferentiableAt ℝ f x := h.fine.diff hx

theorem of_test (h : Test U f) : Stencil U f true (D f) :=
  ⟨h.fine, fun _ _ _ => rfl, fun _ => h⟩

theorem of_fine (h : Fine U f) : Stencil U f false (D f) :=
  ⟨h, fun _ _ _ => rfl, by simp⟩

theorem of_global (U : Set X3) (h : ContDiff ℝ ∞ f) : Stencil U f false (D f) :=
  of_fine (.of h)

theorem const (U : Set X3) (a : A) :
    Stencil U (fun _ => a) false (fun _ _ => 0) :=
  ⟨.of contDiff_const, fun _ _ _ => pd_const _, by simp⟩

theorem coord (U : Set X3) :
    Stencil U (fun x => x) false (fun _ i => Pi.single i 1) :=
  ⟨.of contDiff_id, fun _ _ _ => pd_id, by simp⟩

theorem add (h : Stencil U f p d) (k : Stencil U g q e) :
    Stencil U (fun x => f x + g x) (p && q) (fun x i => d x i + e x i) where
  fine x hx := (h.fine x hx).add (k.fine x hx)
  pd_eq x hx i := by rw [pd_fun_add (h.diff hx) (k.diff hx), h.pd_eq hx, k.pd_eq hx]
  supported := by
    rw [Bool.and_eq_true]
    exact fun b => (h.supported b.1).add (k.supported b.2)

theorem neg (h : Stencil U f p d) :
    Stencil U (fun x => - f x) p (fun x i => - d x i) where
  fine x hx := (h.fine x hx).neg
  pd_eq x hx i := by rw [pd_fun_neg, h.pd_eq hx]
  supported b := (h.supported b).neg

theorem sub (h : Stencil U f p d) (k : Stencil U g q e) :
    Stencil U (fun x => f x - g x) (p && q) (fun x i => d x i - e x i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem smul {c : X3 → I3 → ℝ} (h : Stencil U a p c) (k : Stencil U f q d) :
    Stencil U (fun x => a x • f x) (p || q)
      (fun x i => c x i • f x + a x • d x i) := by
  have s : Fine U (fun x => a x • f x) := fun x hx => (h.fine x hx).smul (k.fine x hx)
  refine ⟨s, ?_, ?_⟩
  · intro x hx i
    rw [pd_fun_smul (h.diff hx) (k.diff hx), h.pd_eq hx, k.pd_eq hx]
  · rw [Bool.or_eq_true]
    rintro (b|b)
    · exact (h.supported b).via s fun _ hx => by rw [hx, zero_smul]
    · exact (k.supported b).via s fun _ hx => by rw [hx, smul_zero]

theorem der (h : Stencil U f p d) : Stencil U (D f) p (D (D f)) :=
  ⟨h.fine.der, fun _ _ _ => rfl, fun b => (h.supported b).der⟩

theorem pair {g : X3 → B} {e : X3 → I3 → B} (h : Stencil U f p d)
    (k : Stencil U g q e) :
    Stencil U (fun x => (f x, g x)) (p && q) (fun x i => (d x i, e x i)) where
  fine x hx := (h.fine x hx).prodMk (k.fine x hx)
  pd_eq x hx i := by rw [pd_prodMk (h.diff hx) (k.diff hx), h.pd_eq hx, k.pd_eq hx]
  supported := by
    rw [Bool.and_eq_true]
    exact fun b => (h.supported b.1).prod (k.supported b.2)

theorem fst {f : X3 → A × B} {d : X3 → I3 → A × B} (h : Stencil U f p d) :
    Stencil U (fun x => (f x).1) p (fun x i => (d x i).1) where
  fine x hx := (h.fine x hx).fst
  pd_eq x hx i := by rw [pd_fst (h.diff hx), h.pd_eq hx]
  supported b := (h.supported b).fst

theorem snd {f : X3 → A × B} {d : X3 → I3 → A × B} (h : Stencil U f p d) :
    Stencil U (fun x => (f x).2) p (fun x i => (d x i).2) where
  fine x hx := (h.fine x hx).snd
  pd_eq x hx i := by rw [pd_snd (h.diff hx), h.pd_eq hx]
  supported b := (h.supported b).snd

variable {ι : Type} [Fintype ι]

theorem get {f : X3 → ι → A} {d : X3 → I3 → ι → A} (h : Stencil U f p d) (j : ι) :
    Stencil U (fun x => f x j) p (fun x i => d x i j) where
  fine x hx := contDiffAt_pi.mp (h.fine x hx) j
  pd_eq x hx i := by rw [pd_apply (h.diff hx), h.pd_eq hx]
  supported b := (h.supported b).get j

variable {F : ι → X3 → A} {G : ι → X3 → I3 → A}

theorem pi (h : ∀ j, Stencil U (F j) p (G j)) :
    Stencil U (fun x j => F j x) p (fun x i j => G j x i) where
  fine x hx := contDiffAt_pi.mpr fun j => (h j).fine x hx
  pd_eq _ hx i := (pd_pi fun j => (h j).diff hx).trans (funext fun j => (h j).pd_eq hx i)
  supported b := Test.pi fun j => (h j).supported b

theorem sum (h : ∀ j, Stencil U (F j) p (G j)) :
    Stencil U (fun x => ∑ j, F j x) p (fun x i => ∑ j, G j x i) where
  fine x hx := ContDiffAt.sum fun j _ => (h j).fine x hx
  pd_eq _ hx i := (pd_fun_sum fun j _ => (h j).diff hx).trans
    (Finset.sum_congr rfl fun j _ => (h j).pd_eq hx i)
  supported b := Test.sum fun j => (h j).supported b

theorem mul {f g : X3 → ℝ} {d e : X3 → I3 → ℝ} (h : Stencil U f p d)
    (k : Stencil U g q e) :
    Stencil U (fun x => f x * g x) (p || q)
      (fun x i => d x i * g x + f x * e x i) :=
  h.smul k

theorem matrix {κ : Type} [Fintype κ] {f : X3 → ι → κ → ℝ} {d : X3 → I3 → ι → κ → ℝ}
    (h : Stencil U f p d) :
    Stencil U (fun x => Matrix.of (f x)) p (fun x i => Matrix.of (d x i)) := h

theorem row {κ : Type} [Fintype κ] {f : X3 → Matrix ι κ ℝ} {d : X3 → I3 → Matrix ι κ ℝ}
    (h : Stencil U f p d) (j : ι) :
    Stencil U (fun x => f x j) p (fun x i => d x i j) :=
  get (f := f) (d := d) h j

theorem zero (U : Set X3) (z : A) (hz : z = 0) :
    Stencil U (fun _ => z) true (fun _ _ => 0) := by
  subst z
  exact ⟨.of contDiff_const, fun _ _ _ => pd_const _, fun _ => Test.zero⟩

theorem div_const {f : X3 → ℝ} {d : X3 → I3 → ℝ} (h : Stencil U f p d) (r : ℝ) :
    Stencil U (fun x => f x / r) p (fun x i => d x i / r) := by
  simpa only [Bool.or_false, mul_zero, add_zero, div_eq_mul_inv] using h.mul (const U r⁻¹)

theorem square {f : X3 → ℝ} {d : X3 → I3 → ℝ} (h : Stencil U f p d) :
    Stencil U (fun x => f x ^ 2) p (fun x i => 2 * f x * d x i) := by
  simpa only [Bool.or_self, mul_comm (d _ _), ← two_mul, ← mul_assoc, sq] using h.mul h

end Stencil

theorem usingStencil (U : Set X3) (f : X3 → A) {p d} {P : Prop}
    (h : Stencil U f p d) (k : Stencil U f p d → P) : P := k h

end

meta section
open Lean Meta Elab

namespace Builder

private def field (e : Expr) := mkLambda `x .default (mkConst ``X3) e

-- Weak head: zeta, beta, metadata.

private partial def head (e : Expr) : Expr :=
  match e.getAppFn with
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | .lam .. => if e.isApp then head e.headBeta else e
  | _ => e

private structure Hint where
  proof : Expr
  body : Expr

private def body (f : Expr) := head (mkApp f (.bvar 0))

private def hint (u h : Expr) : MetaM Hint := do
  let n := ((← inferType h).consumeMData).getAppFn.constName?
  let s ←
    if n == some ``Stencil then pure h
    else if n == some ``Test then mkAppM ``Stencil.of_test #[h]
    else if n == some ``Fine then mkAppM ``Stencil.of_fine #[h]
    else mkAppM ``Stencil.of_global #[u, h]
  return ⟨s, body ((← inferType s).consumeMData.getAppArgs[4]!)⟩

private abbrev Cache := Std.HashMap Expr Expr

private partial def build (u : Expr) (hints : Array Hint) (e : Expr) :
    StateT Cache MetaM Expr := do
  let e := head e
  if let some p := (← get)[e]? then
    let ctx ← getLCtx
    if !p.hasAnyFVar (fun i => !ctx.contains i) then return p
  let p ← step e
  modify (·.insert e p)
  return p
where
  step (e : Expr) : StateT Cache MetaM Expr := do
    for h in hints do
      if h.body == e then return h.proof
      if h.body.getAppFn == e.getAppFn && h.body.getAppNumArgs == e.getAppNumArgs then
        if ← withImplicit (isDefEqGuarded (field h.body) (field e)) then return h.proof
    if !e.hasLooseBVars then
      if e.isAppOf ``OfNat.ofNat && e.getAppArgs[1]?.bind Expr.rawNatLit? == some 0 then
        mkAppM ``Stencil.zero #[u, e, ← mkEqRefl e]
      else mkAppM ``Stencil.const #[u, e]
    else if e.isBVar then mkAppM ``Stencil.coord #[u]
    else
      let rec' := build u hints
      if let .lam _ t b _ := e then
        if t.hasLooseBVars then throwError "dependent tuple"
        let p ← withLocalDeclD `j t fun j => do mkLambdaFVars #[j] (← rec' (b.instantiate1 j))
        return ← mkAppM ``Stencil.pi #[p]
      let .app f x := e | throwError "unknown stencil node {field e}"
      let unary (n : Name) := do mkAppM n #[← rec' x]
      let binary (n : Name) := do mkAppM n #[← rec' f.appArg!, ← rec' x]
      match e.getAppFn.constName?, e.getAppNumArgs with
      | some ``HAdd.hAdd, 6 => binary ``Stencil.add
      | some ``HSub.hSub, 6 => binary ``Stencil.sub
      | some ``HMul.hMul, 6 => binary ``Stencil.mul
      | some ``HSMul.hSMul, 6 => binary ``Stencil.smul
      | some ``HDiv.hDiv, 6 =>
        if x.hasLooseBVars then throwError "only division by constant"
        mkAppM ``Stencil.div_const #[← rec' f.appArg!, x]
      | some ``HPow.hPow, 6 =>
        unless x.isAppOfArity ``OfNat.ofNat 3 && x.getAppArgs[1]!.rawNatLit? == some 2 do
          throwError "only squares"
        mkAppM ``Stencil.square #[← rec' f.appArg!]
      | some ``Prod.mk, 4 => binary ``Stencil.pair
      | some ``Neg.neg, 3 => unary ``Stencil.neg
      | some ``Prod.fst, 3 => unary ``Stencil.fst
      | some ``Prod.snd, 3 => unary ``Stencil.snd
      | some ``DFunLike.coe, 6 =>
        unless f.appArg!.isAppOf ``Matrix.of do throwError "expected Matrix.of"
        unary ``Stencil.matrix
      | some ``Finset.sum, 5 =>
        unless f.appArg!.isAppOf ``Finset.univ do throwError "only sums over univ"
        let idx := e.getAppArgs[0]!
        if idx.hasLooseBVars then throwError "dependent sum"
        let p ← withLocalDeclD `j idx fun j => do mkLambdaFVars #[j] (← rec' (mkApp x j))
        mkAppM ``Stencil.sum #[p]
      | some ``D, 5 =>
        if !x.isBVar || f.hasLooseBVars then throwError "composed derivatives"
        mkAppM ``Stencil.der #[← rec' (body f.appArg!)]
      | _, _ =>
        if x.hasLooseBVars then throwError "unknown stencil node {field e}"
        let p ← rec' f
        let a := (← inferType p).consumeMData.getAppArgs[0]!
        let row ← withReducible do return (← whnf a).isAppOf ``Matrix
        mkAppM (if row then ``Stencil.row else ``Stencil.get) #[p, x]

end Builder

open Builder Tactic

/-- Close a stencil, Test or Fine goal. See module doc. -/
scoped elab &"stencil" " [" hs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Stencil || t.isAppOf ``Test || t.isAppOf ``Fine do
    throwError "expected Stencil, Test or Fine"
  let u := t.getAppArgs[3]!
  let e := t.getAppArgs[4]!
  if u.hasExprMVar || e.hasExprMVar then throwError "domain/field has metavariables"
  let hints ← hs.getElems.mapM fun h => do
    let v ← instantiateMVars (← Tactic.elabTerm h none)
    if v.hasExprMVar then throwError "hint has metavariables"
    Builder.hint u v
  let p ← (build u hints (body e)).run' {}
  let p ←
    if t.isAppOf ``Test then mkAppM ``Stencil.test #[p]
    else if t.isAppOf ``Fine then mkAppM ``Stencil.fine #[p]
    else pure p
  g.assignIfDefEq p
  replaceMainGoal []

end

/-! ## Estimates with finite sums and tuples

See `slab_bound`.
-/

namespace Probe
noncomputable section

variable {ι κ A : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup A]

theorem iteBound (p : Prop) (d : Decidable p) (x y : A) :
    ‖@ite A p d x y‖ ≤ ‖x‖ + ‖y‖ := by
  split
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem entry (f : ι → A) (i : ι) : ‖f i‖ ≤ ‖f‖ := norm_le_pi_norm _ _

theorem row (f : Matrix ι κ ℝ) (i : ι) : ‖f i‖ ≤ ‖f‖ :=
  entry (A := κ → ℝ) f i

variable [Nonempty ι]

opaque champ (f : ι → A) : { i // ∀ j, ‖f j‖ ≤ ‖f i‖ } :=
  Classical.indefiniteDescription _ (Finite.exists_max (fun i => ‖f i‖))

theorem pi (f : ι → A) : ‖f‖ = ‖f (champ f)‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (champ f).property) (entry _ _)

theorem matrix (f : ι → κ → ℝ) : ‖Matrix.of f‖ = ‖f (champ f)‖ := pi f

theorem sum (f : ι → A) :
    ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * ‖f (champ f)‖ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact (norm_sum_le ..).trans <| Finset.sum_le_card_nsmul _ _ _ fun i _ => (champ f).property i

theorem inner [InnerProductSpace ℝ A] (x y : A) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  norm_inner_le_norm (𝕜 := ℝ) x y

theorem norm_adj {B : Type} [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace A] [CompleteSpace B] (f : A →L[ℝ] B) :
    ‖adj f‖ = ‖f‖ := ContinuousLinearMap.adjoint.norm_map _

end

meta section
open Lean Meta Elab Tactic

private def hookStep (x : Expr) : MetaM (Option Expr) := do
  let tryL := Grow.V.tryLemma
  let y := if x.isAppOfArity ``Norm.norm 3 then Builder.head x.appArg! else x
  if y.isLambda then return ← tryL ``pi #[y]
  let .app f i := y | return none
  if y.isAppOfArity ``ite 5 then return ← tryL ``iteBound (y.getAppArgs.extract 1 5)
  if y.isAppOfArity ``Finset.sum 5 && f.appArg!.isAppOf ``Finset.univ then
    return ← tryL ``sum #[i]
  if y.isAppOfArity ``DFunLike.coe 6 && f.appArg!.isAppOf ``Matrix.of then
    return ← tryL ``matrix #[i]
  if y.isAppOfArity ``Inner.inner 5 then
    return ← tryL ``Probe.inner #[f.appArg!, i]
  if y.isAppOfArity ``adj 9 then return ← tryL ``norm_adj #[i]
  if !(← withReducible (whnf (← inferType i))).isAppOf ``Fin then return none
  let t ← withReducible (whnf (← inferType f))
  tryL (if t.isAppOf ``Matrix then ``row else ``entry) #[f, i]

private def hook (reverse : Bool) : Grow.Hook :=
  fun x => do
    match ← hookStep x with
    | some e => return #[e]
    | none => Grow.vecHookWith reverse x

end
end Probe

meta section
open Lean Elab Tactic

/-- Like `vgrow`, with a few more rules for Cartesian calculations (see file). -/
scoped elab &"slab_bound" " [" hs:term,* "]" : tactic =>
  Grow.evalVec (Probe.hook false) hs.getElems

scoped elab &"slab_bound!" " [" hs:term,* "]" : tactic =>
  Grow.evalVec (Probe.hook true) hs.getElems

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
