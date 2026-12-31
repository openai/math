module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Bounded rewrites

The tactic `bdrew` rewrites estimates using
other estimates (on differences) as if they were equations: it synthesizes
and absorbs a bound on the error of the rewrite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
open scoped Est

/-- Estimate predicate for the error in rewriting a sequence `x` to `y`.
Extend `bdrew` by providing `@[est]` rules for this predicate.
-/
@[expose, estimate x -z]
def Gauge.Delta (G : Gauge) {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]
    (x y : ℋ E) (z : ℋ ℝ) : Prop :=
  G.Dom (x - y) z

/-! ## Estimating the error of a rewrite

Given two versions of an expression, `est` can propagate Delta up through
the syntax to estimate their difference. Size is the output parameter.
We include higher-priority one-sided rules, to preserve good estimates (and
not look for unnecessary bounds) when only one input changes.
-/

namespace Gauge.Delta

variable {G : Gauge} {E F : ℋ (Type*)} {a b c d : ℋ ℝ}

section Basic
variable [∀ [Cur], SeminormedAddCommGroup E] {x x' y y' : ℋ E}

theorem dom (h : G.Delta x x' a) : G.Dom (x - x') a := h

@[est 11000] theorem refl : G.Delta x x 0 :=
  Gauge.Dom.zero.congr (Ev.all (sub_self _).symm)

@[est_weaken] theorem mono (h : G.Delta x x' a) (ha : G.Dom a b) :
    G.Delta x x' b := h.dom.trans ha

theorem symm (h : G.Delta x x' a) : G.Delta x' x a :=
  h.dom.neg.congr (Ev.all (neg_sub _ _))

/-- Chaining along an intermediate value, e.g. for a bilinear operation.
`via (f x y')` treats the left input as unchanged in the first step. -/
theorem via (x'' : ℋ E) (hx : G.Delta x x'' a) (hx' : G.Delta x'' x' b) :
    G.Delta x x' (|a| ⊔ |b|) :=
  (hx.dom.add_max hx'.dom).congr (Ev.all (sub_add_sub_cancel _ _ _))

@[est] theorem neg (hx : G.Delta x x' a) :
    G.Delta (-x) (-x') a :=
  hx.symm.dom.congr (Ev.all (neg_sub_neg _ _).symm)

@[est 1001] theorem add_left (hx : G.Delta x x' a) :
    G.Delta (x + y) (x' + y) a :=
  hx.dom.congr (Ev.all (add_sub_add_right_eq_sub _ _ _).symm)

@[est 1001] theorem add_right (hy : G.Delta y y' b) :
    G.Delta (x + y) (x + y') b :=
  hy.dom.congr (Ev.all (add_sub_add_left_eq_sub _ _ _).symm)

@[est] theorem add (hx : G.Delta x x' a) (hy : G.Delta y y' b) :
    G.Delta (x + y) (x' + y') (|a| ⊔ |b|) :=
  via (x' + y) hx.add_left hy.add_right

@[est 1001] theorem sub_left (hx : G.Delta x x' a) :
    G.Delta (x - y) (x' - y) a :=
  hx.dom.congr (Ev.all (sub_sub_sub_cancel_right _ _ _).symm)

@[est 1001] theorem sub_right (hy : G.Delta y y' b) :
    G.Delta (x - y) (x - y') b :=
  hy.symm.dom.congr (Ev.all (sub_sub_sub_cancel_left _ _ _).symm)

@[est] theorem sub (hx : G.Delta x x' a) (hy : G.Delta y y' b) :
    G.Delta (x - y) (x' - y') (|a| ⊔ |b|) :=
  via (x' - y) hx.sub_left hy.sub_right

@[est] theorem norm (hx : G.Delta x x' a) :
    G.Delta ‖x‖ ‖x'‖ a :=
  hx.dom.mono_left (Ev.all (abs_norm_sub_norm_le _ _))

@[est] theorem abs (hx : G.Delta a b c) : G.Delta |a| |b| c :=
  hx.norm

@[est] theorem sum {ι : Type*} (s : Finset ι) {f f' : ℋ (ι → E)}
    (h : ∀ i ∈ s, G.Delta (f i) (f' i) a) :
    G.Delta (∑ i ∈ s, f i) (∑ i ∈ s, f' i) a :=
  (Gauge.Dom.sum s (fun i hi => (h i hi).dom)).congr
    (Ev.all (Finset.sum_sub_distrib _ _))

end Basic

section Mul
variable [∀ [Cur], NonUnitalSeminormedRing E] {x x' y y' : ℋ E}

@[est 1001] theorem mul_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x * y) (x' * y) (a * d) :=
  (hx.dom.mul hy).congr (Ev.all (sub_mul _ _ _))

@[est 1001] theorem mul_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x * y) (x * y') (c * b) :=
  (hx.mul hy.dom).congr (Ev.all (mul_sub _ _ _))

@[est] theorem mul (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x * y) (x' * y') (|c * b| ⊔ |a * d|) :=
  via (x * y') (hy.mul_right sx) (hx.mul_left sy)

end Mul

section SMul
variable [∀ [Cur], SeminormedRing E] [∀ [Cur], SeminormedAddCommGroup F]
  [∀ [Cur], Module E F] [∀ [Cur], IsBoundedSMul E F]
  {x x' : ℋ E} {y y' : ℋ F}

@[est 1001] theorem smul_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x • y) (x' • y) (a * d) :=
  (hx.dom.smul hy).congr (Ev.all (sub_smul _ _ _))

@[est 1001] theorem smul_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x • y) (x • y') (c * b) :=
  (hx.smul hy.dom).congr (Ev.all (smul_sub _ _ _))

@[est] theorem smul (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x • y) (x' • y') (|c * b| ⊔ |a * d|) :=
  via (x • y') (hy.smul_right sx) (hx.smul_left sy)

end SMul

section Pow
variable [∀ [Cur], SeminormedRing E] [∀ [Cur], NormOneClass E] {x y : ℋ E}

theorem pow_of_dom (h : G.Delta x y a) (hx : G.Dom x b) (hy : G.Dom y b)
    (n : ℕ) : G.Delta (x ^ n) (y ^ n) (b ^ (n - 1) * a) := by
  cases n with
  | zero =>
    exact Gauge.Dom.zero.congr (Ev.all (by intro; dsimp only; rw [pow_zero, pow_zero, sub_self]))
  | succ n =>
    rw [Nat.succ_sub_one]
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one, pow_zero, one_mul] using h
    | succ n ih =>
      have lhs := (hx.pow (n + 1)).mul h.dom
      have rhs : G.Dom ((x ^ (n + 1) - y ^ (n + 1)) * y) (b ^ (n + 1) * a) :=
        (ih.dom.mul hy).congr_right (Ev.all (by intro; rw [pow_succ, mul_right_comm]))
      refine (lhs.add rhs).congr (Ev.all ?_)
      intro
      dsimp only
      rw [mul_sub, sub_mul, sub_add_sub_cancel, ← pow_succ, ← pow_succ]

@[est] theorem pow (h : G.Delta x y a) (hx : G.Dom x b) (hy : G.Dom y c)
    (n : ℕ) :
    G.Delta (x ^ n) (y ^ n) ((|b| ⊔ |c|) ^ (n - 1) * a) :=
  h.pow_of_dom (hx.mono_sup_left _) (hy.mono_sup_right _) _

end Pow

section Div
variable [∀ [Cur], NormedDivisionRing E] {x x' y y' : ℋ E}

@[est] theorem inv (h : G.Delta x y a) (hx : Ev (x ≠ 0)) (hy : Ev (y ≠ 0)) :
    G.Delta x⁻¹ y⁻¹ (‖x⁻¹‖ * a * ‖y⁻¹‖) :=
  ((Gauge.Dom.self_norm.mul h.symm.dom).mul Gauge.Dom.self_norm).congr (by
    evt [hx, hy]; exact (inv_sub_inv' hx hy).symm)

@[est 1001] theorem div_left (h : G.Delta x x' a) (hy : G.Dom y⁻¹ d) :
    G.Delta (x / y) (x' / y) (a * d) := by
  simpa only [div_eq_mul_inv] using h.mul_left hy

@[est 1001] theorem div_right (h : G.Delta y⁻¹ y'⁻¹ b) (hx : G.Dom x c) :
    G.Delta (x / y) (x / y') (c * b) := by
  simpa only [div_eq_mul_inv] using h.mul_right hx

@[est] theorem div (hx : G.Delta x x' a) (hy : G.Delta y⁻¹ y'⁻¹ b)
    (sx : G.Dom x c) (sy : G.Dom y'⁻¹ d) :
    G.Delta (x / y) (x' / y') (|c * b| ⊔ |a * d|) := by
  simpa only [div_eq_mul_inv] using hx.mul hy sx sy

end Div

section Coord
variable [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], SeminormedAddCommGroup F]
  {ι : Type*} [Fintype ι] {n : ℕ} {p p' : ℋ (E × F)}

@[est] theorem fst (h : G.Delta p p' a) : G.Delta p.1 p'.1 a := h.dom.fst
@[est] theorem snd (h : G.Delta p p' a) : G.Delta p.2 p'.2 a := h.dom.snd

@[est] theorem prodMk {x x' : ℋ E} {y y' : ℋ F} (hx : G.Delta x x' a) (hy : G.Delta y y' b) :
    G.Delta (x, y) (x', y') (|a| ⊔ |b|) :=
  hx.dom.prodMk_max hy.dom

@[est 10] theorem coord {x x' : ℋ (ι → E)} (h : G.Delta x x' a) (i : ℋ ι) :
    G.Delta (x i) (x' i) a :=
  h.dom.coord i

@[est 20] theorem mkPi {f f' : ι → ℋ E} (h : ∀ i, G.Delta (f i) (f' i) a) :
    G.Delta (fun i => f i) (fun i => f' i) a :=
  Gauge.Dom.mkPi (fun i => (h i).dom)

@[est] theorem tail {x x' : ℋ (X (n + 1))} (h : G.Delta x x' a) :
    G.Delta (X.tail x) (X.tail x') a :=
  h.dom.tail

@[est] theorem vecCons {x x' : ℋ E} {y y' : ℋ (Fin n → E)}
    (hx : G.Delta x x' a) (hy : G.Delta y y' b) :
    G.Delta (Matrix.vecCons x y) (Matrix.vecCons x' y') (|a| ⊔ |b|) :=
  (hx.dom.vecCons_max hy.dom).congr (Ev.all (Matrix.cons_sub_cons ..).symm)

@[est] theorem cons {x x' : ℋ ℝ} {y y' : ℋ (X n)}
    (hx : G.Delta x x' a) (hy : G.Delta y y' b) :
    G.Delta (X.cons x y) (X.cons x' y') (|a| ⊔ |b|) :=
  hx.vecCons hy

end Coord

section Dot
variable [∀ [Cur], NonUnitalSeminormedRing E] {ι : Type*} [Fintype ι] {x x' y y' : ℋ (ι → E)}

@[est 1001] theorem dot_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x ⬝ᵥ y) (x' ⬝ᵥ y) (a * d) :=
  (hx.dom.dot hy).congr (Ev.all (sub_dotProduct ..))

@[est 1001] theorem dot_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x ⬝ᵥ y) (x ⬝ᵥ y') (c * b) :=
  (hx.dot hy.dom).congr (Ev.all (dotProduct_sub ..))

@[est] theorem dot (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x ⬝ᵥ y) (x' ⬝ᵥ y') (|c * b| ⊔ |a * d|) :=
  via (x ⬝ᵥ y') (hy.dot_right sx) (hx.dot_left sy)

end Dot

section Clm
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : ℋ (Type*)}
  [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace 𝕜 E]
  [∀ [Cur], SeminormedAddCommGroup F] [∀ [Cur], NormedSpace 𝕜 F]
  [∀ [Cur], SeminormedAddCommGroup H] [∀ [Cur], NormedSpace 𝕜 H]
  {x x' : ℋ (E →L[𝕜] F)}

section
variable {y y' : ℋ E}

@[est 1001] theorem clm_apply_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x y) (x' y) (a * d) :=
  hx.dom.clm_apply hy

@[est 1001] theorem clm_apply_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x y) (x y') (c * b) :=
  (hx.clm_apply hy.dom).congr (Ev.all (_root_.map_sub ..))

@[est] theorem clm_apply (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x y) (x' y') (|c * b| ⊔ |a * d|) :=
  via (x y') (hy.clm_apply_right sx) (hx.clm_apply_left sy)

end

variable {y y' : ℋ (H →L[𝕜] E)}

@[est 1001] theorem clm_comp_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x.comp y) (x'.comp y) (a * d) :=
  hx.dom.clm_comp hy

@[est 1001] theorem clm_comp_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x.comp y) (x.comp y') (c * b) :=
  (hx.clm_comp hy.dom).congr (Ev.all (ContinuousLinearMap.comp_sub ..))

@[est] theorem clm_comp (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x.comp y) (x'.comp y') (|c * b| ⊔ |a * d|) :=
  via (x.comp y') (hy.clm_comp_right sx) (hx.clm_comp_left sy)

end Clm

section Complex
open scoped ComplexConjugate
variable {x y : ℋ ℂ}

@[est] theorem re (h : G.Delta x y a) : G.Delta x.re y.re a :=
  h.dom.mono_left (Ev.all (Complex.abs_re_le_norm (_ - _)))

@[est] theorem im (h : G.Delta x y a) : G.Delta x.im y.im a :=
  h.dom.mono_left (Ev.all (Complex.abs_im_le_norm (_ - _)))

@[est] theorem ofReal (h : G.Delta a b c) :
    G.Delta (Complex.ofReal a) (Complex.ofReal b) c :=
  h.dom.mono_left (Ev.all (by intro; dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real]))

@[est] theorem star [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], StarAddMonoid E]
    [∀ [Cur], NormedStarGroup E] {x y : ℋ E} (h : G.Delta x y a) :
    G.Delta (star x) (star y) a :=
  h.dom.mono_left (Ev.all (by intro; dsimp only; rw [← star_sub, norm_star]))

@[est] theorem conj_ (h : G.Delta x y a) :
    G.Delta (conj x) (conj y) a := h.star

end Complex

/-! ## Anchors and goals -/

section
variable [∀ [Cur], SeminormedAddCommGroup E] {K : Scale}

theorem diff (G : Gauge) (x y : ℋ E) :
    G.Delta x y ‖x - y‖ := Dom.self_norm

theorem zero (G : Gauge) (x : ℋ E) :
    G.Delta x 0 ‖x‖ :=
  Dom.self_norm.congr (Ev.all (sub_zero _).symm)

variable {x y : ℋ E}

theorem dom_iff (h : G.Delta x y a) (b : ℋ ℝ) (ha : G.Dom a b) :
    G.Dom x b ↔ G.Dom y b :=
  ⟨fun hx => ((h.symm.dom.trans ha).add hx).congr (Ev.all (sub_add_cancel ..)),
   fun hy => ((h.dom.trans ha).add hy).congr (Ev.all (sub_add_cancel ..))⟩

open Scale

theorem bd_iff (h : K.g.Delta x y a) (p : ℝ) (ha : K.Bd p a) :
    K.Bd p x ↔ K.Bd p y := by
  rw [bd_iff_dom, bd_iff_dom]
  exact h.dom_iff _ ha.dom

theorem negl_iff (h : K.g.Delta x y a) (ha : K.Negl a) :
    K.Negl x ↔ K.Negl y :=
  forall_congr' fun p => h.bd_iff p (ha p)

theorem modt_iff (h : K.g.Delta x y a) (ha : K.Modt a) :
    K.Modt x ↔ K.Modt y := by
  obtain ⟨p, hp⟩ := ha
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, (h.bd_iff _ (hp.mono (le_max_left _ _))).mp (hq.mono (le_max_right ..))⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, (h.bd_iff _ (hp.mono (le_max_left _ _))).mpr (hq.mono (le_max_right ..))⟩

theorem lo_iff (h : K.g.Delta x y a) (p : ℝ) (ha : ¬ K.Lo p a) :
    K.Lo p x ↔ K.Lo p y := by
  obtain ⟨q, hq, hqa⟩ := not_lo_iff.mp ha
  rw [← not_iff_not, not_lo_iff, not_lo_iff]
  constructor
  · rintro ⟨r, hr, hrx⟩
    exact ⟨_, max_lt hq hr,
      (h.bd_iff _ (hqa.mono (le_max_left ..))).mp (hrx.mono (le_max_right ..))⟩
  · rintro ⟨r, hr, hry⟩
    exact ⟨_, max_lt hq hr,
      (h.bd_iff _ (hqa.mono (le_max_left ..))).mpr (hry.mono (le_max_right ..))⟩

theorem mag_iff (h : K.g.Delta x y a) (p : ℝ) (ha : ¬ K.Lo p a) :
    K.Mag p x ↔ K.Mag p y :=
  and_congr (h.bd_iff p ((K.bd_or_lo p a).resolve_right ha)) (h.lo_iff p ha)

end
end Gauge.Delta

-- Use locally in a bdrew: request actual sizes ‖x‖ for Dom estimates
-- (no recursive Dom size search underneath Delta). Affects all est calls.

namespace ActualSize
attribute [scoped est 20000] Gauge.Dom.self_norm
end ActualSize
end

/-! ## Tactic `bdrew`

See `rewrite` below for the pipeline: given approximate rewrite rules, compute
anchors (the leaf rewrites, with tautological estimates); actually rewrite;
synthesize Delta; pay for the error by arithmetic, using the rules.
-/

meta section
namespace BdRewrite
open Lean Meta

/-- Pointwise replacement. -/
structure Change where
  lhs : Expr
  rhs : Expr

structure State where
  seen : Array Nat
  used : Array Bool
  cache : Std.HashMap ExprStructEq Expr := {}

-- Keyed matching as in Lean.Meta.kabstract, with one counter per rule; inputs
-- are fixed (intended usage with no metavariables; fresh MCtx depth in rewrite).

def rewriteHere? (cs : Array Change) (occs : Occurrences) (e : Expr) :
    StateRefT State MetaM (Option Expr) := do
  if e.hasLooseBVars then return none
  let key := e.toHeadIndex
  for c in cs, i in [:cs.size] do
    unless key == c.lhs.toHeadIndex && e.headNumArgs == c.lhs.headNumArgs do continue
    if ← isDefEq e c.lhs then
      let n := (← get).seen[i]! + 1
      let useIt := occs.contains n
      modify fun s => { s with seen := s.seen.set! i n, used := s.used.modify i (· || useIt) }
      if useIt then return some c.rhs
  return none

/-- Simultaneous, outermost-first, keyed rewrite. Cache for `.all` (no need
to count repeated occurrences then). -/
partial def visit (cs : Array Change) (occs : Occurrences) (e : Expr) :
    StateRefT State MetaM Expr := withIncRecDepth do
  if let some r := (← get).cache[(⟨e⟩ : ExprStructEq)]? then return r
  checkSystem "bdrew"
  let r ← match ← rewriteHere? cs occs e with
    | some r => pure r
    | none => e.traverseChildren (visit cs occs)
  if occs == .all then modify fun s => { s with cache := s.cache.insert ⟨e⟩ r }
  return r

def current {α : Type} (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl `i .instImplicit (mkConst ``Cur) k

/-- Act on pointwise terms. -/
def replace (x : Expr) (cs : Array Change) (occs : Occurrences) : MetaM Expr :=
  current fun i => do
    let b ← Core.betaReduce (mkApp x i)
    let cs ← cs.mapM fun c => do
      return { lhs := ← Core.betaReduce (mkApp c.lhs i), rhs := (mkApp c.rhs i).headBeta }
    let init := { seen := .replicate cs.size 0, used := .replicate cs.size false }
    let (r, s) ← withImplicit <| (visit cs occs b).run init
    for c in cs, used in s.used do
      unless used do throwError "bdrew: found no eligible occurrence of {c.lhs} in{indentExpr b}"
    check r
    mkLambdaFVars #[i] r

/-- An estimate goal, with lemma and arguments for assembling the congruence proof. -/
structure Target where
  g : Expr
  x : Expr
  /-- Generate predicate with subject replaced. -/
  replace : Expr → Expr
  lem : Name
  args : Array Expr := #[]

open Gauge.Delta in
def parse (p : Expr) : MetaM Target := do
  let e ← withReducible <| whnf p
  let sg := mkApp (mkConst ``Scale.g)
  match_expr e with
  | f@Gauge.Dom α n g x b => return ⟨g, x, (mkApp5 f α n g · b), ``dom_iff, #[b]⟩
  | f@Scale.Bd α n k b x => return ⟨sg k, x, mkApp5 f α n k b, ``bd_iff, #[b]⟩
  | f@Scale.Lo α n k b x => return ⟨sg k, x, mkApp5 f α n k b, ``lo_iff, #[b]⟩
  | f@Scale.Mag α n k b x => return ⟨sg k, x, mkApp5 f α n k b, ``mag_iff, #[b]⟩
  | f@Scale.Modt α n k x => return ⟨sg k, x, mkApp4 f α n k, ``modt_iff, #[]⟩
  | f@Scale.Negl α n k x => return ⟨sg k, x, mkApp4 f α n k, ``negl_iff, #[]⟩
  | _ => throwError "bdrew: expected Dom, Bd, Lo, Mag, Modt or Negl, got{indentExpr p}"

def parseSigned (p : Expr) : MetaM (Target × Bool) := do
  let mut e ← withReducible <| whnf p
  -- Also accept the Fine alias (output as ¬Lo).
  if e.isAppOf `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Fine then
    if let some u ← unfoldDefinition? e then
      e ← withReducible <| whnf u
  if let some u := e.not? then
    return (← parse (← Core.betaReduce u), true)
  else
    return (← parse e, false)

/-- Given a rule (bound on `u - v`), construct a proof at the actual error size.
In the subsequent arithmetic we supply the rule itself. -/
def anchor (g proof : Expr) (symm : Bool) : MetaM (Change × Expr) := do
  let (t, _) ← parseSigned (← instantiateMVars (← inferType proof))
  let pair? ← current fun i => do
    let e := (mkApp t.x i).headBeta.consumeMData
    unless e.isAppOfArity ``HSub.hSub 6 do return none
    let x ← mkLambdaFVars #[i] e.appFn!.appArg!
    let y ← mkLambdaFVars #[i] e.appArg!
    return some (x, y)
  let pf ← match pair? with
    | some (x, y) => mkAppM ``Gauge.Delta.diff #[g, x, y]
    | none => mkAppM ``Gauge.Delta.zero #[g, t.x]
  let pf ← if symm then mkAppM ``Gauge.Delta.symm #[pf] else pure pf
  let ty ← instantiateMVars (← inferType pf)
  return (⟨ty.getArg! 3, ty.getArg! 4⟩, pf)

/-- Estimate synthesis side condition: try assumption; otherwise dominance. -/
def discharge (g : MVarId) (facts : Array Expr) (cfg : Price.Config) : MetaM Unit :=
  g.withContext do
    if ← g.isAssignedOrDelayedAssigned then return
    let t ← instantiateMVars (← g.getType)
    unless ← pure (!t.hasExprMVar) <&&> isProp t do
      throwError "bdrew: est left stuck metavariable; see trace.VC.est{indentExpr t}"
    if (← observing? (Est.basic g)).isSome then return
    try
      let pf ← Dominance.prove t facts cfg
      unless ← g.checkedAssign pf do throwError "assignment failed"
    catch e =>
      throwError "bdrew: could not discharge est side condition{indentExpr t}\n{e.toMessageData}"

/-- Estimate the change at the root, synthesizing the error size.
Install anchors and explicit extras temporarily as hypotheses. -/
def estimate (g x y : Expr) (hyps facts : Array Expr) (cfg : Price.Config) : MetaM Expr := do
  let rel ← mkAppM ``Gauge.Delta #[g, x, y]
  withLocalDeclsD (hyps.map fun h => (`h, fun _ => inferType h)) fun xs => do
    let z ← mkFreshExprMVar (← inferType rel).bindingDomain!
    let e ← mkFreshExprMVar (mkApp rel z)
    let gs ← Est.run e.mvarId!
    for goal in gs do discharge goal facts cfg
    let pf ← instantiateMVars e
    if pf.hasExprMVar then
      throwError "bdrew: est did not fully determine error; see trace.VC.est\n{pf}"
    return mkAppN (← mkLambdaFVars xs pf) hyps

structure Config extends Price.Config where
  occs : Occurrences := .all

/-- Returns new proposition and proof old = new. -/
def rewrite (p : Expr) (rules : Array (Expr × Bool)) (extra : Array Expr)
    (cfg : Config) : MetaM (Expr × Expr) :=
  withNewMCtxDepth do
    let facts := extra ++ rules.map Prod.fst
    if p.hasExprMVar then throwError "bdrew: no expression metavariables allowed"
    let (t, neg) ← parseSigned p
    let anchors ← rules.mapM fun (pf, symm) => anchor t.g pf symm
    let y ← replace t.x (anchors.map Prod.fst) cfg.occs
    let d ← estimate t.g t.x y (extra ++ anchors.map Prod.snd) facts cfg.toConfig
    let lem ← mkAppM t.lem (#[d] ++ t.args)
    let ty ← instantiateMVars (← inferType lem)
    let side ← Core.betaReduce ty.bindingDomain!
    let step ←
      try
        Dominance.prove side facts cfg.toConfig
      catch e =>
        throwError "bdrew: cannot absorb rewrite error; need{indentExpr side}\n{e.toMessageData}"
    let iffPf := mkApp lem step
    let iffPf ← if neg then mkAppM ``not_congr #[iffPf] else pure iffPf
    let pf ← instantiateMVars (← mkAppM ``propext #[iffPf])
    let q := t.replace (← Core.betaReduce y)
    let q := if neg then mkApp (mkConst ``Not) q else q
    if pf.hasExprMVar || q.hasExprMVar then throwError "bdrew: expression metavariables in result"
    if ← hasAssignableMVar pf <||> hasAssignableMVar q then
      throwError "bdrew: fresh universe metavariables in result"
    unless ← isDefEq (← inferType pf) (← mkEq p q) do
      throwError "bdrew: noncanonical instances?"
    return (q, pf)

open Elab Tactic

declare_config_elab elabConfig Config

/-- Rewrite a Dom / Bd / Lo / Mag / Modt / Negl goal by approximate equations.

`bdrew [h1, ← h2]`, simultaneously rewrite (outermost first). Rules:
estimates on differences `x - y`. Absorbs resulting error (estimated with
`est`, compared with `dominance`). Also: if rule's subject isn't syntactically
a subtraction, treat as difference to zero.

Optional `bdrew [rules] only [facts] at hyp`. "only" affects hypotheses
for dominance, not est. Same requirement as dominance for canonical
operations/instances; no metavariables.
-/
scoped syntax &"bdrew" optConfig " [" Parser.Tactic.rwRule,+ "]"
    (ppSpace &"only")? (" [" term,* "]")? (" at " ident)? : tactic

def mkFact (s : Syntax) : TacticM Expr := do
  let pf ← instantiateMVars (← elabTerm s none)
  if pf.hasExprMVar then throwErrorAt s "bdrew: expression metavariables in{indentExpr pf}"
  return pf

elab_rules : tactic
  | `(tactic| bdrew $cfg:optConfig [$rules,*] $[only%$only_]? $[[$extra,*]]? $[at $hyp]?) =>
    withMainContext do
      let g ← getMainGoal
      let mut c ← elabConfig cfg
      if only_.isSome then c := { c with only := true }
      let rules ← rules.getElems.mapM fun r => do
        -- rwRule: optional ←, term
        return (← mkFact r.raw[1], !r.raw[0].isNone)
      let extra ← match extra with
        | some es => es.getElems.mapM fun e => mkFact e
        | none => pure #[]
      let f? ← hyp.mapM fun h => getFVarId h
      if g != (← getMainGoal) then throwError "bdrew: goal changed"
      let p ← match f? with
        | some f => f.getType
        | none => g.getType
      let (q, pf) ← rewrite (← instantiateMVars p) rules extra c
      if let some f := f? then
        replaceMainGoal [(← g.replaceLocalDecl f q pf).mvarId]
      else replaceMainGoal [← g.replaceTargetEq q pf]

end BdRewrite
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
