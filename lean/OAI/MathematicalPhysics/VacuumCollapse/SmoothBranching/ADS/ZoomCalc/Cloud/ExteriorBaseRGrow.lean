module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Cloud arithmetic

Two tactics on families of zoom scalars, i.e. in a "cloud". They take proofs as
hints; no automatic hypothesis search.

* `rgrow [h, k, ...]` for growth comparisons, ordering of scalars, etc.
  Extends `kgrow`, based on the price solver. As there, optionally
  `rgrow +compare [h, k, ...]`.
* `rlim [h, k, ...]` for calculations using limits. Compute limits by
  continuity and reason using these and order comparisons. Reduces to
  goals about real numbers, no LP solver.

```lean
open Ultra ADS ADS.ZoomCalc ADS.ZoomCalc.Cloud
variable [Overcast] (x y z : HK) (a b : ℝ)

example (h : x ≺ᶜ y) : y ≐ᶜ x+y := by rgrow [h]

example (h : x-K.real a ≺ᶜ 1) (k : Fell (x ≤ K.real b)) : a ≤ b := by rgrow [h,k]

example (u v : [Drop] → ℝ) : Fell (u ≤ v) → Fell (K.real u ≤ K.real v) := by
  rgrow []

example (hx : x ➝ᶜ a) (hy : y ➝ᶜ b) :
    K.sin (x+y)^2 ➝ᶜ Real.sin (a+b)^2 := by rlim [hx,hy]

example (hx : x ➝ᶜ a) (hy : y ➝ᶜ b) (h : Fell (x*y ≤ 1)) : b*a ≤ 1 := by
  rlim [hx,hy,h]
  rw [mul_comm]; exact id

example (hx : x ➝ᶜ a) (hy : y ➝ᶜ b) (h : Fell (x ≤ y)) :
    Fell (x < y+0.001) := by
  rlim [hx,hy,h]
  intro g
  exact g.trans_lt (lt_add_of_pos_right _ (by norm_num))

example (hx : x ➝ᶜ a) (h : Fell (1 ≤ x)) : Fell (1/x ≤ 2) := by
  rlim [hx,h]
  · intro g; exact (zero_lt_one.trans_le g).ne'
  · intro g
    exact (div_le_one_of_le₀ g (zero_le_one.trans g)).trans_lt one_lt_two

example (h : x ≲ᶜ 1) (k : Fell (x*x ≤ 1)) : Fell (x < 2) := by
  obtain ⟨a,hx⟩ := h.limit
  rlim [hx,k]
  intro g; nlinarith

example (h : x ➝ᶜ a) : x+x ➝ᶜ 2*a := by
  rlim [h]
  ring
```

## Conventions

Have `[Overcast]` in context, and `open ADS.ZoomCalc.Cloud`. Pay
attention to the typeclass caution in `Cloud`. We assume that inside
the drop binder all `K` terms use the zoom inferred from these two
instances.

Parsing is syntactic; use usual notation, exact types, conventional
instances, no metavariables. The parsers can unfold abbreviations
and `price_def` at the head of expressions; ensure definitions to
unfold are exposed when importing. Prefer consistent spellings
and avoid expensive definitional equalities and large numerals or
closed arithmetic. See also `KGrow`.

`K` operations for both tactics: numerals, decimals, natural
and integer cast, `K.real`, arithmetic, natural and integer powers,
min, max, abs, sqrt, real scalar multiplication, and π.

## `rgrow`

Language for hints and goals:

* `Fell` (see `Cloud`) of inequalities (or `=` / `≠`) on scalars
  (`K`) and on real/nat/int; and propositional combinations thereof.
  Real/nat/int comparisons outside `Fell` too.
* Cloud growth comparisons; also `x ➝ᶜ a` interpreted as
  `x-K.real a ≺ᶜ 1`.
* And propositional combinations.
* Operations above; also some simple bounds, e.g. `|K.sin x| ≤ 1`.
  Real arithmetic as in `eprice`, including between
  drop-dependent operands. Can also use slots (same across drops),
  e.g. in exponents.

Recall this is heuristic; it can fail on true goals. As with
`price`, it can help to give strategically useful comparisons or
split the arithmetic into multiple steps. Avoid too many hints or
case splits; the LP solver can get expensive, with runtime
sometimes sensitive to how one writes a goal.

Note this is for comparisons **on the cloud**; e.g. it doesn't
handle `Fell (Price ...)`.

## `rlim`

Process hints from left to right:

* Limit hint, `x ➝ᶜ a`: use as a base case in limit calculations.
  Prefer distinct hints about distinct atoms at the beginning of
  the list.
* Comparison hint: `Fell` of an inequality (or `=`) on `K`. Take
  the limit on both sides by recursively computing limits using
  continuity and previously given limits. The resulting comparison
  on real numbers will be available as a premise going forward.

Then:

* Limit goal: compute the limit (and leave an equality goal if it
  doesn't obviously match).
* `Fell` goal with inequality on `K`: reduce to the strict
  inequality on the limits (similarly `≠`), using the comparisons
  obtained as premises.
* Can also use to just get real premises, e.g. on goals already in
  real arithmetic (or on `False`).

Side conditions like nonvanishing (e.g. of the base in integer
powers) become extra goals, generated in the order encountered
(with comparisons already obtained as premises).

Operations: as above (with real/nat/int arguments drop-independent).
Adds `K.sin`, `K.cos`, `K.exp`, `K.log`, `K.smoothTransition`.
See also the API on limits in this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Ultra

/-! ## Real limits

A real number is the limit of a cloud scalar if they are infinitesimally
close. One can also work with representatives and ordinary limits; see
`lim_iff`.
-/

public section
variable [Overcast]

@[expose] def CLim (x : HK) (a : ℝ) := x - K.real a ≺ᶜ 1

scoped infix:50 " ➝ᶜ " => CLim

variable {x y : HK} {a b : ℝ}

theorem CBound.limit (h : x ≲ᶜ 1) : ∃ a, x ➝ᶜ a := exists_limit h

theorem lim_zero : x ➝ᶜ 0 ↔ x ≺ᶜ 1 := by simp [CLim]

theorem lim_iff {f : [Drop] → Hy ℝ} (h : Fell (Reads x f)) :
    x ➝ᶜ a ↔ Filter.Tendsto (fun i => @f i.1 i.2) (rain.curry uf) (nhds a) := by
  simp only [CLim, strict_one_iff, Metric.tendsto_nhds, Real.dist_eq]
  constructor
  · intro g c hc
    change Fell (Ev (|f-a| < c))
    exact (h.and (g c hc)).mono fun t => (t.1.sub (.real a)).abs.ev_lt (.real c) t.2
  · intro g c hc
    obtain ⟨r,hr,l⟩ := exists_between hc
    have e : Fell (Ev (|f-a| < r)) := g r hr
    exact (h.and e).mono fun t =>
      ((t.1.sub (.real a)).abs.le (.real r) (t.2.mono le_of_lt)).trans_lt (K.real_strictMono l)

namespace CLim

theorem change (h : x ➝ᶜ a) (e : a = b) : x ➝ᶜ b := e ▸ h

theorem congr (h : x ➝ᶜ a) (e : Fell (x = y)) : y ➝ᶜ a :=
  strict_one_iff.mpr fun c hc => (e.and (strict_one_iff.mp h c hc)).mono
    fun ⟨i,j⟩ => lt_of_eq_of_lt (congrArg (fun v => |v-K.real a|) i.symm) j

theorem real (a : ℝ) : K.real a ➝ᶜ a :=
  (lim_iff (.of_forall (.real a))).mpr tendsto_const_nhds

theorem pi : K.pi ➝ᶜ Real.pi := real _

theorem zero : 0 ➝ᶜ 0 := by simpa using real 0
theorem one : 1 ➝ᶜ 1 := by simpa using real 1
theorem nat (n : ℕ) : (fun [Drop] => (n:K)) ➝ᶜ n := by simpa using real n
theorem int (n : ℤ) : (fun [Drop] => (n:K)) ➝ᶜ n := by simpa using real n

open OfScientific in
theorem scientific (m : ℕ) (s : Bool) (e : ℕ) :
    ofScientific m s e ➝ᶜ ofScientific m s e := by
  have t := real (ofScientific m s e : ℚ)
  simp only [map_ratCast] at t
  simpa only [Rat.cast_ofScientific] using t

variable (h : x ➝ᶜ a) (g : y ➝ᶜ b)
include h

theorem fell_lt_real (l : a < b) : Fell (x < K.real b) :=
  (strict_one_iff.mp h (b-a) (sub_pos.mpr l)).mono fun e =>
    sub_lt_sub_iff_right (K.real a) |>.mp
      ((le_abs_self _).trans_lt (e.trans_eq (map_sub K.real b a)))

theorem fell_real_lt (l : b < a) : Fell (K.real b < x) :=
  (strict_one_iff.mp h (a-b) (sub_pos.mpr l)).mono fun e =>
    sub_lt_sub_iff_left (K.real a) |>.mp
      ((abs_sub_lt_iff.mp e).2.trans_eq (map_sub K.real a b))

section
include g

theorem fell_lt (l : a < b) : Fell (x < y) :=
  let ⟨_,p,q⟩ := exists_between l
  ((h.fell_lt_real p).and (g.fell_real_lt q)).mono fun e => e.1.trans e.2

theorem le (k : Fell (x ≤ y)) : a ≤ b :=
  le_of_not_gt (fun l => let ⟨_,s,t⟩ := (k.and (g.fell_lt h l)).exists; t.not_ge s)

theorem le_of_lt (k : Fell (x < y)) : a ≤ b := h.le g (k.mono _root_.le_of_lt)

theorem eq (k : Fell (x = y)) : a = b :=
  le_antisymm (h.le g (k.mono le_of_eq)) (g.le h (k.mono ge_of_eq))

theorem fell_ne (n : a ≠ b) : Fell (x ≠ y) := fell_not.mpr fun k => n (h.eq g k)

theorem fell_le (l : a < b) : Fell (x ≤ y) := (h.fell_lt g l).mono _root_.le_of_lt

end

theorem fell_ne_zero (n : a ≠ 0) : Fell (x ≠ 0) := h.fell_ne zero n

theorem uniq (k : x ➝ᶜ b) : a = b := h.eq k (.of_forall rfl)

theorem bound : x ≲ᶜ 1 := by
  obtain ⟨r,l⟩ := exists_gt |a|
  obtain ⟨p,q⟩ := abs_lt.mp l
  refine bound_one_iff.mpr ⟨r,(abs_nonneg _).trans_lt l,?_⟩
  have e := h.fell_real_lt p
  simp only [map_neg] at e
  exact (e.and (h.fell_lt_real q)).mono fun s => (abs_lt.mpr s).le

private theorem raw :
    Filter.Tendsto (fun i => letI : Drop := i.1; @rep K ℝ _ x i.2) (rain.curry uf) (nhds a) :=
  (lim_iff (.of_forall (.rep x))).mp h

theorem neg : -x ➝ᶜ -a :=
  (lim_iff (.of_forall (Reads.rep x).neg)).mpr h.raw.neg

theorem abs : |x| ➝ᶜ |a| :=
  (lim_iff (.of_forall (Reads.rep x).abs)).mpr h.raw.abs

theorem sin : K.sin x ➝ᶜ Real.sin a :=
  (lim_iff (.of_forall (Reads.rep x).sin)).mpr ((Real.continuous_sin.tendsto a).comp h.raw)

theorem cos : K.cos x ➝ᶜ Real.cos a :=
  (lim_iff (.of_forall (Reads.rep x).cos)).mpr ((Real.continuous_cos.tendsto a).comp h.raw)

theorem sqrt : K.sqrt x ➝ᶜ Real.sqrt a :=
  (lim_iff (.of_forall (Reads.rep x).sqrt)).mpr h.raw.sqrt

theorem pow (n : ℕ) : x^n ➝ᶜ a^n :=
  (lim_iff (.of_forall ((Reads.rep x).pow n))).mpr (h.raw.pow n)

theorem inv (n : a ≠ 0) : x⁻¹ ➝ᶜ a⁻¹ :=
  (lim_iff ((h.fell_ne_zero n).mono (Reads.rep x).inv)).mpr (h.raw.inv₀ n)

theorem log (n : a ≠ 0) : K.log x ➝ᶜ Real.log a :=
  (lim_iff ((h.fell_ne_zero n).mono (Reads.rep x).log)).mpr (h.raw.log n)

theorem smooth : K.smoothTransition x ➝ᶜ Real.smoothTransition a :=
  (lim_iff (.of_forall (Reads.rep x).smoothTransition)).mpr
    ((Real.smoothTransition.continuous.tendsto a).comp h.raw)

theorem expOK : Fell (ExpOK x) :=
  let ⟨b,e⟩ := exists_gt a
  (h.fell_lt_real e).mono fun i => (ExpOK.real b).of_le i.le

theorem exp : K.exp x ➝ᶜ Real.exp a :=
  (lim_iff (h.expOK.mono (Reads.rep x).exp)).mpr ((Real.continuous_exp.tendsto a).comp h.raw)

theorem zpow (i : ℤ) (n : a ≠ 0) : x^i ➝ᶜ a^i := by
  cases i with
  | ofNat k => simpa using h.pow k
  | negSucc k => simpa [zpow_negSucc] using (h.pow (k+1)).inv (pow_ne_zero _ n)

section
include g

theorem add : x+y ➝ᶜ a+b :=
  (lim_iff (.of_forall ((Reads.rep x).add (.rep y)))).mpr (h.raw.add g.raw)

theorem sub : x-y ➝ᶜ a-b :=
  (lim_iff (.of_forall ((Reads.rep x).sub (.rep y)))).mpr (h.raw.sub g.raw)

theorem mul : x*y ➝ᶜ a*b :=
  (lim_iff (.of_forall ((Reads.rep x).mul (.rep y)))).mpr (h.raw.mul g.raw)

theorem max : max x y ➝ᶜ max a b :=
  (lim_iff (.of_forall ((Reads.rep x).max (.rep y)))).mpr (h.raw.max g.raw)

theorem min : min x y ➝ᶜ min a b :=
  (lim_iff (.of_forall ((Reads.rep x).min (.rep y)))).mpr (h.raw.min g.raw)

theorem div (n : b ≠ 0) : x/y ➝ᶜ a/b := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv n)

end

theorem smul (b : ℝ) : b • x ➝ᶜ b*a := (real b).mul h

end CLim

end
end

namespace RGrow
open Ultra

public section

/-! ## Compressing clouds to a single ultrapower

Each drop (the outer index) has its own zoom, whose field `K`
embeds into an ultrapower of the reals (the inner index). One wants
to diagonalize and see the field operations and order/growth in the
cloud computed by sequences of reals.

We can do this even without simultaneously representing the entire cloud.
We use a filter on diagonals. For any one predicate on pairs of indices, on
typical diagonals its eventual truth along the diagonal agrees with
the ultrafilter-product truth. Moreover the filter is countably complete,
so typical diagonals can also detect growth comparisons.
-/

abbrev Sheet := Drop → UIdx

@[expose] def Soon (p : Sheet → Prop) : Prop :=
  ∃ g : Drop → UIdx → Prop, (∀ i, Ev (fun [j : UIdx] => g i j)) ∧
    ∀ d, Fell (fun [i : Drop] => g i (d i)) → p d

section
variable {p q : Sheet → Prop}

private theorem Soon.pure (h : ∀ d, p d) : Soon p :=
  ⟨fun _ _ => True, fun _ => .of_forall trivial, fun d _ => h d⟩

private theorem Soon.map (h : Soon p) (f : ∀ d, p d → q d) : Soon q :=
  let ⟨g,e,k⟩ := h
  ⟨g,e,fun d l => f d (k d l)⟩

private theorem Soon.and (h : Soon p) (h' : Soon q) : Soon (fun d => p d ∧ q d) :=
  let ⟨g,e,k⟩ := h
  let ⟨g',e',k'⟩ := h'
  ⟨fun i j => g i j ∧ g' i j, fun i => (e i).and (e' i),
    fun d l => ⟨k d l.left, k' d l.right⟩⟩

private theorem Soon.exists (h : Soon p) : ∃ d, p d := by
  obtain ⟨g,e,k⟩ := h
  choose d hd using fun i => (e i).exists_point
  exact ⟨d,k d (.of_forall (hd _))⟩

private theorem all_nat {p : ℕ → Sheet → Prop} (h : ∀ n, Soon (p n)) :
    Soon (fun d => ∀ n, p n d) := by
  choose g e k using h
  refine ⟨fun i j => ∀ n ≤ @UIdx.index i.val, g n i j, fun i => ?_, fun d l n => ?_⟩
  · exact Filter.eventually_all_finite (Set.finite_Iic _)
      |>.mpr (fun n _ => e n i)
  · exact k n d ((l.and (index n)).mono fun s => s.1 n s.2)

private theorem diagonal (p : [Drop] → [UIdx] → Prop) : Soon (fun d =>
    Fell (Ev p) ↔ Fell (fun [i : Drop] => @p i (d i))) := by
  refine ⟨fun i j => Ev (@p i) ↔ @p i j, fun i => ?_, fun d l => fell_iff.mp l⟩
  by_cases h : Ev (@p i)
  · exact h.mono fun a => iff_of_true h a
  · exact (ev_not.mpr h).mono fun a => iff_of_false h a

end

/-! ## Propositional translation -/

@[expose] def As (p : Prop) (x : Sheet → Prop) := Soon (fun d => p ↔ x d)

theorem done (p : Prop) (x : Sheet → Prop) (h : As p x) (k : ∀ d, x d) : p :=
  let ⟨d,e⟩ := Soon.exists h; e.mpr (k d)

theorem cut (p q : Prop) (x y : Sheet → Prop) (h : As p x) (k : As q y)
    (a : p) : As q (fun d => x d → y d) :=
  (Soon.and h k).map fun _ ⟨i,j⟩ => ⟨fun b _ => j.mp b, fun f => j.mpr (f (i.mp a))⟩

theorem stay (p : Prop) : As p (fun _ => p) := Soon.pure fun _ => Iff.rfl

theorem fellRaw (p : [Drop] → Prop) :
    As (Fell p) (fun _ => Ev (fun [i : UIdx] => @p ⟨i⟩)) := stay _

theorem rewriteAs (p q : Prop) (e : p ↔ q) (y : Sheet → Prop) (k : As q y) : As p y :=
  Soon.map k fun _ h => e.trans h

theorem unary (f : Prop → Prop) (p : Prop) (x : Sheet → Prop) (h : As p x) :
    As (f p) (fun d => f (x d)) :=
  Soon.map h fun _ e => by rw [e]

theorem binary (f : Prop → Prop → Prop) (p q : Prop) (x y : Sheet → Prop)
    (h : As p x) (k : As q y) : As (f p q) (fun d => f (x d) (y d)) :=
  (Soon.and h k).map fun _ ⟨i,j⟩ => by rw [i,j]

/-! ## Translating comparisons -/

abbrev Raw := [Drop] → Hy ℝ

abbrev diag (x : Raw) (d : Sheet) : Hy ℝ :=
  fun [i : UIdx] => @x ⟨i⟩ (d ⟨i⟩)

private theorem inside {p : [Drop] → Prop} (q : [Drop] → [UIdx] → Prop)
    (e : ∀ [Drop], p ↔ Ev q) :
    As (Fell p) (fun d => Ev (fun [i : UIdx] => @q ⟨i⟩ (d ⟨i⟩))) :=
  rewriteAs _ _ (fell_iff.mp (.of_forall e)) _ (diagonal q)

private theorem count_some {p : ℝ → Prop} (m : Monotone p) :
    (∃ c : ℝ, 0 < c ∧ p c) ↔ ∃ n : ℕ, p (n+1) := by
  constructor
  · rintro ⟨c,_,h⟩
    obtain ⟨n,e⟩ := exists_nat_gt c
    exact ⟨n,m (e.trans (lt_add_one _)).le h⟩
  · rintro ⟨n,h⟩
    exact ⟨_, by positivity, h⟩

private theorem count_all {p : ℝ → Prop} (m : Monotone p) :
    (∀ c : ℝ, 0 < c → p c) ↔ ∀ n : ℕ, p (1/(n+1)) := by
  refine ⟨fun h n => h _ (by positivity), fun h c hc => ?_⟩
  obtain ⟨n,e⟩ := exists_nat_one_div_lt hc
  exact m e.le (h n)

private theorem rawMono (x y : Hy ℝ) :
    Monotone (fun c : ℝ => Ev (|x| ≤ c * |y|)) :=
  fun _ _ e h => h.mono fun a =>
    a.trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))

section
variable [Overcast] (a b : HK) (x y : Raw)
  (h : ∀ [Drop], KGrow.View a x) (k : ∀ [Drop], KGrow.View b y)

private theorem srcMono :
    Monotone (fun c : ℝ => Fell (|a| ≤ K.real c * |b|)) :=
  fun _ _ e h => h.mono fun t => t.trans
    (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone e) (abs_nonneg _))

include h k

theorem eq : As (Fell (a = b)) (fun d => Ev (diag x d = diag y d)) :=
  inside (x = y) (KGrow.eq _ _ _ _ h k)

theorem le : As (Fell (a ≤ b)) (fun d => Ev (diag x d ≤ diag y d)) :=
  inside (x ≤ y) (KGrow.le _ _ _ _ h k)

theorem lt : As (Fell (a < b)) (fun d => Ev (diag x d < diag y d)) :=
  inside (x < y) (KGrow.lt _ _ _ _ h k)

private theorem cmp (c : ℝ) :
    As (Fell (|a| ≤ K.real c * |b|)) (fun d => Ev (|diag x d| ≤ c * |diag y d|)) :=
  le |a| (K.real c * |b|) |x| (c * |y|)
    (KGrow.mag _ _ h)
    (KGrow.mul _ _ _ _ (KGrow.real c) (KGrow.mag _ _ k))

theorem bound :
    As (a ≲ᶜ b) (fun d => diag x d ≲ diag y d) :=
  Soon.map (all_nat (fun n => cmp a b x y h k (n+1))) fun _ e =>
    (count_some (srcMono a b)).trans ((exists_congr e).trans
      (count_some (rawMono ..)).symm)

theorem same :
    As (a ≐ᶜ b) (fun d => diag x d ≐ diag y d) :=
  binary And _ _ _ _ (bound a b x y h k) (bound b a y x k h)

theorem strict :
    As (a ≺ᶜ b) (fun d => diag x d ≺ diag y d) :=
  unary Not _ _ (bound b a y x k h)

theorem little :
    As (a ≺ᶜ₀ b) (fun d => diag x d ≺₀ diag y d) :=
  Soon.map (all_nat (fun n => cmp a b x y h k (1/(n+1)))) fun _ e =>
    (count_all (srcMono a b)).trans ((forall_congr' e).trans
      (count_all (rawMono ..)).symm)

end

end

/-! ## Parser -/

meta section

open Lean Meta Ultra.Grow Ultra.Auction

structure Decoded where
  target : Expr
  proof : Expr

structure Context where
  sky : Expr
  drop : Expr
  zoom : Expr

abbrev ParseM := ReaderT Context Build.M

def lam (type b : Expr) := mkLambda `x .default type b

def imp : Expr :=
  let p := mkSort .zero
  lam p <| lam p <| mkForall `h .default (.bvar 1) (.bvar 1)

def wrap (e : Expr) : ParseM Expr := do
  return mkLambda `i .instImplicit (mkConst ``Drop) (e.abstract #[(← read).drop])

partial def head (e : Expr) : ParseM Expr := withIncRecDepth do
  let e := Build.head e
  if let some y ← Build.reduce? e then head y else return e

def expect (x y : Expr) : ParseM Unit := do
  unless ← withNewMCtxDepth (fitsDefEq x y) do throwError "cloud tactic mismatch {x} vs {y}"

def usingLemma (n : Name) (args : Array Expr) : ParseM Expr := do
  let mut ty := (← getConstInfo n).type
  for i in [:args.size] do
    expect (ty.bindingDomain!.instantiateRevRange 0 i args) (← inferType args[i]!)
    ty := ty.bindingBody!
  return call n args

/-- Run the preprocessing in the context of a drop for parsing families.
Close up any returned expressions wrt. that local variable. -/
def run {α : Type} (m : ParseM α) : MetaM α := do
  let s ← synthInstance (mkConst ``Overcast)
  withLocalDeclD `i (mkConst ``Drop) fun i => do
    let z := call ``Overcast.zoom #[s,i]
    let (a,_) ← (m ⟨s,i,z⟩).run { settings := Ext.menuPriceOptions.toSettings }
    return a

def isK (a : Expr) : Bool := a.isAppOfArity ``K 1

structure Operation where
  /-- Real description for exact comparisons; recursively
  decode operands to `KGrow.View`, then apply this lemma. -/
  exactRule : Name
  /-- For standard-part computations instead. -/
  limitRule : Name
  operands : Array Expr
  more : Array Expr

def operation (a : Expr) : ParseM (Option Operation) := do
  let mk n m args := some (⟨n,m,#[],args⟩ : Operation)
  let unary n m x args := some (⟨n,m,#[x],args⟩ : Operation)
  let binary n m x y := some (⟨n,m,#[x,y],#[]⟩ : Operation)
  match_expr (meta := false) a with
  | K.pi _ =>
    return mk ``KGrow.pi ``CLim.pi #[]
  | DFunLike.coe _ _ _ _ f x =>
    if (← head f).isAppOfArity ``K.real 1 then return mk ``KGrow.real ``CLim.real #[x]
  | OfNat.ofNat _ n _ =>
    if let some k := n.rawNatLit? then
      if k == 0 then return mk ``KGrow.zero ``CLim.zero #[]
      if k == 1 then return mk ``KGrow.one ``CLim.one #[]
      return mk ``KGrow.nat ``CLim.nat #[n]
  | Nat.cast _ _ n => return mk ``KGrow.nat ``CLim.nat #[n]
  | Int.cast _ _ n => return mk ``KGrow.int ``CLim.int #[n]
  | OfScientific.ofScientific _ _ m s e => return mk ``KGrow.scientific ``CLim.scientific #[m,s,e]
  | HAdd.hAdd α β _ _ x y =>
    if isK α && isK β then return binary ``KGrow.add ``CLim.add x y
  | HSub.hSub α β _ _ x y =>
    if isK α && isK β then return binary ``KGrow.sub ``CLim.sub x y
  | HMul.hMul α β _ _ x y =>
    if isK α && isK β then return binary ``KGrow.mul ``CLim.mul x y
  | HDiv.hDiv α β _ _ x y =>
    if isK α && isK β then return binary ``KGrow.div ``CLim.div x y
  | Neg.neg _ _ x => return unary ``KGrow.neg ``CLim.neg x #[]
  | Inv.inv _ _ x => return unary ``KGrow.inv ``CLim.inv x #[]
  | Max.max _ _ x y => return binary ``KGrow.maxV ``CLim.max x y
  | Min.min _ _ x y => return binary ``KGrow.minV ``CLim.min x y
  | HPow.hPow α β _ _ x y =>
    if isK α then
      if β.isConstOf ``Nat then return unary ``KGrow.pow ``CLim.pow x #[y]
      if β.isConstOf ``Int then return unary ``KGrow.zpow ``CLim.zpow x #[y]
  | HSMul.hSMul α β _ _ x y =>
    if isK β then
      if isK α then return binary ``KGrow.mul ``CLim.mul x y
      if α.isConstOf ``Real then return unary ``KGrow.smul ``CLim.smul y #[x]
  | _root_.abs _ _ _ x => return unary ``KGrow.mag ``CLim.abs x #[]
  | K.sqrt _ x => return unary ``KGrow.root ``CLim.sqrt x #[]
  | _ => pure ()
  return none

/-! ### Arithmetic solver -/

structure Info where
  views : PersistentHashMap Expr Decoded := {}
  translations : PersistentHashMap Expr Decoded := {}
  extra : Array Expr := #[]

abbrev M := StateRefT Info ParseM

/-- Extra facts for the price solver. -/
def suggest (n : Name) (args : Array Expr) : M Unit := do
  let e ← usingLemma n args
  let h := call ``Fell.of_forall #[← wrap (← inferType e), ← wrap e]
  modify fun s => { s with extra := s.extra.push h }

/-- Parse a K expression in a drop, getting `KGrow.View`. -/
partial def view (a : Expr) : M Decoded := withIncRecDepth do
  let a ← head a
  if let some v := (← get).views.find? a then return v
  checkSystem "rgrow"
  let z := (← read).zoom
  expect (← inferType a) (call ``K #[z])
  let p ← process z a
  let t ← inferType p
  expect a (t.getArg! 1)
  let v : Decoded := ⟨t.appArg!,p⟩
  modify fun s => { s with views := s.views.insert a v }
  return v
where
  process (z a : Expr) : M Expr := do
    let mk (n : Name) (args : Array Expr) := usingLemma n (#[z] ++ args)
    if let some op ← operation a then
      if op.exactRule == ``KGrow.pi then
        suggest ``Real.pi_pos #[]
        suggest ``Real.two_le_pi #[]
        suggest ``Real.pi_le_four #[]
      let vs ← op.operands.mapM view
      return ← mk op.exactRule (op.operands ++ vs.map (·.target) ++ op.more ++ vs.map (·.proof))
    match_expr (meta := false) a with
    | K.sin _ x => suggest ``K.abs_sin_le_one #[z,x]
    | K.cos _ x => suggest ``K.abs_cos_le_one #[z,x]
    | K.floor _ x => suggest ``KGrow.floor #[z,x]
    | _ => pure ()
    mk ``KGrow.leaf #[a]

def cmpK (n : Name) (a b : Expr) : M Expr := do
  let v ← view a
  let w ← view b
  return call n #[(← read).sky, ← wrap a, ← wrap b, ← wrap v.target, ← wrap w.target,
                  ← wrap v.proof, ← wrap w.proof]

/-- Translate a proposition, proving an equivalence on typical diagonals. -/
partial def translate (p : Expr) : M Decoded := withIncRecDepth do
  let p ← head p
  if let some v := (← get).translations.find? p then return v
  checkSystem "rgrow propositions"
  let e ← process p
  let t ← inferType e
  expect p (t.getArg! 0)
  let v : Decoded := ⟨t.appArg!,e⟩
  modify fun s => { s with translations := s.translations.insert p v }
  return v
where
  process (p : Expr) : M Expr := do
    let i := (← read).drop
    let growth (n : Name) (x y : Expr) := cmpK n (mkApp x i) (mkApp y i)
    let bin (f x y : Expr) : M Expr := do
      let v ← translate x
      let w ← translate y
      return call ``binary #[f,x,y,v.target,w.target,v.proof,w.proof]
    match_expr (meta := false) p with
    | Fell q => fell (← head (mkApp q i))
    | Not x =>
      let v ← translate x
      return call ``unary #[mkConst ``Not,x,v.target,v.proof]
    | And x y => bin (mkConst ``And) x y
    | Or x y => bin (mkConst ``Or) x y
    | Iff x y => bin (mkConst ``Iff) x y
    | CLim _ _ _ =>
      let some q ← delta? p | throwError "rgrow: unable to unfold CLim"
      return (← translate q).proof
    | CBound _ x y => growth ``bound x y
    | CSame _ x y => growth ``same x y
    | CStrict _ x y => growth ``strict x y
    | CLittle _ x y => growth ``little x y
    | _ =>
      if ← Build.isArrow p then bin imp p.bindingDomain! p.bindingBody!
      else return call ``stay #[p]

  fell (p : Expr) : M Expr := do
    let via (n : Name) (args : Array Expr) : M Expr := do
      let e := call n (← args.mapM fun a => wrap a)
      let t ← inferType e
      let v ← translate t.appArg!
      return call ``rewriteAs #[(t.getArg! 0),t.appArg!,e,v.target,v.proof]
    let fallback : M Expr := do return call ``fellRaw #[← wrap p]
    let order (n : Name) (α x y : Expr) : M Expr := do
      if isK (← head α) then cmpK n x y else fallback
    match_expr (meta := false) p with
    | Not x => via ``fell_not #[x]
    | And x y => via ``fell_and #[x,y]
    | Or x y => via ``fell_or #[x,y]
    | Iff x y => via ``fell_iff #[x,y]
    | Ne _ x y => via ``fell_not #[← mkEq x y]
    | Eq α x y => order ``eq α x y
    | LE.le α _ x y => order ``le α x y
    | GE.ge α _ x y => order ``le α y x
    | LT.lt α _ x y => order ``lt α x y
    | GT.gt α _ x y => order ``lt α y x
    | _ =>
      if ← Build.isArrow p then via ``fell_imp #[p.bindingDomain!,p.bindingBody!]
      else fallback

def hint (p : Expr) (v : Decoded) (h : Expr) : M Decoded := do
  let h ← instantiateMVars h
  let q ← instantiateMVars (← inferType h)
  unless ← isProp q do throwError "rgrow: expected proof, not {h}"
  let w ← translate q
  let e := call ``cut #[q,p,w.target,v.target,w.proof,v.proof,h]
  return ⟨(← inferType e).appArg!, e⟩

def start (p : Expr) (hs : Array Expr) : M Decoded := do
  let mut v ← translate p
  for h in hs do v ← hint p v h
  let mut i := 0
  repeat
    let some h := (← get).extra[i]? | break
    checkSystem "rgrow hints"
    if i > 1000 then throwError "rgrow: too many hints"
    v ← hint p v h
    i := i+1
  return v

public def prove (p : Expr) (hs : Array Expr) (compare := false) : MetaM Expr := do
  let p ← instantiateMVars p
  unless ← isProp p do throwError "rgrow: expected proposition"
  withNewMCtxDepth do
    let (v,_) ← run ((start p hs).run {})
    withLocalDeclD `d (mkConst ``Sheet) fun d => do
      let h ← KGrow.prove (mkApp v.target d) #[] false compare
      return call ``done #[p,v.target,v.proof, ← mkLambdaFVars #[d] h]

/-! ### Standard parts -/

namespace Limits

/-- Replay hint list from left to right, adding each resulting
comparison of limits as an available fact. `known` is a syntactic
cache of computed limits, including hints (`leaves`). The keys
are expressions at the local index. -/
structure Info where
  goal : MVarId
  leaves : Array (Expr × Decoded) := #[]
  known : PersistentHashMap Expr Decoded := {}
  facts : Array Expr := #[]
  asked : PersistentHashMap Expr Expr := {}
  goals : Array MVarId := #[]

abbrev M := StateRefT Info ParseM

def closed (e : Expr) : M Unit := do
  if e.containsFVar (← read).drop.fvarId! then
    throwError "rlim: term depends on drop: {e}"

/-- Obligation: such as a domain condition, or final inequality on
the limits computed. Package as a new goal with the available facts
as premises. -/
def ask (p : Expr) : M Expr := do
  let s ← get
  if let some e := s.asked.find? p then return e
  let ty ← mkArrowN (← s.facts.mapM fun f => inferType f) p
  closed ty
  let g ← s.goal.withContext (mkFreshExprSyntheticOpaqueMVar ty)
  let e := mkAppN g s.facts
  modify fun t => { t with asked := t.asked.insert p e, goals := t.goals.push g.mvarId! }
  return e

def addFact (e : Expr) : M Unit := modify fun s => { s with facts := s.facts.push e }

def fill (f : Expr) : M Expr := do
  let t ← inferType f
  if t.isForall then return mkApp f (← ask t.bindingDomain!)
  else return f

def same (x y : Expr) : M Bool :=
  withImplicit (withNewMCtxDepth (fitsDefEq x y))

def lookup (a : Expr) : M (Option Decoded) := do
  if let some v := (← get).known.find? a then return some v
  for (b,v) in (← get).leaves do
    if ← same a b then return some v
  return none

def args (xs : Array Expr) (vs : Array Decoded) : M (Array Expr) := do
  let xs' ← xs.mapM fun x => do wrap (← head x)
  return #[(← read).sky] ++ xs' ++ vs.map (·.target) ++ vs.map (·.proof)

/-- Given a K-valued expression in drop context, return its limit
and a proof using the hints and continuity rules. -/
partial def evaluate (a : Expr) : M Decoded := withIncRecDepth do
  let a ← head a
  expect (← inferType a) (call ``K #[(← read).zoom])
  if let some v ← lookup a then return v
  checkSystem "rlim"
  let e ← process a
  let t ← inferType e
  expect (← wrap a) (t.getArg! 1)
  -- Use the usual notation (rather than Nat.cast) for the
  -- corresponding real numerals.
  let mut x := t.appArg!
  if a.isAppOfArity ``OfNat.ofNat 3 then
    if let some k := (a.getArg! 1).rawNatLit? then
      if k > 1 then
        let n ← mkNumeral (mkConst ``Real) k
        closed n
        if ← same x n then x := n
  let v : Decoded := ⟨x,e⟩
  modify fun s => { s with known := s.known.insert a v }
  return v
where
  process (a : Expr) : M Expr := do
    let via (n : Name) (xs more : Array Expr) : M Expr := do
      let more ← more.mapM fun x => do
        let x := Build.head x
        closed x
        return x
      let vs ← xs.mapM evaluate
      fill (← usingLemma n ((← args xs vs) ++ more))
    if let some op ← operation a then
      via op.limitRule op.operands op.more
    else
      match_expr (meta := false) a with
      | K.sin _ x => via ``CLim.sin #[x] #[]
      | K.cos _ x => via ``CLim.cos #[x] #[]
      | K.exp _ x => via ``CLim.exp #[x] #[]
      | K.log _ x => via ``CLim.log #[x] #[]
      | K.smoothTransition _ x => via ``CLim.smooth #[x] #[]
      | _ => throwError "rlim: don't know limit of {a}"

def leaf (a b h : Expr) : M Unit := do
  let a ← head (mkApp a (← read).drop)
  let x ← wrap a
  let s := (← read).sky
  expect (← usingLemma ``CLim #[s,x,b]) (← inferType h)
  if let some v ← lookup a then
    addFact (call ``CLim.uniq #[s,x,v.target,b,v.proof,h])
  else
    let v : Decoded := ⟨b,h⟩
    modify fun t => { t with leaves := t.leaves.push (a,v), known := t.known.insert a v }

/-- Lemma application for comparing limits of both sides, either
to prove an eventual comparison or to use one. -/
def comparison (goal : Bool) (p : Expr) : M Expr := do
  let p ← head (mkApp p (← read).drop)
  let via (n : Name) (x y : Expr) : M Expr := do
    usingLemma n (← args #[x,y] #[← evaluate x, ← evaluate y])
  let le := if goal then ``CLim.fell_le else ``CLim.le
  let lt := if goal then ``CLim.fell_lt else ``CLim.le_of_lt
  match_expr (meta := false) p with
  | LE.le _ _ x y => return ← via le x y
  | GE.ge _ _ x y => return ← via le y x
  | LT.lt _ _ x y => return ← via lt x y
  | GT.gt _ _ x y => return ← via lt y x
  | Eq _ x y => if !goal then return ← via ``CLim.eq x y
  | Ne _ x y => if goal then return ← via ``CLim.fell_ne x y
  | _ => pure ()
  throwError "rlim: unsupported comparison {p}"

def giveHint (h : Expr) : M Unit := do
  let h ← instantiateMVars h
  let p ← instantiateMVars (← inferType h)
  if h.hasMVar || p.hasMVar then throwError "rlim: hint has metavariables"
  match_expr (meta := false) ← head p with
  | CLim _ a b => leaf a b h
  | Fell q =>
    let e ← comparison false q
    expect p (← inferType e).bindingDomain!
    addFact (mkApp e h)
  | _ => throwError "rlim: expected limit or eventual comparison, not {p}"

def useLimits (p : Expr) : M Expr := do
  match_expr (meta := false) ← head p with
  | CLim _ x b =>
    let v ← evaluate (mkApp x (← read).drop)
    if ← same v.target b then return v.proof
    fill (← usingLemma ``CLim.change #[(← read).sky,x,v.target,b,v.proof])
  | Fell q => fill (← comparison true q)
  | _ =>
    if (← get).facts.isEmpty then throwError "rlim: not a limit goal; no new facts"
    ask p

def start (p : Expr) (hs : Array Expr) : M Expr := do
  for h in hs do giveHint h
  let e ← useLimits p
  closed e
  expect p (← inferType e)
  return e

def solve (goal : MVarId) (hs : Array Expr) : MetaM (List MVarId) := goal.withContext do
  let p ← instantiateMVars (← goal.getType)
  unless !p.hasMVar && (← isProp p) do throwError "rlim: expected proposition without metavariables"
  let (e,s) ← run ((start p hs).run {goal})
  goal.checkNotAssigned `rlim
  unless ← goal.checkedAssign e do throwError "rlim: assignment failed"
  return s.goals.toList

end Limits

open Lean.Elab Lean.Elab.Tactic

public section

/-- Arithmetic in clouds. See module `RGrow`. -/
scoped syntax &"rgrow" ("+" &"compare")? "[" term,* "]" : tactic

elab_rules : tactic
| `(tactic| rgrow $[+ compare%$compare]? [$hs,*]) =>
  closeMainGoalUsing `rgrow fun p _ => do
    let hs ← hs.getElems.mapM fun h => elabTerm h none
    prove p hs compare.isSome

/-- Compute real limits and transfer order comparisons across the limit.
See module `RGrow`. -/
scoped elab &"rlim" "[" hs:term,* "]" : tactic => withMainContext do
  let hints ← hs.getElems.mapM fun h => elabTerm h none
  liftMetaTactic fun g => Limits.solve g hints

end
end

end RGrow

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud
