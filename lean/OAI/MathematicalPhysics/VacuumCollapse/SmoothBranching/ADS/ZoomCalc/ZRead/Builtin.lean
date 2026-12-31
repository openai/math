module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.ExteriorBaseZReadCore

/-!
# Constructing readings and models

Use `zread [h₁, h₂, ...]` to prove `Reads`, `ModelsOn`/`Models` and
`LiftsOn`/`Lifts`.

* Built-in rules: operations, elementary functions, products and arrays.
* Include local facts **explicitly** as `h₁`, etc. These can be
  `Reads` facts, `ModelsOn` facts (usable at different inputs),
  `LiftsOn` facts (if proving liftability), or even local rules.
  Hints are ordinary terms and should be fully elaborated. Use `@h`
  as needed to avoid implicit arguments being inserted.
* More rules can be registered as `@[zread]` (`@[zread 500]`, etc.,
  to set priority). As usual, exercise care with global attributes.
  For rules specific to a proof or section, use explicit hints or
  local attributes. Global or scoped rules **must be public**
  (and publicly available from the module registering them).
* The tactic is syntax driven and aimed at expressions following
  the conventions of the rules, especially the form of the raw formula.
  Use `unfold`, `simp only`, etc. separately to preprocess.
  Input goals and hints should not contain metavariables.
* May leave goals e.g. for nonvanishing of denominators, domain
  membership when using models. Attempts to avoid unnecessary variables.
  Use `zread (keeping) [...]` to keep even unused input variables.

See examples below.

### How it works; writing rules

* The tactic works recursively on `Reads` goals
  (at generic input(s) for a model).
* Prefers explicit hints to registered rules (same head symbol and
  argument count). No backtracking past successful rule application.
  Doesn't do general unfolding. Can unfold abbreviations to expose
  operations, but prefer consistent usage.
* A rule concludes a `Reads` fact. Semantic (K-level) expression
  should have a specific head symbol. If you want it applied at arbitrary
  arguments, simply quantify over metavariables for the arguments.
  Matching is largely first-order, typeclass arguments inferred.
  Guard against potential loops.
* Or conclude `ModelsOn` etc.; such rules apply via their implied
  readings at arbitrary arguments. Thus it's the expression *after*
  applying to a point that matters for matching. For instance a fact
  `ModelsOn (fun p => f p.1 p.2) ...` can be used on encountering
  `f a b`. (The tactic can often guess the input by assembling a
  product; try to use all its components and in plain argument
  position.) Eta-expansion in rules may have to be avoided:
  e.g., write `Models f g` instead of
  `Models (fun x i => f x i) ...`, so that the head after applying
  to one point is `f` instead of a lambda. Prefer explicit functions
  to combinators like `Function.uncurry`.
* Remaining premises that are reading or model goals are proved
  recursively; other premises generally produce side goals. A
  reading premise can even itself have premises, binding more
  variables. New local reading rules within such a premise can be
  used automatically.
* Arrays: lambda introduction, and element projection where it
  looks like there may be a rule to read the array expression. So
  e.g., if using `Models f g` then both `f x` and `f x i` can work
  with this rule.
* `rep` is automatically used when synthesizing raw outputs (for
  a liftability goal) and encountering an expression that is constant
  in the moving inputs.
* For liftability, a rule should be matched by its semantic expression
  alone. This should determine all arguments except the raw values
  produced by recursive synthesis and proofs. Write premises using
  these raw values on their own, or applied to new bound variables
  as in `Reads.sum`, or in a `ModelsOn` premise. Raw values should
  normally be independent (no reuse).
* Pay attention to dependencies: synthesized raw outputs must
  ultimately only depend, pointwise, on raw inputs. For instance, if
  using a condition in both semantic and raw expressions then it
  shouldn't depend on moving inputs. Proof arguments in synthesized
  values can also be problematic.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
open scoped ZRead
open Ultra
open scoped ComplexConjugate

namespace Reads

attribute [zread]
  add sub neg mul smul inv div pow natCast intCast sum
  abs max min real mon
  pair fst snd
  re im mk ofK I «conj» normSq complex sqrt norm pi_const sin cos phase wave csqrt
  matMul mulVec
  exp log logSize rlog cexp flatGlue smoothTransition

attribute [zread 1100] zero one
attribute [zread] ofNat

end Reads

namespace ZRead.Builtin

section Arrays

variable {m n : Type} {A R : Type} [Reps A R]
variable {a : A} {x : Hy R} {v w : m → A} {r t : Hy (m → R)}
variable {M : Matrix m n A} {N : Hy (Matrix m n R)}

@[zread]
theorem matrixOf {f : m → n → A} {g : Hy (m → n → R)}
    (h : Reads f g) : Reads (Matrix.of f) (Matrix.of g) :=
  h

@[zread]
theorem transpose (h : Reads M N) : Reads M.transpose N.transpose :=
  fun i j => h j i

@[zread]
theorem submatrix {p q : Type} (h : Reads M N) (i : p → m) (j : q → n) :
    Reads (M.submatrix i j) (N.submatrix i j) :=
  fun _ _ => h _ _

@[zread]
theorem vecEmpty : Reads (Matrix.vecEmpty (α := A)) Matrix.vecEmpty :=
  fun i => Fin.elim0 i

@[zread]
theorem vecCons {k : ℕ} {v : Fin k → A} {r : Hy (Fin k → R)}
    (ha : Reads a x) (hv : Reads v r) :
    Reads (Matrix.vecCons a v) (Matrix.vecCons x r) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hv.apply i

@[zread]
theorem update [DecidableEq m] (h : Reads v r) (i : m) (g : Reads a x) :
    Reads (Function.update v i a) (Function.update r i x) := by
  intro j
  by_cases e : j = i
  · simpa only [e, Function.update_self] using g
  · simpa only [Function.update_of_ne e] using h.apply j

@[zread]
theorem iteConst (c : Prop) [Decidable c] {b : A} {y : Hy R}
    (h : c → Reads a x) (g : ¬c → Reads b y) :
    Reads (if c then a else b) (if c then x else y) := by
  by_cases hc : c
  · simpa only [ite_eq_left hc] using h hc
  · simpa only [ite_eq_right hc] using g hc

@[zread]
theorem diagonal [DecidableEq m] [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]
    (h : Reads v r) : Reads (Matrix.diagonal v) (Matrix.diagonal r) := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa using h.apply i
  · simpa [Matrix.diagonal_apply, e] using (Reads.zero (A:=A))

variable [Ring A] [Ring R] [RepsGroup A R] [RepsMul A R] [Fintype m]

@[zread]
theorem dot (h : Reads v r) (g : Reads w t) : Reads (v ⬝ᵥ w) (r ⬝ᵥ t) :=
  .sum fun i _ => (h.apply i).mul (g.apply i)

@[zread]
theorem vecMul (h : Reads v r) (g : Reads M N) :
    Reads (Matrix.vecMul v M) (Matrix.vecMul r N) :=
  fun j => dot h (fun i => g i j)

end Arrays

variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

@[zread]
theorem coord {a : A} {r : Hy R} (h : Reads a r) :
    Reads (Cart.coord a) (RepsCart.coord (A:=A) r) :=
  RepsCart.reads_coord.mpr h

@[zread]
theorem coord_symm {a : Cart.Index A → K} {r : Hy (Cart.Index A → ℝ)}
    (h : Reads a r) : Reads ((Cart.coord (A:=A)).symm a) ((RepsCart.coord (A:=A)).symm r) := by
  apply RepsCart.reads_coord.mp
  simpa only [LinearEquiv.apply_symm_apply] using h

end ZRead.Builtin

/-! ### Examples -/

variable [Zoom]
variable {a b : K} {x y : Hy ℝ}

example (h : Reads a x) (g : Reads b y) :
    Reads ((a+b)*b - a) ((x+y)*y - x) := by
  zread [h,g]

example : Models (fun a : K => a^2 + a.sin - 2) (fun x => x^2 + Real.sin x - 2) := by
  zread

example : Lifts (fun a : K => a^2 + a.sin - 2) := by
  zread

example {f : K → K} (h : Lifts f) :
    Lifts (fun p : K × K => (f (p.1+p.2) - a, p.1)) := by
  zread [h]

example {f : K → K → K} (h : Lifts (fun p : K × K => f p.1 p.2)) :
    Lifts (fun z : KC => f (f z.re z.im) z.abs) := by
  zread [h]

example : LiftsOn (fun p : K × K => p.1 / p.2) {p | p.2 ≠ 0} := by
  zread
  exact fun _ h => h

variable {ι : Type}

example (s : Finset ι) :
    Lifts (fun v : ι → K => fun i => ∑ j ∈ s, v i * v j) := by
  zread

example (s : Finset ι) :
    Models (fun v : ι → K => fun i => ∑ j ∈ s, v i * v j)
      (fun v i => ∑ j ∈ s, v i * v j) := by
  zread

example : Lifts (fun p : (Fin 3 → KC) × Fin 3 => p.1 p.2) := by
  zread

example : Models (fun p : (Fin 3 → KC) × Fin 3 => p.1 p.2)
    (fun p => p.1 p.2) := by
  zread

example :
    Lifts (fun p : Matrix ι ι KC => fun i => p i i) := by
  zread

example :
    Lifts (fun p : Matrix (Fin 2) ι K × Fin 2 => p.1 p.2) := by
  zread

example [Fintype ι] :
    Lifts (fun p : Matrix ι ι KC => p * p) := by
  zread

example :
    Models (fun x : ι → K => Matrix.of fun i j => x i + x j)
      (fun x => Matrix.of fun i j => x i + x j) := by
  zread

example (f : K → K) (hf : Lifts f) :
    Lifts (fun x : ι → K => fun i => f (x i)) := by
  zread [hf]

example (f : K → ι → K) (hf : Lifts f) :
    Lifts (fun x : K => fun (i : ι) => f x i) := by
  zread [hf]

example (h : Reads a x) : Reads (a - a) (x - x) := by
  zread [h]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

example : Models (fun p : K × A => p.1 • p.2 - p.2) (fun p => p.1 • p.2 - p.2) := by
  zread

example : Lifts (fun p : K => !![p, p*p; p+1,p]) := by
  zread

example : Lifts (fun p : A => Cart.coord p) := by
  zread

example : Models (fun p : A => Cart.coord p)
    (fun p => RepsCart.coord (A:=A) p) := by
  zread

example {f : K → K → K} {g : Hy (ℝ → ℝ → ℝ)}
    (h : Models (fun p : K × K => f p.1 p.2) (fun p => g p.1 p.2)) :
    Models (fun z : KC => f z.re z.im) (fun z => g z.re z.im) := by
  zread [h]

example (v : K → K) (s : Set K) (h : LiftsOn v s) :
    LiftsOn (fun t => v t * t) s := by zread [h]

example {f : K → K → K} (h : Lifts (fun p : K × K => f p.1 p.2)) :
    Lifts (fun z : K × K => f z.1 z.1) := by
  zread [h]

example {f : K → K → K} {g : Hy (ℝ → ℝ → ℝ)}
    (h : Models (fun p : K × K => f p.1 p.2) (fun p => g p.1 p.2)) :
    Models (fun z : K × K => f z.1 z.1) (fun z => g z.1 z.1) := by
  zread [h]

example {f : ι → K → K} (s : Finset ι) (h : ∀ i, Lifts (f i)) :
    Lifts (fun z => ∑ i ∈ s, f i z) := by
  zread [h]

example (f : (K → K) → K) (g : Hy ((ℝ → ℝ) → ℝ))
    (h : ∀ u (v : Hy (ℝ → ℝ)), Models u v → Reads (f u) (g v)) :
    Lifts (fun z : K => f (fun x => x+z)) := by
  zread [h]

example {f : (i : ι) → K → K} (h : Lifts (fun z i => f i z)) (i : ι) :
    Lifts (fun z => f i z) := by
  zread [fun i => h.apply i]

example (a : ι → K) (i : ι) : Reads (a i) (rep a i) := by zread

example (c : Prop) [Decidable c] : Lifts (fun a : K => if c then a else a+1) := by zread

example (h : Reads a x) (ha : a ≠ 0) : Reads a⁻¹ x⁻¹ := by
  zread (keeping) [h]
  exact ha

example {f : K → K} {g : Hy (ℝ → ℝ)}
    (h : ∀ {a : K} {x : Hy ℝ}, Reads a x → Reads (f a) (g x)) :
    Models f g := by zread [@h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
