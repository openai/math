module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff.ExteriorBaseZDiffCore

/-!
# Automatic differentiation for the zoom calculus

Use **`zdiff`** or **`zdiff [h₁, h₂, ...]`**.

* Prove `HolAt f x`. (For global `Hol` see instead `zmove`.)
* Or prove `difZ f x v = a` or `HasDifZ f x v a`. Computes forward and,
  if the formula differs, asks you to show the computed value equals
  the requested one (normally as the **first** remaining goal).
  The computation is raw: e.g., zero terms from differentiating
  constants are left for you to simplify.
* Also `conv` version with same syntax, when focused on `difZ f x v`.

Give your facts (rules) explicitly in `[...]` (tried in order; like
`zmove`, holes/implicits generalized; use `@` to disable insertion).
Or register rules with the `zdiff` attribute; prefer local or scoped.
The goal may also have leading binders: facts introduced by the
tactic can serve as rules.

There can be side goals (hypotheses e.g. nonzero, or unmatched
`HolAt` subexpressions); if in `conv`, remember to discharge them
there. Side goals inside rules (e.g. working under a summation) will
be quantified.

See examples at end of file.

## Search notes

* Typical environment: cartesian spaces, `[ArcTheory]`, and
  `[ElemTheory]` for things like sin and sqrt. The tactic can sometimes
  work with less. E.g. uses many pure `HasDifZ` rules so can use your
  directional facts directly even if not holomorphic around the point.
* Rules can be `∀ ..., HolAt ...`, `∀ ..., HasDifZ ...` or unconditional
  rewrites `∀ ..., lhs = rhs`. Use syntactic ∀.
* A `HolAt` rule can **also** be used in either type of query
  (`HolAt` or derivative) by composition, for the **outer** function.
  Here the rule should have a fixed input type (at least the type head).
  Supports uncurrying, i.e. jointly holomorphic functions of several
  variables: use apparent tuple projections in the rule.
  For this kind of application a point discrepancy can become
  an equality side goal.
* `HasDifZ` rules can specify derivative calculations, e.g.
  `∀ ..., HasDifZ f x v a → HasDifZ (fun x => L (f x)) x v (L a)`.
  Premises can have binders (e.g. for sums). A derivative output
  metavariable (like `a`) should be determined by the computation in
  the premise. Outputs shouldn't depend on proofs; earlier outputs
  can be used in later premises. Other parameters should be inferable
  by matching/instances, or independent propositions.
* Built in: rules registered in this file (arithmetic, linear maps,
  elementary functions, vectors/matrices, nested difZ), and structural
  rules. `HolAt` subgoals without a rule can become remaining goals;
  also as a fallback while computing a derivative via `HolAt`.
* **Deterministic**, no backtracking after a rule has matched.
  Lookup by head and arity of the expression (e.g. for `HolAt f x`,
  the body of `f`). First constants and identity; then exact arity;
  also prefix rewrites, indexing at shorter arity or expanding
  towards longer arity. Local facts and explicit hints tried
  **before** attributed rules (so can override e.g. differentiation
  formulas). But, at a given arity, candidates involving a point
  discrepancy are tried last.
* Matching is heuristic; try for the same notation and instances.
  Some head normalization (e.g. `Function.uncurry`). May try
  unfolding lets/abbreviations; don't rely on unfolding definitions.
  Goal shouldn't have metavariables.
* For arrays, can differentiate collection and fixed indexing;
  e.g. `difZ (fun x => f x i) ...` via differentiating `f` then
  evaluating at `i`. Try not to mix `Matrix` and ordinary function
  types (use `Matrix.of`). For vector notation, be aware that the
  output can spell constant tails as `0`.
* As usual, closed forms solved only to some definitional equality
  heuristics; sometimes a remaining goal holds by `rfl`. Not intended
  for huge expressions; watch cost particularly of typeclass synthesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

open scoped ZDiff

set_option autoImplicit false

public section

namespace HolAt

attribute [zdiff 400] fst snd pair add neg sub sum smul' mul pow inv div
attribute [zdiff 400] bilinear
attribute [zdiff 401] smul linear
attribute [zdiff 401] transposeZ dotZ mulVecZ vecMulZ matMulZ
attribute [zdiff 401] vecMulVecM detZ matrix_invZ adjugateZ cmat cvec

end HolAt

namespace HasDifZ

attribute [zdiff 500] fst snd pair add neg sub sum smul' mul pow inv div
attribute [zdiff 500] bilinear
attribute [zdiff 501] smul linear
attribute [zdiff 501] transposeZ dotZ mulVecZ vecMulZ matMulZ
attribute [zdiff 501] vecMulVecM detZ matrix_invZ cmat cvec
attribute [zdiff 501] sin cos phase wave exp cexp sqrt log rlog norm csqrt

end HasDifZ

namespace ZDiff
open scoped ComplexConjugate Matrix

variable [Zoom]
variable {X A B : Type} {x v : X}

/-! ## Elementary functions -/

section
variable [ElemTheory]

@[zdiff 400] theorem sin (a : K) : HolAt K.sin a :=
  ⟨_, hol_sin _⟩

@[zdiff 400] theorem cos (a : K) : HolAt K.cos a :=
  ⟨_, hol_cos _⟩

@[zdiff 400] theorem phase (a : K) : HolAt KC.phase a :=
  ⟨_, hol_phase _⟩

@[zdiff 400] theorem wave (a : K) : HolAt KC.wave a :=
  ⟨_, hol_wave _⟩

@[zdiff 400] theorem flatGlue (a : K) : HolAt K.flatGlue a :=
  ⟨_, hol_flatGlue _⟩

@[zdiff 400] theorem smoothTransition (a : K) : HolAt K.smoothTransition a :=
  ⟨_, hol_smoothTransition _⟩

@[zdiff 400] theorem exp {a : K} (ha : ExpOK a) : HolAt K.exp a :=
  ⟨_, hol_exp ha⟩

@[zdiff 400] theorem cexp {a : KC} (ha : ExpOK a.re) : HolAt KC.exp a :=
  ⟨_, hol_cexp ha⟩

@[zdiff 400] theorem log {a : K} (ha : a ≠ 0) : HolAt K.log a :=
  let ⟨_, h⟩ := exists_low ha
  ⟨_, hol_log h⟩

@[zdiff 400] theorem rlog {a : K} (ha : a ≠ 0) : HolAt K.rlog a :=
  let ⟨_, h⟩ := exists_low ha
  ⟨_, hol_rlog h⟩

@[zdiff 400] theorem sqrt {a : K} (ha : a ≠ 0) : HolAt K.sqrt a :=
  let ⟨_, h⟩ := exists_low ha
  ⟨_, hol_sqrt h⟩

@[zdiff 400] theorem norm {a : KC} (ha : a ≠ 0) : HolAt KC.abs a :=
  let ⟨_, h⟩ := exists_low ha
  ⟨_, hol_norm h⟩

@[zdiff 400] theorem csqrt {a : KC} (ha : 0 < a.re) : HolAt KC.sqrt a := by
  obtain ⟨p, h⟩ := exists_low ha.ne'
  have k : Low p a := fun g => h g.re
  refine ⟨p, (hol_csqrt k).mono fun z hz => ⟨hz, ?_⟩⟩
  have e := (mem_disc.mp hz).re.abs_lt h
  rw [KC.sub_re, abs_of_pos ha] at e
  change 0 < z.re
  simpa only [neg_add_cancel] using lt_sub_iff_add_lt.mp (abs_lt.mp e).1

end

/-! ## Complex linear operations -/

section

private noncomputable def mkLin : K × K →ₗ[K] KC where
  toFun z := KC.mk z.1 z.2
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private noncomputable def conjLin : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' _ _ := by ext <;> simp

variable {f g : X → K} {u : X → KC}

section
variable [Sub X] [Prices X] [Arcs X]

@[zdiff 400] theorem hol_mk (h : HolAt f x) (k : HolAt g x) :
    HolAt (fun x => KC.mk (f x) (g x)) x :=
  (h.pair k).linear mkLin

@[zdiff 400] theorem hol_ofK (h : HolAt f x) :
    HolAt (fun x => KC.ofK (f x)) x :=
  h.linear (Algebra.linearMap K KC)

@[zdiff 400] theorem hol_re (h : HolAt u x) :
    HolAt (fun x => (u x).re) x :=
  h.linear KC.reₗ

@[zdiff 400] theorem hol_im (h : HolAt u x) :
    HolAt (fun x => (u x).im) x :=
  h.linear KC.imₗ

@[zdiff 400] theorem hol_conj (h : HolAt u x) :
    HolAt (fun x => conj (u x)) x :=
  h.linear conjLin

end

section
variable [Add X] [SMul K X]

variable {a b : K} {c : KC}

@[zdiff 500] theorem dif_mk (h : HasDifZ f x v a) (k : HasDifZ g x v b) :
    HasDifZ (fun x => KC.mk (f x) (g x)) x v (KC.mk a b) :=
  (h.pair k).linear mkLin

@[zdiff 500] theorem dif_ofK (h : HasDifZ f x v a) :
    HasDifZ (fun x => KC.ofK (f x)) x v (KC.ofK a) :=
  h.linear (Algebra.linearMap K KC)

@[zdiff 500] theorem dif_re (h : HasDifZ u x v c) :
    HasDifZ (fun x => (u x).re) x v c.re :=
  h.linear KC.reₗ

@[zdiff 500] theorem dif_im (h : HasDifZ u x v c) :
    HasDifZ (fun x => (u x).im) x v c.im :=
  h.linear KC.imₗ

@[zdiff 500] theorem dif_conj (h : HasDifZ u x v c) :
    HasDifZ (fun x => conj (u x)) x v (conj c) :=
  h.linear conjLin

end

end

attribute [zdiff 300] KC.normSq_apply KC.star_def KC.algebraMap_apply

/-! ## Vectors and matrices -/

section

variable {m n : Type} {r : ℕ}
variable {f : X → m → n → A} {g : X → Matrix m n A}
variable {u : X → A} {w : X → Fin r → A}

section
variable [Sub X] [Prices X] [Arcs X]

variable [Arcs A]

@[zdiff 400] theorem hol_matrixOf (h : HolAt f x) :
    HolAt (fun x => Matrix.of (f x)) x :=
  h

@[zdiff 400] theorem hol_matrixSymm (h : HolAt g x) :
    HolAt (fun x => Matrix.of.symm (g x)) x :=
  h

@[zdiff 400] theorem hol_cons (h : HolAt u x) (k : HolAt w x) :
    HolAt (fun x => (Fin.cons (u x) (w x) : Fin (r+1) → A)) x := by
  refine holAt_pi_iff.mpr ?_
  intro l
  cases l using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ l => simpa only [Fin.cons_succ] using k.apply l

@[zdiff 400] theorem hol_vecCons (h : HolAt u x) (k : HolAt w x) :
    HolAt (fun x => Matrix.vecCons (u x) (w x)) x :=
  hol_cons h k

end

section
variable [Add X] [SMul K X]

variable [Sub A] [SMul K A] [Prices A]
variable {a : m → n → A} {b : Matrix m n A} {i : A} {j : Fin r → A}

@[zdiff 500] theorem dif_matrixOf (h : HasDifZ f x v a) :
    HasDifZ (fun x => Matrix.of (f x)) x v (Matrix.of a) :=
  h

@[zdiff 500] theorem dif_matrixSymm (h : HasDifZ g x v b) :
    HasDifZ (fun x => Matrix.of.symm (g x)) x v (Matrix.of.symm b) :=
  h

@[zdiff 500] theorem dif_cons (h : HasDifZ u x v i) (k : HasDifZ w x v j) :
    HasDifZ (fun x => (Fin.cons (u x) (w x) : Fin (r+1) → A)) x v (Fin.cons i j) := by
  refine hasDifZ_pi_iff.mpr ?_
  intro l
  cases l using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ l => simpa only [Fin.cons_succ] using k.apply l

@[zdiff 500] theorem dif_vecCons (h : HasDifZ u x v i) (k : HasDifZ w x v j) :
    HasDifZ (fun x => Matrix.vecCons (u x) (w x)) x v (Matrix.vecCons i j) :=
  dif_cons h k

end

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {n : Type} {f : X → Matrix n n A} {w : X → n → A}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {u : X → A}

section
variable [Sub X] [Prices X] [Arcs X]

@[zdiff 400] theorem hol_trace [Fintype n] (h : HolAt f x) :
    HolAt (fun x => (f x).trace) x :=
  h.linear (Matrix.traceLinearMap n K A)

@[zdiff 400] theorem hol_diagonal [Finite n] [DecidableEq n] (h : HolAt w x) :
    HolAt (fun x => Matrix.diagonal (w x)) x :=
  h.linear (Matrix.diagonalLinearMap n K A)

@[zdiff 400] theorem hol_linearEquiv (L : A ≃ₗ[K] B) (h : HolAt u x) :
    HolAt (fun x => L (u x)) x :=
  h.linear L.toLinearMap

end

section
variable [Add X] [SMul K X]

variable {a : Matrix n n A} {b : n → A} {i : A}

@[zdiff 500] theorem dif_trace [Fintype n] (h : HasDifZ f x v a) :
    HasDifZ (fun x => (f x).trace) x v a.trace :=
  h.linear (Matrix.traceLinearMap n K A)

@[zdiff 500] theorem dif_diagonal [Finite n] [DecidableEq n] (h : HasDifZ w x v b) :
    HasDifZ (fun x => Matrix.diagonal (w x)) x v (Matrix.diagonal b) :=
  h.linear (Matrix.diagonalLinearMap n K A)

@[zdiff 500] theorem dif_linearEquiv (L : A ≃ₗ[K] B) (h : HasDifZ u x v i) :
    HasDifZ (fun x => L (u x)) x v (L i) :=
  h.linear L.toLinearMap

end

end

/-! ## Constant denominators -/

section
variable [Field A] [Module K A] [Prices A] [IsScalarTower K A A] [SMulCommClass K A A]
variable {f : X → A}

@[zdiff 405] theorem hol_div_const [Arcs A] [Cart A] [Sub X] [Prices X] [Arcs X]
    (h : HolAt f x) (c : A) : HolAt (fun x => f x / c) x := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

@[zdiff 505] theorem dif_div_const [PriceGroup A] [PriceFinite A] [PriceMul A] [PriceSMul K A]
    [Add X] [SMul K X] {a} (h : HasDifZ f x v a) (c : A) :
    HasDifZ (fun x => f x / c) x v (a / c) := by
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using h.mul (.const c⁻¹)
end

/-! ## Fixed tests -/

section
variable (p : Prop) [Decidable p] {f g : X → A}

@[zdiff 400] theorem hol_ite [Sub X] [Prices X] [Arcs X] [Arcs A]
    (h : p → HolAt f x) (k : ¬p → HolAt g x) :
    HolAt (fun x => if p then f x else g x) x := by
  split_ifs with hp
  exacts [h hp, k hp]

@[zdiff 500] theorem dif_ite [Add X] [SMul K X] [Sub A] [SMul K A] [Prices A]
    {a b} (h : p → HasDifZ f x v a) (k : ¬p → HasDifZ g x v b) :
    HasDifZ (fun x => if p then f x else g x) x v (if p then a else b) := by
  split_ifs with hp
  exacts [h hp, k hp]

end

/-! ## Nested differentiation -/

section
variable [ArcTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem dd {f : A → B} {y} (h : HolAt f y) (t g w : A) :
    difZ (fun p : A × A => difZ f p.1 p.2) (y, t) (g, w) =
      difZ (fun y => difZ f y t) y g + difZ f y w := by
  have e : (g, w) = ((g, (0:A)) + (0, w) : A × A) := by simp
  rw [e, (h.holAt_difZ t).difZ_dir_add]
  refine congrArg₂ _ (difZ_congr_line (Filter.Eventually.of_forall fun z => ?_)) ?_
  · simp
  · refine Eq.trans (b := difZ (difZ f y) t w)
      (difZ_congr_line (Filter.Eventually.of_forall fun z => ?_)) ?_
    · simp
    exact (HasDifZ.id.linear h.difZLinear).difZ

variable {f : A → B} {g k : X → A} {a b : A}

@[zdiff 500] theorem dif_dif [Add X] [SMul K X]
    (hf : HolAt f (g x)) (hg : HasDifZ g x v a) (hk : HasDifZ k x v b) :
    HasDifZ (fun x => difZ f (g x) (k x)) x v
      (difZ (fun y => difZ f y (k x)) (g x) a + difZ f (g x) b) :=
  ((hg.pair hk).comp (hf.holAt_difZ _)).congr_value (dd hf _ _ _)

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

@[zdiff 400] theorem hol_dif
    (hf : HolAt f (g x)) (hg : HolAt g x) (hk : HolAt k x) :
    HolAt (fun x => difZ f (g x) (k x)) x :=
  (hf.holAt_difZ _).comp (f := fun x => (g x, k x)) (x := x) (hg.pair hk)

variable {u : X → A → B}

-- Rewrite as a direction purely in the second variable.

omit [ArcTheory] [Prices X] [Arcs X] [Cart X] [Prices A] [Arcs A] [Cart A] in
theorem dif_pair :
    (fun x => difZ (u x) (g x) (k x)) =
      (fun x => difZ (fun z : X × A => u z.1 z.2) (x, g x) (0, k x)) := by
  funext x
  exact difZ_congr_line (Filter.Eventually.of_forall fun z => by simp)

@[zdiff 399] theorem hol_partial
    (hu : HolAt (fun z : X × A => u z.1 z.2) (x, g x)) (hg : HolAt g x) (hk : HolAt k x) :
    HolAt (fun x => difZ (u x) (g x) (k x)) x := by
  rw [dif_pair]
  exact hol_dif hu (.pair .id hg) (.pair (.const _) hk)

@[zdiff 499] theorem dif_partial
    (hu : HolAt (fun z : X × A => u z.1 z.2) (x, g x))
    (hg : HasDifZ g x v a) (hk : HasDifZ k x v b) :
    HasDifZ (fun x => difZ (u x) (g x) (k x)) x v
      (difZ (fun y => difZ (fun z : X × A => u z.1 z.2) y (0, k x)) (x, g x) (v, a)
       + difZ (u x) (g x) b) := by
  rw [dif_pair]
  have e := congrFun (dif_pair (u := u) (g := g) (k := fun _ => b)) x
  rw [e]
  exact dif_dif hu (.pair .id hg) (.pair (.const _) hk)

end

end ZDiff

end

/-! ## Examples -/

section
open ZoomCalc
open scoped Matrix

variable [Zoom] [ArcTheory] [ElemTheory]
variable {n : ℕ}

-- Basic use

example (x v : K) :
    HasDifZ (fun t => (K.sin t, -t)) x v (K.cos x * v, -v) := by
  zdiff

-- Composition

example (f : K → K → K) (g : K → K) (x y v : K)
    (h : HolAt (fun p : K × K => f p.1 p.2) (x, g y)) (k : HolAt g y) :
    difZ (fun t => f x (g t)) y v =
      difZ (fun p : K × K => f p.1 p.2) (x, g y) (0, difZ g y v) := by
  zdiff [h, k]

-- Binder; direct derivative rule

example (f : K → ℕ → K) (x v : K) (s : Finset ℕ) (a : ℕ → K)
    (h : ∀ i ∈ s, HasDifZ (fun t => f t i) x v (a i)) :
    difZ (fun t => ∑ i ∈ s, f t i / 2) x v = ∑ i ∈ s, a i / 2 := by
  zdiff [h]

-- Simplify; side goal

example (x : K) (hx : 0 < x) :
    difZ (fun t => 2 * K.sqrt t) x 1 = 2 * (1 / (2 * x.sqrt)) := by
  zdiff
  · rw [zero_mul, zero_add]
  · exact hx

-- Arrays

example (f : K → Fin n → K) (x : K) (h : HolAt f x) :
    HolAt (fun t => Matrix.of (fun i j => f t i * f t j)) x := by
  zdiff [h]

-- conv mode; tactic' for side goals

example (f : K → K) (x : K) (h : HolAt f x) (hx : f x ≠ 0) :
    -difZ (fun t => (f t)⁻¹) x 1 = difZ f x 1 / f x ^ 2 := by
  conv =>
    lhs; rhs
    zdiff [h]
    tactic' =>
      · rfl
      · exact hx
  rw [neg_div, neg_neg]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
