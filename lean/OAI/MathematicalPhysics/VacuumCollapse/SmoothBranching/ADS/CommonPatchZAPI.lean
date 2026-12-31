module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonPatchZTactic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# The patch regularity calculus

For `PatchZ`, the basic rules include unrestricted addition, multiplication
and differentiation, composition with a pointwise mapping condition and
inversion subject to pointwise nonvanishing.

### Usage

Work with `PatchZ` (rather than `SmoothZ`) goals/hypotheses when convenient.
Any `RegularZ`, `SmoothZ` or `TightZ` hypothesis gives `PatchZ` via `.patchZ`;
if your domain is compact you can recover `SmoothZ` via `.smoothZ`. For
pointwise holomorphy on some ball use `.hol` (or `.holAt` on a cartesian domain).

The tactic `zpatch [h, ...]` proves a `PatchZ` goal, potentially leaving
(non-`PatchZ`) side conditions. The list of hints is optional. It doesn't
look for `PatchZ` facts in the context otherwise.

```lean
open ADS ADS.ZoomCalc
open scoped ADS.ZFast

variable [Zoom] [GenericTheory] [ArcTheory] [KmanTheory]
variable {f g : K → K} {s : Set K}

example (hf : PatchZ f s) (hg : SmoothZ g Set.univ) :
    PatchZ (fun x => g (x * f x) + x) s := by
  zpatch [hf, hg.patchZ]

example {F : K → K → K} (h : PatchZ (Function.uncurry F) (s ×ˢ s)) :
    PatchZ (fun x => difZ (fun t => F t x) x 1) s := by
  zpatch [h]
  -- ∀ x ∈ s, (x,x) ∈ s ×ˢ s
  exact fun _ hx => ⟨hx, hx⟩
```

Instance assumptions: in general want `[GenericTheory] [ArcTheory] [KmanTheory]`
and `[KModel X]` on your domain shape. Cartesian results used for the
differentiation rule, algebra etc. typically use `[RepsCart ..]`.
`[ElemTheory]` for certain elementary functions; `[IntegrationTheory]` for
the `integralZ` rule.

Rules (both hints and registered) can have premises. Usually these are
smaller `PatchZ` facts plus some side conditions. Match the conclusion first
(all data arguments need to follow from that match). For hints, make sure to
pass the desired form (e.g. use `@` if necessary so that Lean does not insert
implicit arguments); use with no expression metavariables. Rules need a
*fixed head* at the function of the conclusion, after applying it to a
variable (`fun x => f x` has head `f`; for a hint this may be a free variable
in the context). For hints and `@[zpatch_pre]` also try matching by
precomposition, which is often convenient for atomic facts. Use uncurried
versions for multi-argument functions; there is special handling of
projections and inferring precomposition into a product type.

Search order:

* built-in decomposition for identity, constants and lambdas (array construction);
* hints (in order);
* registered `@[zpatch]` and `@[zpatch_pre]` rules (respecting priorities);
* unfold the head if listed in the optional tactic suffix `unfolding [foo, ...]`;
* fallback array access (last argument constant).

No backtracking. Only rules with exactly matching head and arity are tried.
Matching uses instances transparency; besides standard reduction like beta,
we recognize a few combinators like `Function.uncurry`, but don't eagerly
normalize or simplify. In particular:

* Work pointwise; consider first reducing terms like `(f + g) x`.
* Prefer reducible types. Pay attention to distinctions like `Matrix` versus `Pi`.
* Regularity of a whole (non-dependent) array implies regularity of
  individual entries. If wanting to prove a whole array from the entries,
  try writing a lambda/eta-expanding.
* Pattern matching in terms isn't supported (use projections for pairs).

The differential operator rules can require regularity of a family of
fields at a parametrized point; for this we use a graph over the original
domain (`PatchZ.over`). In side conditions quantified over such a graph,
`zpatch` typically reduces to the base domain.

For performance, consider the optional `open scoped ADS.ZFast`. As usual,
work modularly; a large call to `zpatch` may be expensive even on fairly
straightforward problems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open ZoomCalc

variable [Zoom]

namespace PatchZ
open scoped ZPatch

variable {X R A S B T : Type}

/-! ## General combinators -/

section

variable [Arcs X] [Arcs A] [Reps X R] [Reps A S] [GenericTheory]
variable {f : X → A} {s : Set X} {x : X}

theorem hol [KClose X] (h : PatchZ f s) (hx : x ∈ s) :
    ∃ r, Hol f (kBall r x) :=
  let ⟨_, g⟩ := h (.singleton x) (Set.singleton_subset_iff.mpr hx)
  ⟨_, g.hol x rfl⟩

theorem holAt [AddCommGroup X] [Prices X] [PriceGroup X]
    (h : PatchZ f s) (hx : x ∈ s) : HolAt f x :=
  h.hol hx

end

variable [Arcs X] [Arcs A] [Arcs B] [KClose X] [Reps X R] [Reps A S] [Reps B T]
variable {s : Set X}

@[zpatch] theorem pair {f : X → A} {g : X → B}
    (h : PatchZ f s) (k : PatchZ g s) : PatchZ (fun x => (f x, g x)) s :=
  fun _ c m => (h c m).pair (k c m)

@[zpatch] theorem fst {f : X → A × B} (h : PatchZ f s) :
    PatchZ (fun x => (f x).1) s :=
  fun _ c m => (h c m).fst

@[zpatch] theorem snd {f : X → A × B} (h : PatchZ f s) :
    PatchZ (fun x => (f x).2) s :=
  fun _ c m => (h c m).snd

@[zpatch] theorem ite {f g : X → A} (h : PatchZ f s) (k : PatchZ g s)
    (p : Prop) [Decidable p] : PatchZ (fun x => if p then f x else g x) s := by
  by_cases hp : p
  · simpa only [ite_eq_left hp]
  · simpa only [ite_eq_right hp]

theorem post {f : X → A} {g : A → B}
    (h : PatchZ f s) (l : Lifts g) (a : Hol g Set.univ) :
    PatchZ (fun x => g (f x)) s :=
  fun _ c m => (h c m).post l a

section
variable [GenericTheory] [KClose A]
variable {t : Set A} {u : Set (X × A)} {f : X × A → B} {x : X} {a : A}

theorem left (h : PatchZ f u) (m : ∀ x ∈ s, (x,a) ∈ u) :
    PatchZ (fun x => f (x,a)) s :=
  fun _ c mt => (h (c.prod (.singleton a)) (by
    rintro ⟨x,a'⟩ ⟨hx, rfl : a' = a⟩
    exact m x (mt hx))).left fun _ hx => ⟨hx,rfl⟩

theorem right (h : PatchZ f u) (m : ∀ a ∈ t, (x,a) ∈ u) :
    PatchZ (fun a => f (x,a)) t :=
  fun _ c mt => (h ((CompactZ.singleton x).prod c) (by
    rintro ⟨x',a⟩ ⟨rfl : x' = x, ha⟩
    exact m a (mt ha))).right fun _ ha => ⟨rfl,ha⟩

theorem pre_fst {g : X → B} (h : PatchZ g s) (m : Set.MapsTo Prod.fst u s) :
    PatchZ (fun x => g x.1) u :=
  fun _ c mt =>
    (h c.fst (m.mono_left mt).image_subset).pre_fst (Set.mapsTo_image ..)

theorem pre_snd {g : A → B} (h : PatchZ g t) (m : Set.MapsTo Prod.snd u t) :
    PatchZ (fun x => g x.2) u :=
  fun _ c mt =>
    (h c.snd (m.mono_left mt).image_subset).pre_snd (Set.mapsTo_image ..)

variable {e : X → A}

theorem pre_over {g : X → B} (h : PatchZ g s) :
    PatchZ (fun x => g x.1) (over s e) :=
  h.pre_fst (by rintro _ ⟨_, hx, rfl⟩; exact hx)

variable [KModel X] [KModel A]

theorem comp_univ {g : A → B} (hg : PatchZ g Set.univ) (he : PatchZ e s) :
    PatchZ (fun x => g (e x)) s :=
  hg.comp he (fun _ _ => Set.mem_univ _)

theorem of_over (hf : PatchZ f (over s e)) (he : PatchZ e s) :
    PatchZ (fun x => f (x,e x)) s :=
  hf.comp (id.pair he) (Set.mapsTo_image ..)

end

/-! ## Algebra -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable {f g : X → A}

@[zpatch] theorem add (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x + g x) s :=
  fun _ c m => (h c m).add (k c m)

@[zpatch] theorem sub (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x - g x) s :=
  fun _ c m => (h c m).sub (k c m)

@[zpatch high] theorem neg (h : PatchZ f s) :
    PatchZ (fun x => -f x) s :=
  fun _ c m => (h c m).neg

@[zpatch high] theorem smul {f : X → K} (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x • g x) s :=
  fun _ c m => (h c m).smul (k c m)

@[zpatch] theorem sum {ι : Type*} {t : Finset ι} {f : X → ι → A}
    (h : ∀ i ∈ t, PatchZ (fun x => f x i) s) :
    PatchZ (fun x => ∑ i ∈ t, f x i) s :=
  fun _ c m => .sum (fun i hi => h i hi c m)

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup T] [Module ℝ T] [RepsCart B T]

@[zpatch] theorem linear (h : PatchZ f s) (L : A →ₗ[K] B) :
    PatchZ (fun x => L (f x)) s :=
  fun _ c m => (h c m).linear L

@[zpatch] theorem linearEquiv (h : PatchZ f s) (L : A ≃ₗ[K] B) :
    PatchZ (fun x => L (f x)) s :=
  h.linear L.toLinearMap

theorem linear_fam (h : PatchZ f s) (L : X → A →ₗ[K] B)
    (hL : ∀ a, PatchZ (fun x => L x a) s) :
    PatchZ (fun x => L x (f x)) s :=
  fun _ c m => (h c m).linear_fam L (fun a => hL a c m)

variable {C U : Type} [Arcs C] [Reps C U]
variable [AddCommGroup C] [Module K C] [Prices C] [Cart C]
variable [AddCommGroup U] [Module ℝ U] [RepsCart C U]

theorem bilinear {g : X → B} (h : PatchZ f s) (k : PatchZ g s)
    (L : A →ₗ[K] B →ₗ[K] C) :
    PatchZ (fun x => L (f x) (g x)) s :=
  fun _ c m => (h c m).bilinear (k c m) L

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable {f : X → A}

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup T] [Module ℝ T] [RepsCart B T]
variable [Module A B] [IsScalarTower K A B] [SMulCommClass K A B] {g : X → B}

@[zpatch] theorem smul' (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x • g x) s :=
  fun _ c m => (h c m).smul' (k c m)

end
variable [IsScalarTower K A A] [SMulCommClass K A A] {g : X → A}

@[zpatch high] theorem mul (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x * g x) s :=
  fun _ c m => (h c m).mul (k c m)

@[zpatch] theorem pow (h : PatchZ f s) (n : ℕ) :
    PatchZ (fun x => f x ^ n) s :=
  fun _ c m => (h c m).pow n

end

section
variable [CommRing A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]

@[zpatch] theorem prod {ι : Type*} {t : Finset ι} {f : X → ι → A}
    (h : ∀ i ∈ t, PatchZ (fun x => f x i) s) :
    PatchZ (fun x => ∏ i ∈ t, f x i) s :=
  fun _ c m => .prod (fun i hi => h i hi c m)

end

section
variable [Field A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]
variable [PriceOne A] [PriceMul A] [PriceInv A] [Inv S] [RepsInv A S]
variable [ArcTheory] [GenericTheory] [KModel X]
variable {f g : X → A}

@[zpatch high] theorem inv (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => (f x)⁻¹) s :=
  fun _ c m => (h c m).inv c (fun _ hx => hn _ (m hx))

@[zpatch] theorem div (h : PatchZ f s) (k : PatchZ g s)
    (hn : ∀ x ∈ s, g x ≠ 0) :
    PatchZ (fun x => f x / g x) s :=
  fun _ c m => (h c m).div (k c m) c (fun _ hx => hn _ (m hx))

end

/-! ## Complex and elementary -/

section
variable {f : X → KC}

open scoped ComplexConjugate

@[zpatch] theorem re (h : PatchZ f s) :
    PatchZ (fun x => (f x).re) s :=
  fun _ c m => (h c m).re

@[zpatch] theorem im (h : PatchZ f s) :
    PatchZ (fun x => (f x).im) s :=
  fun _ c m => (h c m).im

@[zpatch] theorem «conj» (h : PatchZ f s) :
    PatchZ (fun x => conj (f x)) s :=
  fun _ c m => (h c m).«conj»

@[zpatch] theorem starKC (h : PatchZ f s) :
    PatchZ (fun x => star (f x)) s :=
  h.«conj»

end

section
variable {f g : X → K}

@[zpatch] theorem ofK (h : PatchZ f s) :
    PatchZ (fun x => (f x : KC)) s :=
  fun _ c m => (h c m).ofK

@[zpatch] theorem mkKC (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => KC.mk (f x) (g x)) s :=
  fun _ c m => (h c m).mkKC (k c m)

variable [ElemTheory] [GenericTheory] [KModel X]

@[zpatch] theorem sin (h : PatchZ f s) :
    PatchZ (fun x => K.sin (f x)) s :=
  fun _ c m => (h c m).sin c

@[zpatch] theorem cos (h : PatchZ f s) :
    PatchZ (fun x => K.cos (f x)) s :=
  fun _ c m => (h c m).cos c

@[zpatch] theorem phase (h : PatchZ f s) :
    PatchZ (fun x => KC.phase (f x)) s :=
  fun _ c m => (h c m).phase c

@[zpatch] theorem wave (h : PatchZ f s) :
    PatchZ (fun x => KC.wave (f x)) s :=
  fun _ c m => (h c m).wave c

@[zpatch] theorem flatGlue (h : PatchZ f s) :
    PatchZ (fun x => K.flatGlue (f x)) s :=
  fun _ c m => (h c m).flatGlue c

@[zpatch] theorem smoothTransition (h : PatchZ f s) :
    PatchZ (fun x => K.smoothTransition (f x)) s :=
  fun _ c m => (h c m).smoothTransition c

@[zpatch] theorem sqrt (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => K.sqrt (f x)) s :=
  fun _ c m => (h c m).sqrt c (fun _ hx => hn _ (m hx))

@[zpatch] theorem abs (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => |f x|) s := by
  simpa only [K.sqrt_sq_eq_abs] using
    (h.pow 2).sqrt (fun _ hx => pow_ne_zero _ (hn _ hx))

@[zpatch] theorem log (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => K.log (f x)) s :=
  fun _ c m => (h c m).log c (fun _ hx => hn _ (m hx))

@[zpatch] theorem rlog (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => K.rlog (f x)) s :=
  fun _ c m => (h c m).rlog c (fun _ hx => hn _ (m hx))

@[zpatch] theorem norm {f : X → KC} (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => KC.abs (f x)) s :=
  fun _ c m => (h c m).norm c (fun _ hx => hn _ (m hx))

@[zpatch] theorem exp (h : PatchZ f s)
    (hn : ∀ x ∈ s, ExpOK (f x)) :
    PatchZ (fun x => K.exp (f x)) s :=
  fun _ c m => (h c m).exp c (fun _ hx => hn _ (m hx))

@[zpatch] theorem cexp {f : X → KC} (h : PatchZ f s)
    (hn : ∀ x ∈ s, ExpOK (f x).re) :
    PatchZ (fun x => KC.exp (f x)) s :=
  fun _ c m => (h c m).cexp c (fun _ hx => hn _ (m hx))

end

/-! ## Arrays, vectors and matrices -/

section

open scoped Matrix
variable {m n p : Type}

theorem entry {f : X → Matrix m n A} (h : PatchZ f s) (i j) :
    PatchZ (fun x => f x i j) s :=
  (h.row i).apply j

theorem matrix [Finite m] [Finite n] {f : X → Matrix m n A}
    (h : ∀ i j, PatchZ (fun x => f x i j) s) : PatchZ f s :=
  matrixRows (fun i => pi (h i))

@[zpatch] theorem matrix_of {f : X → m → n → A} (h : PatchZ f s) :
    PatchZ (fun x => Matrix.of (f x)) s :=
  h

@[zpatch] theorem transpose [Finite m] [Finite n]
    {f : X → Matrix m n A} (h : PatchZ f s) :
    PatchZ (fun x => (f x)ᵀ) s :=
  matrix (fun j i => h.entry i j)

omit [Arcs A] [Reps A S] in
@[zpatch] theorem matrix_map [Finite m] [Finite n]
    {f : X → Matrix m n A} {g : X → A → B}
    (h : ∀ i j, PatchZ (fun x => g x (f x i j)) s) :
    PatchZ (fun x => (f x).map (g x)) s :=
  matrix h

@[zpatch] theorem single [Finite n] [DecidableEq n] [Zero A]
    {f : X → A} (h : PatchZ f s) (i : n) :
    PatchZ (fun x => Pi.single (M := fun _ => A) i (f x)) s := by
  refine pi (fun j => ?_)
  simp only [Pi.single_apply]
  exact h.ite (.const 0) _

@[zpatch] theorem vecCons {k : ℕ} {f : X → A} {g : X → Fin k → A}
    (h : PatchZ f s) (l : PatchZ g s) :
    PatchZ (fun x => Matrix.vecCons (f x) (g x)) s := by
  refine pi (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact l.apply i

@[zpatch] theorem diagonal [Finite n] [DecidableEq n] [Zero A]
    {f : X → n → A} (h : PatchZ f s) :
    PatchZ (fun x => Matrix.diagonal (f x)) s := by
  refine matrix (fun i j => ?_)
  simp only [Matrix.diagonal_apply]
  exact (h.apply i).ite (.const 0) _

@[zpatch] theorem diag [Finite n] {f : X → Matrix n n A} (h : PatchZ f s) :
    PatchZ (fun x => (f x).diag) s :=
  pi fun i => h.entry i i

@[zpatch] theorem submatrix {q : Type} [Finite p] [Finite q]
    {f : X → Matrix m n A} (h : PatchZ f s) (i : p → m) (j : q → n) :
    PatchZ (fun x => (f x).submatrix i j) s :=
  matrix (fun _ _ => h.entry _ _)

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

@[zpatch] theorem trace [Fintype n] {f : X → Matrix n n A} (h : PatchZ f s) :
    PatchZ (fun x => (f x).trace) s :=
  sum (fun i _ => h.entry i i)

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]

@[zpatch] theorem dot [Fintype n] {f g : X → n → A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x ⬝ᵥ g x) s :=
  sum (fun i _ => (h.apply i).mul (k.apply i))

@[zpatch high] theorem matrix_mul [Finite m] [Fintype n] [Finite p]
    {f : X → Matrix m n A} {g : X → Matrix n p A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x * g x) s :=
  matrix fun i j => sum (fun r _ => (h.entry i r).mul (k.entry r j))

@[zpatch] theorem mulVec [Finite m] [Fintype n]
    {f : X → Matrix m n A} {g : X → n → A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x *ᵥ g x) s :=
  pi fun i => (h.row i).dot k

@[zpatch] theorem vecMul [Fintype m] [Finite n]
    {f : X → m → A} {g : X → Matrix m n A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x ᵥ* g x) s :=
  pi fun j => sum (fun i _ => (h.apply i).mul (k.entry i j))

@[zpatch] theorem vecMulVec [Finite m] [Finite n]
    {f : X → m → A} {g : X → n → A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => Matrix.vecMulVec (f x) (g x)) s :=
  matrix fun i j => (h.apply i).mul (k.apply j)

end

section
variable [CommRing A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]
variable [Fintype n] [DecidableEq n] {f : X → Matrix n n A}

@[zpatch] theorem det (h : PatchZ f s) :
    PatchZ (fun x => (f x).det) s := by
  simp only [Matrix.det_apply']
  exact sum fun σ _ => (const _).mul (prod (fun i _ => h.entry (σ i) i))

@[zpatch] theorem adjugate (h : PatchZ f s) :
    PatchZ (fun x => (f x).adjugate) s := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  apply det
  refine matrix fun a b => ?_
  simp only [Matrix.updateRow_apply]
  exact ite (const _) (h.entry _ _) _

end

section
variable [Field A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]
variable [PriceOne A] [PriceMul A] [PriceInv A] [Inv S] [RepsInv A S]
variable [ArcTheory] [GenericTheory] [KModel X]

@[zpatch high] theorem matrix_inv [Fintype n] [DecidableEq n]
    {f : X → Matrix n n A} (h : PatchZ f s) (hne : ∀ x ∈ s, (f x).det ≠ 0) :
    PatchZ (fun x => (f x)⁻¹) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact matrix fun i j => (h.det.inv hne).mul (h.adjugate.entry i j)

end
end

/-! ## Operators in families -/

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup T] [Module ℝ T] [RepsCart B T]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [KCartDiff]

theorem difZ_snd {u : Set (X × A)} {f : X × A → B} {v : X × A → A}
    (hf : PatchZ f u) (hv : PatchZ v u) :
    PatchZ (fun p => difZ (fun y => f (p.1,y)) p.2 (v p)) u :=
  fun _ c m => (hf c m).difZ_snd (hv c m)

theorem iterZ_snd {u : Set (X × A)} {f : X × A → B} {n : ℕ} {v : X → Fin n → A}
    (hf : PatchZ f u) (hv : PatchZ (fun p => v p.1) u) :
    PatchZ (fun p => iterZ n (fun y => f (p.1,y)) p.2 (v p.1)) u := by
  induction n with
  | zero =>
    simpa only [iterZ_zero]
  | succ n ih =>
    simp only [iterZ_succ]
    have ht := ih (v := fun x i => v x i.succ) (pi (fun i => hv.apply i.succ))
    exact ht.difZ_snd (hv.apply 0)

variable [GenericTheory] [KModel X]

@[zpatch] theorem difZ {f : X → A → B} {x v : X → A}
    (hf : PatchZ (Function.uncurry f) (over s x))
    (hx : PatchZ x s) (hv : PatchZ v s) :
    PatchZ (fun t => difZ (f t) (x t) (v t)) s :=
  (hf.difZ_snd hv.pre_over).of_over hx

@[zpatch] theorem iterZ {n : ℕ} {f : X → A → B} {x : X → A} {v : X → Fin n → A}
    (hf : PatchZ (Function.uncurry f) (over s x))
    (hx : PatchZ x s) (hv : PatchZ v s) :
    PatchZ (fun t => iterZ n (f t) (x t) (v t)) s :=
  (hf.iterZ_snd (v := v) hv.pre_over).of_over hx

end

section
variable [KCartDiff] [GenericTheory] [KModel X]

@[zpatch] theorem coeffZ {n : ℕ} {f : X → K → B}
    (hf : PatchZ (Function.uncurry f) (over s (fun _ => 0))) :
    PatchZ (fun t => coeffZ (f t) n) s :=
  (const _).smul (hf.iterZ (const _) (const _))

omit [Arcs A] [Reps A S] in
@[zpatch low] theorem difZ_of_line [AddCommGroup A] [Module K A]
    {f : X → A → B} {x v : X → A}
    (hf : PatchZ (fun p : X × K => f p.1 (x p.1 + p.2 • v p.1))
      (over s (fun _ => 0))) :
    PatchZ (fun t => ZoomCalc.difZ (f t) (x t) (v t)) s := by
  simpa only [difZ_line] using
    difZ (f := fun t a => f t (x t + a • v t)) hf (const 0) (const 1)

end

variable [GenericTheory] [KClose A]

@[zpatch] theorem integralZ [IntegrationTheory] {μ : MeasureZ A} [μ.Finite]
    {f : X → A → B}
    (hf : PatchZ (Function.uncurry f) (s ×ˢ μ.set)) :
    PatchZ (fun x => integralZ μ (f x)) s :=
  fun _ c m =>
    (hf (c.prod μ.compact_set) (Set.prod_mono m .rfl)).integralZ_finite

variable [ArcTheory] [KModel X] [KModel A]

omit [AddCommGroup T] [Module ℝ T] [RepsCart B T] in
theorem operator (D : (A → B) → A → B) {d : ℕ} [WidthOp D d] [LiftOp D]
    {f : X → A → B} {x : X → A}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) :
    PatchZ (fun t => D (f t) (x t)) s :=
  of_over (f := fun p => D (f p.1) p.2) (fun _ c m => (hf c m).op_snd D) hx

variable [KSphCalc] [KSphLift]

@[zpatch] theorem kQderiv {f : X → KS3 → B} {x : X → KS3}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kQderiv i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kQderiv i) hx

@[zpatch] theorem kQderivs {f : X → KS3 → B} {x : X → KS3}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kQderivs i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kQderivs i) hx

@[zpatch] theorem kEderiv {f : X → KESU → B} {x : X → KESU}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kEderiv i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kEderiv i) hx

@[zpatch] theorem kEderivs {f : X → KESU → B} {x : X → KESU}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kEderivs i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kEderivs i) hx

@[zpatch] theorem kRderiv {f : X → KS2 → B} {x : X → KS2}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kRderiv i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kRderiv i) hx

@[zpatch] theorem kRderivs {f : X → KS2 → B} {x : X → KS2}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kRderivs i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kRderivs i) hx

@[zpatch] theorem kDderiv {f : X → (Fin 4 → K) → B} {x : X → (Fin 4 → K)}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kDderiv i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kDderiv i) hx

@[zpatch] theorem kDderivs {f : X → (Fin 4 → K) → B} {x : X → (Fin 4 → K)}
    (hf : PatchZ (Function.uncurry f) (over s x)) (hx : PatchZ x s) (i) :
    PatchZ (fun t => kDderivs i (f t) (x t)) s :=
  hf.operator (SmoothBranching.ADS.kDderivs i) hx

end

/-! ## Geometry -/

section

variable {n : ℕ}

@[zpatch] theorem snoc {f : X → Fin n → A} {g : X → A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => (Fin.snoc (f x) (g x) : Fin (n+1) → A)) s := by
  refine pi (fun i => ?_)
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last]
  | cast i => simpa only [Fin.snoc_castSucc] using h.apply i

@[zpatch] theorem cons {f : X → A} {g : X → Fin n → A}
    (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => (Fin.cons (f x) (g x) : Fin (n+1) → A)) s := by
  refine pi (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact k.apply i

section

variable {a b c d : X → A}

@[zpatch] theorem arr2 (ha : PatchZ a s) (hb : PatchZ b s) :
    PatchZ (fun x => arr2 (a x) (b x)) s :=
  pi (fun _ => ha.ite hb _)

@[zpatch] theorem arr3 (ha : PatchZ a s) (hb : PatchZ b s)
    (hc : PatchZ c s) :
    PatchZ (fun x => arr3 (a x) (b x) (c x)) s :=
  pi (fun _ => ha.ite (hb.ite hc _) _)

@[zpatch] theorem arr4 (ha : PatchZ a s) (hb : PatchZ b s)
    (hc : PatchZ c s) (hd : PatchZ d s) :
    PatchZ (fun x => arr4 (a x) (b x) (c x) (d x)) s :=
  pi (fun _ => ha.ite (hb.ite (hc.ite hd _) _) _)

variable {f g : X → Fin 3 → A} {p : X → Fin 4 → A}

@[zpatch] theorem vecT (h : PatchZ a s) (k : PatchZ f s) :
    PatchZ (fun x => vecT (a x) (f x)) s :=
  h.arr4 (k.apply 0) (k.apply 1) (k.apply 2)

@[zpatch] theorem packQ (h : PatchZ f s) (k : PatchZ a s) :
    PatchZ (fun x => packQ (f x) (a x)) s :=
  arr4 (h.apply 0) (h.apply 1) (h.apply 2) k

@[zpatch] theorem space (h : PatchZ p s) : PatchZ (fun x => space (p x)) s :=
  pi (fun i => h.apply i.succ)

@[zpatch] theorem imQ (h : PatchZ p s) : PatchZ (fun x => imQ (p x)) s :=
  pi (fun i => h.apply i.castSucc)

@[zpatch] theorem reQ (h : PatchZ p s) : PatchZ (fun x => reQ (p x)) s :=
  h.apply 3

variable [Ring A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [IsScalarTower K A A] [SMulCommClass K A A]

@[zpatch] theorem cross3 (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => cross3 (f x) (g x)) s := by
  unfold SmoothBranching.ADS.cross3
  zpatch [h,k]

end

section
variable {p q : X → Fin 4 → K}

@[zpatch] theorem kmulQ (h : PatchZ p s) (k : PatchZ q s) :
    PatchZ (fun x => kmulQ (p x) (q x)) s := by
  unfold SmoothBranching.ADS.kmulQ
  zpatch [h,k]

@[zpatch] theorem kconjQ (h : PatchZ p s) : PatchZ (fun x => kconjQ (p x)) s :=
  h.imQ.neg.packQ h.reQ

end

variable {q : X → KSph n} {f : X → Fin n → K}

@[zpatch] theorem ksph_val (h : PatchZ q s) : PatchZ (fun x => (q x).val) s :=
  fun _ c m => (h c m).ksph_val

theorem ksph (h : PatchZ (fun x => (q x).val) s) : PatchZ q s :=
  fun _ c m => smoothZ_ksph_iff.mpr (h c m)

@[zpatch] theorem denom (h : PatchZ q s) (b : Bool) :
    PatchZ (fun x => KSph.denom b (q x)) s :=
  (const 1).add ((const (KSph.sign b)).mul (h.ksph_val.apply _))

@[zpatch] theorem kCylMap {p : X → KCyl} (h : PatchZ p s) :
    PatchZ (fun x => kCylMap (p x)) s :=
  h.fst.vecT h.snd.ksph_val

@[zpatch] theorem spatialBlock {p : X → Matrix (Fin 3) (Fin 3) K} (h : PatchZ p s) :
    PatchZ (fun x => KESU.spatialBlock (p x)) s := by
  unfold KESU.spatialBlock
  zpatch [h]

section
variable [GenericTheory] [ArcTheory] [KModel X]

@[zpatch] theorem stereo (h : PatchZ q s) (b : Bool)
    (hn : ∀ x ∈ s, KSph.denom b (q x) ≠ 0) :
    PatchZ (fun x => KSph.stereo b (q x)) s :=
  pi (fun i => ((h.denom b).inv hn).mul (h.ksph_val.apply i.castSucc))

@[zpatch] theorem factor (h : PatchZ f s) : PatchZ (fun x => KSph.factor (f x)) s :=
  (const 2).div ((const 1).add (h.dot h)) (fun _ _ => (KSph.one_add_dot_pos _).ne')

@[zpatch] theorem unstereo (h : PatchZ f s) (b : Bool) :
    PatchZ (fun x => KSph.unstereo b (f x)) s := by
  apply ksph
  simp only [KSph.unstereo_val]
  exact (h.factor.smul h).snoc ((const _).mul (h.factor.sub (const 1)))

variable {p : X → Fin 4 → K}

@[zpatch] theorem kesu_stereo {f : X → KESU} (h : PatchZ f s)
    (hn : ∀ x ∈ s, 1 + KESU.z (f x) ≠ 0) :
    PatchZ (fun x => KESU.stereo (f x)) s := by
  refine h.fst.vecT (h.snd.stereo true fun x hx => ?_)
  change 1 + 1 * KESU.z (f x) ≠ 0
  simpa only [one_mul] using hn x hx

@[zpatch] theorem kesu_unstereo (h : PatchZ p s) :
    PatchZ (fun x => KESU.unstereo (p x)) s :=
  (h.apply 0).pair (h.space.unstereo true)

@[zpatch] theorem kZ (h : PatchZ p s) : PatchZ (fun x => kZ (p x)) s :=
  h.space.factor.sub (const 1)

@[zpatch] theorem kBg (h : PatchZ p s) : PatchZ (fun x => kBg (p x)) s := by
  unfold SmoothBranching.ADS.kBg
  zpatch [h]

end

variable [KGeom]

section
variable [GenericTheory] [KModel X]

@[zpatch] theorem krad (h : PatchZ f s) (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => krad (f x)) s :=
  fun _ c m => (h c m).krad c (fun _ hx => hn _ (m hx))

@[zpatch] theorem toSph {f : X → Fin (n+1) → K} (h : PatchZ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => KSph.toSph (f x)) s :=
  fun _ c m => (h c m).toSph c (fun _ hx => hn _ (m hx))

end

omit [KGeom] in
theorem post_tight [KClose A] [KClose B] {f : X → A} {g : A → B}
    (h : PatchZ f s) (k : TightZ g) :
    PatchZ (fun x => g (f x)) s :=
  h.post k.lifts_univ k.hol_univ

@[zpatch high] theorem ksph_neg (h : PatchZ q s) : PatchZ (fun x => -q x) s :=
  h.post_tight (tightZ_ksph_neg n)

section
variable {f g : X → KS3}

@[zpatch high] theorem ks3_mul (h : PatchZ f s) (k : PatchZ g s) :
    PatchZ (fun x => f x * g x) s :=
  (h.pair k).post_tight tightZ_ks3_mul

@[zpatch high] theorem ks3_inv (h : PatchZ f s) :
    PatchZ (fun x => (f x)⁻¹) s :=
  h.post_tight tightZ_ks3_inv

@[zpatch] theorem ks3_z (h : PatchZ f s) :
    PatchZ (fun x => KS3.z (f x)) s :=
  h.post_tight tightZ_ks3_z

@[zpatch] theorem xyz (h : PatchZ f s) :
    PatchZ (fun x => KS3.xyz (f x)) s :=
  h.post_tight tightZ_xyz

@[zpatch] theorem ks3_mirror (h : PatchZ f s) :
    PatchZ (fun x => KS3.mirror (f x)) s :=
  h.post_tight tightZ_ks3_mirror

@[zpatch] theorem ks3_rotate (h : PatchZ f s) :
    PatchZ (fun x => KS3.rotate (f x)) s :=
  h.post_tight tightZ_ks3_rotate

@[zpatch] theorem kQframe (h : PatchZ f s) (i) :
    PatchZ (fun x => kQframe i (f x)) s :=
  h.post_tight (tightZ_kQframe i)

end

section
variable {f : X → KS2}

@[zpatch] theorem equator (h : PatchZ f s) :
    PatchZ (fun x => KS3.equator (f x)) s :=
  h.post_tight tightZ_equator

@[zpatch] theorem kRframe (h : PatchZ f s) (i) :
    PatchZ (fun x => kRframe i (f x)) s :=
  h.post_tight (tightZ_kRframe i)

@[zpatch] theorem ks2_rotate {p : X → KS3} (h : PatchZ p s) (k : PatchZ f s) :
    PatchZ (fun x => KS2.rotate (p x) (f x)) s :=
  (h.pair k).post_tight tightZ_ks2_rotate

end

section
variable {f : X → KESU}

@[zpatch] theorem kesu_z (h : PatchZ f s) :
    PatchZ (fun x => KESU.z (f x)) s :=
  h.post_tight tightZ_kesu_z

@[zpatch] theorem kesu_mirror (h : PatchZ f s) :
    PatchZ (fun x => KESU.mirror (f x)) s :=
  h.post_tight tightZ_kesu_mirror

@[zpatch] theorem kesu_opposite (h : PatchZ f s) :
    PatchZ (fun x => KESU.opposite (f x)) s :=
  h.post_tight tightZ_kesu_opposite

@[zpatch] theorem kesu_inversion (h : PatchZ f s) :
    PatchZ (fun x => KESU.inversion (f x)) s :=
  h.post_tight tightZ_kesu_inversion

@[zpatch] theorem mirrorRot (h : PatchZ f s) :
    PatchZ (fun x => KESU.mirrorRot (f x)) s :=
  h.post_tight tightZ_mirrorRot

@[zpatch] theorem kEframe (h : PatchZ f s) (i) :
    PatchZ (fun x => kEframe i (f x)) s :=
  h.post_tight (tightZ_kEframe i)

@[zpatch] theorem kesu_shift {p : X → K} (h : PatchZ p s) (k : PatchZ f s) :
    PatchZ (fun x => KESU.shift (p x) (f x)) s :=
  (h.pair k).post_tight tightZ_kesu_shift

end

end

end PatchZ

theorem TightZ.patchZ {X A R S : Type} [Reps X R] [Arcs X] [KClose X]
    [Reps A S] [Arcs A] [KClose A]
    {f : X → A} {s : Set X} (h : TightZ f s) : PatchZ f s :=
  h.smoothZ.patchZ

/-! ## Lifting over a noncompact domain -/

section

variable {X R A S : Type} [Reps X R] [Reps A S] [KClose X]
variable {s : Set X} {t : Set A} {f : X → A}

/-- Any bounded part of the set fits inside a compact subset. -/
@[expose] def CroppedZ (s : Set X) : Prop :=
  ∀ r (x : X), ∃ t, CompactZ t ∧ t ⊆ s ∧ s ∩ kBall r x ⊆ t

omit [Zoom] in
theorem ZoomCalc.CompactZ.croppedZ (h : CompactZ s) : CroppedZ s :=
  fun _ _ => ⟨_, h, .rfl, Set.inter_subset_left⟩

variable [GenericTheory]

omit [Zoom] in
theorem CroppedZ.prod [KClose A] (h : CroppedZ s) (k : CroppedZ t) : CroppedZ (s ×ˢ t) :=
  fun p x =>
    let ⟨_, c, m, l⟩ := h p x.1
    let ⟨_, c', m', l'⟩ := k p x.2
    ⟨_, c.prod c', Set.prod_mono m m', fun _ hy =>
      let ⟨a,b⟩ := mem_kBall_prod.mp hy.2
      ⟨l ⟨hy.1.1, a⟩, l' ⟨hy.1.2, b⟩⟩⟩

variable [KModel X]

theorem CroppedZ.univ : CroppedZ (Set.univ : Set X) :=
  fun p x =>
    let ⟨_, c, l⟩ := KModel.has_crop p (.singleton x)
    ⟨_, c, Set.subset_univ _, fun _ hy => l ⟨x, rfl, hy.2⟩⟩

theorem CroppedZ.liftsOn (hs : CroppedZ s)
    (h : ∀ ⦃u⦄, CompactZ u → u ⊆ s → LiftsOn f u) : LiftsOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact h .empty .rfl
  obtain ⟨d, hd, _, e⟩ := KModel.has_dist X
  have l : LiftsOn (fun y => d (y,x)) s := (LiftsOn.id.pair (.const x)).post hd
  refine LiftsOn.of_price_comp l (fun p => ?_)
  obtain ⟨q,hq⟩ := exists_lt p
  obtain ⟨_,c,m,b⟩ := hs q x
  exact (h c m).mono (fun _ hy => b ⟨hy.1, _, hq, (e ..).mp hy.2⟩)

variable [Arcs X] [Arcs A]

theorem PatchZ.liftsOn (h : PatchZ f s) (hs : CroppedZ s) : LiftsOn f s :=
  hs.liftsOn (fun _ c m => (h c m).liftsOn)

theorem PatchZ.lifts (h : PatchZ f Set.univ) : Lifts f :=
  h.liftsOn .univ

end

end

/-! ## Optional instance shortcuts

`open scoped ADS.ZFast` to opt in to some shortcut instances for zoom
calculus, targeting performance of the typeclass synthesis needed for
`PatchZ` and differentiation (e.g. with matrix values). They can change
paths to instances; use with canonical instances and where advantageous.
-/

@[expose] public section

noncomputable section

namespace ZFast
open ZoomCalc

variable [Zoom]

local macro "quick " t:term : command =>
  `(@[reducible] scoped instance (priority := 1050) : $t := by infer_instance)

local macro "shape " a:term ", " r:term : command =>
  `(section
      quick Module K $a
      quick Module ℝ $r
      quick KClose $a
      quick Cart $a
      quick RepsCart $a $r
      scoped instance (priority := 1050) [GenericTheory] : KModel $a := by infer_instance
    end)

shape K, ℝ
shape KC, ℂ

variable {m n : Type} [Finite m] [Finite n]

shape (n → K), (n → ℝ)
shape (n → KC), (n → ℂ)
shape (Matrix m n K), (Matrix m n ℝ)
shape (Matrix m n KC), (Matrix m n ℂ)
shape (m → n → K), (m → n → ℝ)
shape (m → n → KC), (m → n → ℂ)

end ZFast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
