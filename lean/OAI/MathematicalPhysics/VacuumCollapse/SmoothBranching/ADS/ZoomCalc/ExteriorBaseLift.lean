module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Lifting

Symbolic calculations should ultimately produce actual witnesses. Our
modeling/representability criterion says that one raw procedure, allowed
to depend on the index but not on external arguments or their sequences
of representatives, models a symbolic operation, over every argument in
its domain and **at every representative**. No regularity of the raw
procedure is required here.

The types of the predicates were introduced in `Shape`: `ModelsOn` talks
about a specific procedure, `LiftsOn` asks for existence. Often all we need
is liftability and its closure properties. But sometimes, to guarantee a
certain uniformity, we use a *fixed* procedure (`Render`).

This file:
* Closure of the model and liftability predicates.
* Renderer for limits. This is a specific uniform choice of a raw
  procedure (not just an existence theorem), given also raw error scales.
* Consequently liftability under uniform limits.
* Detectability and gluing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra
open scoped ComplexConjugate

/-! ## Closure properties -/

variable {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
variable {U V : Set A} {W : Set B} {f f' : A → B} {g g' : Hy (R → S)}

/-- Global model. -/
abbrev Models (f : A → B) (g : Hy (R → S)) : Prop := ModelsOn f g Set.univ

theorem models_iff : Models f g ↔ ∀ ⦃a : A⦄ ⦃x : Hy R⦄, Reads a x → Reads (f a) (g x) :=
  ⟨fun h _ => h (Set.mem_univ _), fun h _ _ => @h _⟩

namespace ModelsOn

theorem reads {a : A} {x : Hy R} (h : ModelsOn f g U) (ha : a ∈ U) (hx : Reads a x) :
    Reads (f a) (g x) :=
  h ha hx

theorem reads_univ {a : A} {x : Hy R} (h : Models f g) (hx : Reads a x) :
    Reads (f a) (g x) :=
  h (Set.mem_univ _) hx

theorem lifts (h : ModelsOn f g U) : LiftsOn f U := ⟨_,h⟩

theorem mono (h : ModelsOn f g U) (hV : V ⊆ U) : ModelsOn f g V :=
  fun _ ha => h (hV ha)

theorem restrict (h : Models f g) (V : Set A) : ModelsOn f g V :=
  h.mono (Set.subset_univ _)

theorem congr (h : ModelsOn f g U) (e : Set.EqOn f f' U) : ModelsOn f' g U :=
  fun _ ha _ hx => (e ha) ▸ h ha hx

theorem congr_raw (h : ModelsOn f g U) (e : Ev (g = g')) : ModelsOn f g' U :=
  fun _ ha _ hx => (h ha hx).congr (e.mono fun e => congrFun e _)

theorem uniq (h : ModelsOn f g U) (h' : ModelsOn f' g U) : Set.EqOn f f' U :=
  fun _ ha => (h ha (.rep _)).uniq (h' ha (.rep _))

theorem id : ModelsOn (fun a => a) (fun x => x) U := fun _ _ _ hx => hx

theorem const {b : B} {y : Hy S} (h : Reads b y) :
    ModelsOn (fun _ => b) (fun _ => y) U := fun _ _ _ _ => h

theorem comp {p : B → C} {q : Hy (S → T)}
    (hp : ModelsOn p q W) (hf : ModelsOn f g U) (h : Set.MapsTo f U W) :
    ModelsOn (fun a => p (f a)) (fun x => q (g x)) U :=
  fun _ ha _ hx => hp (h ha) (hf ha hx)

theorem post {p : B → C} {q : Hy (S → T)}
    (hf : ModelsOn f g U) (hp : Models p q) :
    ModelsOn (fun a => p (f a)) (fun x => q (g x)) U :=
  hp.comp hf (Set.mapsTo_univ ..)

end ModelsOn

namespace LiftsOn

/-- A choice of model. -/
def model (h : LiftsOn f U) : Hy (R → S) := h.choose

theorem models (h : LiftsOn f U) : ModelsOn f h.model U := h.choose_spec

theorem mono (h : LiftsOn f U) (hV : V ⊆ U) : LiftsOn f V :=
  (h.models.mono hV).lifts

theorem restrict (h : Lifts f) (V : Set A) : LiftsOn f V :=
  h.mono (Set.subset_univ _)

theorem congr (h : LiftsOn f U) (e : Set.EqOn f f' U) : LiftsOn f' U :=
  (h.models.congr e).lifts

theorem uniq_model (h : LiftsOn f U) (h' : ModelsOn f' h.model U) : Set.EqOn f f' U :=
  h.models.uniq h'

theorem id : LiftsOn (fun a => a) U := ModelsOn.id.lifts

theorem const (b : B) : LiftsOn (fun _ => b) U := (ModelsOn.const (.rep b)).lifts

theorem comp {p : B → C} (hp : LiftsOn p W) (hf : LiftsOn f U) (h : Set.MapsTo f U W) :
    LiftsOn (fun a => p (f a)) U :=
  (hp.models.comp hf.models h).lifts

theorem post {p : B → C} (hf : LiftsOn f U) (hp : Lifts p) :
    LiftsOn (fun a => p (f a)) U :=
  hp.comp hf (Set.mapsTo_univ ..)

end LiftsOn

/-! ### Lifting through operations -/

namespace LiftsOn

theorem fst {p : A → B × C} (h : LiftsOn p U) : LiftsOn (fun a => (p a).1) U :=
  ⟨fun x => (h.model x).1, fun _ ha _ hx => (h.models ha hx).fst⟩

theorem snd {p : A → B × C} (h : LiftsOn p U) : LiftsOn (fun a => (p a).2) U :=
  ⟨fun x => (h.model x).2, fun _ ha _ hx => (h.models ha hx).snd⟩

theorem pair {j : A → C} (h : LiftsOn f U) (g : LiftsOn j U) :
    LiftsOn (fun a => (f a, j a)) U :=
  ⟨fun x => (h.model x, g.model x), fun _ ha _ hx => (h.models ha hx).pair (g.models ha hx)⟩

section Pi
variable {ι : Type} {D E : ι → Type} [∀ i, Reps (D i) (E i)] {p : A → ∀ i, D i}

theorem apply (h : LiftsOn p U) (i : ι) : LiftsOn (fun a => p a i) U :=
  ⟨fun x => h.model x i, fun _ ha _ hx => (h.models ha hx).apply i⟩

theorem pi (h : ∀ i, LiftsOn (fun a => p a i) U) : LiftsOn p U :=
  ⟨fun x i => (h i).model x, fun _ ha _ hx i => (h i).models ha hx⟩

theorem pi_iff : LiftsOn p U ↔ ∀ i, LiftsOn (fun a => p a i) U :=
  ⟨apply, pi⟩
end Pi

section Group
variable [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]

theorem add (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a + f' a) U :=
  ⟨fun x => h.model x + g.model x, fun _ ha _ hx => (h.models ha hx).add (g.models ha hx)⟩

theorem neg (h : LiftsOn f U) :
    LiftsOn (fun a => -f a) U :=
  ⟨fun x => -h.model x, fun _ ha _ hx => (h.models ha hx).neg⟩

theorem sub (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a - f' a) U :=
  ⟨fun x => h.model x - g.model x, fun _ ha _ hx => (h.models ha hx).sub (g.models ha hx)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A → B}
    (h : ∀ i ∈ s, LiftsOn (f i) U) : LiftsOn (fun a => ∑ i ∈ s, f i a) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Group

theorem mul [Mul B] [Mul S] [RepsMul B S] (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a * f' a) U :=
  ⟨fun x => h.model x * g.model x, fun _ ha _ hx => (h.models ha hx).mul (g.models ha hx)⟩

theorem smul [SMul B C] [SMul S T] [RepsSMul B S C T] {f' : A → C}
    (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a • f' a) U :=
  ⟨fun x => h.model x • g.model x, fun _ ha _ hx => (h.models ha hx).smul (g.models ha hx)⟩

theorem pow [Monoid B] [Monoid S] [RepsMul B S] [RepsOne B S] (h : LiftsOn f U) (n : ℕ) :
    LiftsOn (fun a => f a ^ n) U :=
  ⟨fun x => h.model x ^ n, fun _ ha _ hx => (h.models ha hx).pow n⟩

theorem inv [Inv B] [Inv S] [Zero B] [RepsInv B S] (h : LiftsOn f U) (hne : ∀ a ∈ U, f a ≠ 0) :
    LiftsOn (fun a => (f a)⁻¹) U :=
  ⟨fun x => (h.model x)⁻¹, fun _ ha _ hx => (h.models ha hx).inv (hne _ ha)⟩

theorem div [Field B] [Field S] [RepsMul B S] [RepsInv B S]
    (h : LiftsOn f U) (g : LiftsOn f' U) (hne : ∀ a ∈ U, f' a ≠ 0) :
    LiftsOn (fun a => f a / f' a) U :=
  ⟨fun x => h.model x / g.model x,
    fun _ ha _ hx => (h.models ha hx).div (g.models ha hx) (hne _ ha)⟩

variable [Zoom]

section
variable {f f' : A → K}

theorem abs (h : LiftsOn f U) :
    LiftsOn (fun a => |f a|) U :=
  ⟨fun x => |h.model x|, fun _ ha _ hx => (h.models ha hx).abs⟩

theorem max (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => max (f a) (f' a)) U :=
  ⟨fun x => Max.max (h.model x) (g.model x), fun _ ha _ hx => (h.models ha hx).max (g.models ha hx)⟩

theorem min (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => min (f a) (f' a)) U :=
  ⟨fun x => Min.min (h.model x) (g.model x), fun _ ha _ hx => (h.models ha hx).min (g.models ha hx)⟩

theorem sqrt (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).sqrt) U :=
  ⟨fun x => Real.sqrt (h.model x), fun _ ha _ hx => (h.models ha hx).sqrt⟩

theorem sin (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).sin) U :=
  ⟨fun x => Real.sin (h.model x), fun _ ha _ hx => (h.models ha hx).sin⟩

theorem cos (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).cos) U :=
  ⟨fun x => Real.cos (h.model x), fun _ ha _ hx => (h.models ha hx).cos⟩

theorem phase (h : LiftsOn f U) :
    LiftsOn (fun a => KC.phase (f a)) U :=
  ⟨fun x => Complex.exp (h.model x * Complex.I), fun _ ha _ hx => (h.models ha hx).phase⟩

theorem wave (h : LiftsOn f U) :
    LiftsOn (fun a => KC.wave (f a)) U :=
  ⟨fun x => Complex.exp (Complex.ofReal (2 * Real.pi * h.model x) * Complex.I),
    fun _ ha _ hx => (h.models ha hx).wave⟩

theorem ofK (h : LiftsOn f U) :
    LiftsOn (fun a => KC.ofK (f a)) U :=
  ⟨fun x => Complex.ofReal (h.model x), fun _ ha _ hx => (h.models ha hx).ofK⟩

theorem mk (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => KC.mk (f a) (f' a)) U :=
  ⟨fun x => Complex.mk (h.model x) (g.model x),
    fun _ ha _ hx => (h.models ha hx).mk (g.models ha hx)⟩

end

section
variable {f : A → KC}

theorem re (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).re) U :=
  ⟨fun x => (h.model x).re, fun _ ha _ hx => (h.models ha hx).re⟩

theorem im (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).im) U :=
  ⟨fun x => (h.model x).im, fun _ ha _ hx => (h.models ha hx).im⟩

theorem «conj» (h : LiftsOn f U) :
    LiftsOn (fun a => conj (f a)) U :=
  ⟨fun x => conj (h.model x), fun _ ha _ hx => (h.models ha hx).conj⟩

theorem norm (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).abs) U :=
  ⟨fun x => ‖h.model x‖, fun _ ha _ hx => (h.models ha hx).norm⟩

theorem normSq (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).normSq) U :=
  ⟨fun x => Complex.normSq (h.model x), fun _ ha _ hx => (h.models ha hx).normSq⟩

theorem csqrt (h : LiftsOn f U) (hz : ∀ a ∈ U, 0 < (f a).re) :
    LiftsOn (fun a => (f a).sqrt) U :=
  ⟨fun x => Render.csqrt (h.model x), fun _ ha _ hx => (h.models ha hx).csqrt (hz _ ha)⟩

end

section Cart
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem coord (h : LiftsOn f U) : LiftsOn (fun a => Cart.coord (f a)) U :=
  ⟨fun x => RepsCart.coord (A:=B) (h.model x),
    fun _ ha _ hx => RepsCart.reads_coord.mpr (h.models ha hx)⟩

theorem of_coord (h : LiftsOn (fun a => Cart.coord (f a)) U) : LiftsOn f U := by
  refine ⟨fun x => (RepsCart.coord (A:=B)).symm (h.model x),
    fun _ ha _ hx => RepsCart.reads_coord.mp ?_⟩
  simp only [LinearEquiv.apply_symm_apply]
  exact h.models ha hx

theorem coord_iff : LiftsOn f U ↔ ∀ i, LiftsOn (fun a => Cart.coord (f a) i) U :=
  ⟨fun h => h.coord.apply, fun h => of_coord (pi h)⟩

end Cart

end LiftsOn

private theorem lin_sum {𝕜 ι X Y : Type} [Field 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (e : X ≃ₗ[𝕜] ι → 𝕜) (L : X →ₗ[𝕜] Y) (x : X) :
    ∑ i, e x i • L (e.symm (Pi.single i 1)) = L x := by
  simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

/-- K-linear maps out of Cartesian shapes are liftable. -/
theorem LiftsOn.linear [Zoom]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [AddCommGroup C] [Module K C] [AddCommGroup T] [SMul ℝ T]
    [RepsGroup C T] [RepsSMul K ℝ C T]
    (h : LiftsOn f U) (L : B →ₗ[K] C) : LiftsOn (fun a => L (f a)) U := by
  classical
  let := Fintype.ofFinite (Cart.Index B)
  refine LiftsOn.congr ?_ (fun a _ => lin_sum Cart.coord L (f a))
  exact .sum fun i _ => (h.coord.apply i).smul (.const _)

namespace LiftsOn

variable {m n : Type} {p : A → Matrix m n B}

theorem entry (h : LiftsOn p U) (i : m) (j : n) : LiftsOn (fun a => p a i j) U :=
  ⟨fun x => h.model x i j, fun _ ha _ hx => (h.models ha hx).entry i j⟩

theorem matrix (h : ∀ i j, LiftsOn (fun a => p a i j) U) : LiftsOn p U :=
  ⟨fun x => Matrix.of fun i j => (h i j).model x,
    fun _ ha _ hx i j => (h i j).models ha hx⟩

theorem matMul {l : Type} [Fintype n] [Ring B] [Ring S] [RepsGroup B S] [RepsMul B S]
    {q : A → Matrix n l B} (h : LiftsOn p U) (g : LiftsOn q U) :
    LiftsOn (fun a => p a * q a) U :=
  ⟨fun x => h.model x * g.model x, fun _ ha _ hx => (h.models ha hx).matMul (g.models ha hx)⟩

theorem mulVec [Fintype n] [Ring B] [Ring S] [RepsGroup B S] [RepsMul B S]
    {q : A → n → B} (h : LiftsOn p U) (g : LiftsOn q U) :
    LiftsOn (fun a => (p a).mulVec (q a)) U :=
  ⟨fun x => (h.model x).mulVec (g.model x),
    fun _ ha _ hx => (h.models ha hx).mulVec (g.models ha hx)⟩

end LiftsOn

/-! ## Some non-vector shapes -/

/-- A shape represented via injection into another one. -/
@[expose, instance_reducible] def Reps.inject {X : Type} (f : X → A)
    (hf : Function.Injective f) : Reps X R where
  Reads a x := ZoomCalc.Reads (f a) x
  exists_reads a := ZoomCalc.exists_reads (f a)
  unique h g := hf (h.uniq g)
  congr h g := h.congr g

/-- Subtype with representatives in the ambient raw type. Not a global
instance, since e.g. one might prefer a corresponding subtype of raw. -/
@[expose, instance_reducible] def Reps.subtype (P : A → Prop) : Reps (Subtype P) R :=
  .inject _ Subtype.val_injective

/-- Constant representation (standard values only). -/
@[expose, instance_reducible] def Reps.standard (X : Type) : Reps X X where
  Reads a x := Ev (x = a)
  exists_reads a := ⟨a,.of_forall rfl⟩
  unique h g := ev_const.mp ((h.and g).mono fun e => e.1.symm.trans e.2)
  congr h g := (h.and g).mono fun e => e.2.symm.trans e.1

instance : Reps Unit Unit where
  Reads _ _ := True
  exists_reads _ := ⟨(),trivial⟩
  unique _ _ := rfl
  congr _ _ := trivial

instance : Reps Bool Bool := .standard _
instance {n : ℕ} : Reps (Fin n) (Fin n) := .standard _

theorem Reads.unit {a : Unit} {x : Hy Unit} : Reads a x := trivial
theorem Reads.bool (b : Bool) : Reads b b := Ev.of_forall rfl
theorem Reads.fin {n : ℕ} (i : Fin n) : Reads i i := Ev.of_forall rfl

theorem Reads.index {n : ℕ} {f : Fin n → A} {g : Hy (Fin n → R)}
    {i : Fin n} {j : Hy (Fin n)}
    (hf : Reads f g) (hi : Reads i j) : Reads (f i) (g j) :=
  (hf.apply i).congr ((show Ev (j = i) from hi).mono fun e => congrArg _ e.symm)

theorem LiftsOn.index {n : ℕ} {p : A → Fin n → B} {i : A → Fin n}
    (hp : LiftsOn p U) (hi : LiftsOn i U) : LiftsOn (fun a => p a (i a)) U :=
  ⟨fun x => hp.model x (hi.model x),
    fun _ ha _ hx => (hp.models ha hx).index (hi.models ha hx)⟩

/-! ## A raw renderer for limits

At the raw level, how can we choose an output representing the limit of a
sequence? Use the given rates to specify simultaneous constraints. No matter
how demanding, each initial finite segment has a raw solution (eventually).
Pointwise try to satisfy as many as possible; anything returned by this method
will itself represent the desired value.

We first do this for scalars, then use arbitrary coordinates on the raw side.
We want the *same* renderer whenever the raw vector space is the same,
regardless of price/reps/chart/etc.
-/

namespace Render

section Pick

variable {X : Type*} [Nonempty X]

private theorem exists_pick (len : ℕ) (P : ℕ → X → Prop) :
    ∃ x : X, ∀ n, n < len → (∃ y, ∀ k ≤ n, P k y) → P n x := by
  classical
  let Q (n : ℕ) := ∃ x, ∀ k < n, P k x
  have hz : Q 0 := ⟨Classical.ofNonempty, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨x,hx⟩ := Nat.findGreatest_spec (P:=Q) (Nat.zero_le len) hz
  refine ⟨x, fun n hn ⟨y,h⟩ => hx n ?_⟩
  exact Nat.le_findGreatest (m:=n+1) hn ⟨y, fun _ hk => h _ (Nat.le_of_lt_succ hk)⟩

/-- Try for the longest initial segment up to the given length. -/
def pick (len : ℕ) (P : ℕ → X → Prop) : X := (exists_pick len P).choose

theorem pick_spec {len : ℕ} {P : ℕ → X → Prop} {n : ℕ} (hn : n < len)
    (h : ∃ y, ∀ k ≤ n, P k y) : P n (pick len P) :=
  (exists_pick len P).choose_spec _ hn h

theorem pick_ev {len : Hy ℕ} {P : Hy (ℕ → X → Prop)} (hl : ∀ n : ℕ, Ev (n < len))
    (h : ∀ n, Ev (∃ y, ∀ k ≤ n, P k y)) (n : ℕ) : Ev (P n (pick len P)) := by
  filter_upwards [hl n, h n] with i hn h
  exact pick_spec hn h

end Pick

private def scalar (slack : ℝ) (radius : ℕ → ℝ) (seq : ℕ → ℝ) : ℝ :=
  pick ⌊|slack⁻¹|⌋₊ (fun n x => |seq n - x| < |radius n / slack|)

-- Implementing coordinates on raw spaces, arbitrary but fixed.

private structure Chart (R : Type) [AddCommGroup R] [Module ℝ R] where
  Index : Type
  finite : Finite Index
  coord : R ≃ₗ[ℝ] Index → ℝ

attribute [local instance] Chart.finite

variable [AddCommGroup R] [Module ℝ R]

private def Chart.limit (c : Chart R) (slack : ℝ) (radius : ℕ → ℝ) (seq : ℕ → R) : R :=
  c.coord.symm fun i => scalar slack radius (fun n => c.coord (seq n) i)

open Classical in
/-- Limit renderer. The raw `slack` must have a positive exact price; we use
it to bound the number of constraints to try for, and its inverse as a slack
factor in tolerance checks. Each `radius n` must have exact price lower-bounding
the price of the error of `seq n`, these prices unbounded. -/
def limit (slack : ℝ) (radius : ℕ → ℝ) (seq : ℕ → R) : R :=
  if h : Nonempty (Chart R) then
    (Classical.choice h).limit slack radius seq else 0

variable [Zoom]

-- Price on raw scalar sequences and coordinate change.

private def Bound (p : ℝ) (x : Hy ℝ) : Prop :=
  ∃ a : K, Reads a x ∧ Price p a

namespace Bound

variable {p q : ℝ} {x y : Hy ℝ}

private theorem mono (h : Bound p x) (hle : q ≤ p) : Bound q x :=
  let ⟨_,hx,g⟩ := h
  ⟨_,hx,g.mono hle⟩

private theorem sub (h : Bound p x) (g : Bound p y) : Bound p (x-y) :=
  let ⟨_,hx,h⟩ := h
  let ⟨_,hy,g⟩ := g
  ⟨_,hx.sub hy,h.sub g⟩

private theorem smul_const (h : Bound p x) (c : ℝ) : Bound p (x • c) :=
  let ⟨_,hx,h⟩ := h
  ⟨_,hx.mul (.real c), by simpa only [add_zero] using h.mul (.real c)⟩

private theorem of_abs (h : Bound p y) (hle : Ev (|x| < |y|)) : Bound p x := by
  obtain ⟨_,hy,h⟩ := h
  have hle' := hle.mono le_of_lt
  obtain ⟨a,hx⟩ := (hy.moderate.of_bound (.of_abs_le hle')).exists_value
  exact ⟨a,hx,h.of_abs_le (hx.abs.le hy.abs hle')⟩

private theorem flat_iff : Flat x ↔ ∀ p, Bound p x := by
  refine ⟨fun h _ => ⟨0,reads_zero_iff.mpr h,.zero⟩, fun h => ?_⟩
  obtain ⟨a,hx,_⟩ := h 0
  refine hx.flat_iff.mpr (zero_of_price fun p => ?_)
  obtain ⟨_,hx',g⟩ := h p
  exact hx'.uniq hx ▸ g

private theorem sum {ι : Type} [Fintype ι] {x : Hy (ι → ℝ)}
    (h : ∀ i, Bound p (x i)) : Bound p (∑ i, x i) := by
  choose a ha hp using h
  exact ⟨∑ i, a i, Reads.sum (g:=x) (fun i _ => ha i), Price.sum (fun i _ => hp i)⟩

private theorem lin {ι : Type} [Finite ι] (e : R ≃ₗ[ℝ] ι → ℝ) {x : Hy R}
    (h : ∀ i, Bound p (e x i)) (L : R →ₗ[ℝ] ℝ) : Bound p (L x) := by
  classical
  let := Fintype.ofFinite ι
  have hh := sum (x:=fun i => e x i • L (e.symm (Pi.single i 1))) fun i => (h i).smul_const _
  simpa only [lin_sum] using hh

private theorem change {ι κ : Type} [Finite ι]
    (e : R ≃ₗ[ℝ] ι → ℝ) (d : R ≃ₗ[ℝ] κ → ℝ)
    {x : Hy R} (h : ∀ i, Bound p (e x i)) (j : κ) : Bound p (d x j) :=
  lin e h ((LinearMap.proj j).comp d.toLinearMap)

end Bound

variable {slack : Hy ℝ} {radius : Hy (ℕ → ℝ)}
variable {d : ℝ} {s : K} {p : ℕ → ℝ} {r : ℕ → K}

open Filter in
private theorem scalar_spec (hs : Reads s slack) (hd : ExactPrice d s) (hpos : 0 < d)
    (hr : ∀ n, Reads (r n) (radius n)) (hp : ∀ n, ExactPrice (p n) (r n))
    (hub : ∀ q, ∃ n, q ≤ p n)
    {seq : Hy (ℕ → ℝ)} {x : Hy ℝ} (h : ∀ n, Bound (p n) (seq n - x)) :
    Flat (scalar slack radius seq - x) := by
  let len : Hy ℕ := ⌊|slack⁻¹|⌋₊
  let P : Hy (ℕ → ℝ → Prop) := fun n y => |seq n - y| < |radius n / slack|
  have hlen (n : ℕ) : Ev (n < len) := by
    have lt := ((Price.natCast (n+1) (A:=K)).high (neg_lt_zero.mpr hpos)).abs_lt hd.inv.low
    exact ((Reads.natCast (n+1)).ev_lt (hs.inv hd.ne_zero).abs
      ((le_abs_self _).trans_lt lt)).mono fun e => Nat.le_floor e.le
  have hr' (n : ℕ) := (hr n).div hs hd.ne_zero
  have hp' (n : ℕ) := (hp n).div hd
  have hx (n : ℕ) : Ev (P n x) := by
    obtain ⟨_,hax,g⟩ := h n
    exact hax.abs.ev_lt (hr' n).abs ((g.high (sub_lt_self _ hpos)).abs_lt (hp' n).low)
  have hy : ∀ n, Ev (P n (scalar slack radius seq)) := by
    refine pick_ev (P:=P) hlen fun n => ?_
    have hn : Ev (∀ k ≤ n, P k x) :=
      (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => hx k
    exact hn.mono fun e => ⟨_,e⟩
  refine Bound.flat_iff.mpr fun q => ?_
  obtain ⟨n,hn⟩ := hub (q+d)
  have gx := (h n).mono ((le_add_of_nonneg_right hpos.le).trans hn)
  have gy : Bound q (seq n - scalar slack radius seq) :=
    Bound.of_abs (y:=radius n / slack)
      ⟨_,hr' n,(hp' n).price.mono (le_sub_iff_add_le.mpr hn)⟩ (hy n)
  simpa only [sub_sub_sub_cancel_left] using gx.sub gy

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R]

/-- Limit renderer theorem. All standard sequence values must have known
error bounds with unbounded prices; nonstandard behavior is immaterial. -/
theorem limit_reads (hs : Reads s slack) (hd : ExactPrice d s) (hpos : 0 < d)
    (hr : ∀ n, Reads (r n) (radius n)) (hp : ∀ n, ExactPrice (p n) (r n))
    (hub : ∀ q, ∃ n, q ≤ p n)
    {seq : Hy (ℕ → R)} {f : ℕ → A} {a : A}
    (hf : ∀ n, Reads (f n) (seq n)) (herr : ∀ n, Price (p n) (f n - a)) :
    Reads a (limit slack radius seq) := by
  let e := RepsCart.coord (A:=A) (R:=R)
  have hc : Nonempty (Chart R) := ⟨⟨_,inferInstance,e⟩⟩
  let c := Classical.choice hc
  simp only [limit, dite_eq_left hc]
  obtain ⟨x,hx⟩ := exists_reads a
  have h (n : ℕ) (i : Cart.Index A) : Bound (p n) (e (seq n - x) i) :=
    ⟨_, RepsCart.reads_iff.mp ((hf n).sub hx) i, Cart.price_iff.mp (herr n) i⟩
  have h' (n : ℕ) (j : c.Index) : Bound (p n) (c.coord (seq n) j - c.coord x j) := by
    simpa only [map_sub, Pi.sub_apply] using Bound.change e c.coord (x:=seq n - x) (h n) j
  let y : Hy R := c.limit slack radius seq
  have g (j : c.Index) : Flat (c.coord (y-x) j) := by
    simp only [map_sub, Pi.sub_apply, y, Chart.limit, LinearEquiv.apply_symm_apply]
    exact scalar_spec hs hd hpos hr hp hub (fun n => h' n j)
  change Reads a y
  refine RepsCart.reads_iff.mpr fun i => (RepsCart.reads_iff.mp hx i).of_flat ?_
  refine Bound.flat_iff.mpr fun q => ?_
  have g' := Bound.change c.coord e (x:=y-x)
    (fun j => Bound.flat_iff.mp (g j) q) i
  simpa only [map_sub, Pi.sub_apply] using g'

/-- Version with the standard slack and pure-power error radii. -/
theorem limit_reads_basic (hub : ∀ q, ∃ n, q ≤ p n)
    {seq : Hy (ℕ → R)} {f : ℕ → A} {a : A}
    (hf : ∀ n, Reads (f n) (seq n)) (herr : ∀ n, Price (p n) (f n - a)) :
    Reads a (limit (stepR 1) (fun n => stepR (p n)) seq) :=
  limit_reads (.mon 1) (.mon 1) one_pos (fun n => .mon (p n)) (fun _ => .mon _) hub hf herr

end Render

section

variable [Zoom] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Liftability is preserved by uniform limits, on any domain. -/
theorem LiftsOn.limit (h : ∀ p : ℝ, ∃ g : A → B, LiftsOn g U ∧ ∀ a ∈ U, Price p (g a - f a)) :
    LiftsOn f U := by
  choose seq hs herr using (fun n : ℕ => h n)
  refine ⟨fun x => Render.limit (stepR 1) (fun n => stepR n) (fun n => (hs n).model x),
    fun a ha _ hx => ?_⟩
  have hub (q : ℝ) : ∃ n : ℕ, q ≤ n :=
    let ⟨_,hn⟩ := exists_nat_gt q
    ⟨_,hn.le⟩
  exact Render.limit_reads_basic hub (f:=fun n => seq n a)
    (fun n => (hs n).models ha hx) (fun n => herr n a ha)

end

/-! ## Detectable predicates

A useful complementary criterion: a **predicate** on symbolic inputs can be
"open" in the following sense. Relative to the domain and on *every* tuple of
representatives, it's detected by the success of at least one in a countable
list of raw tests. Thus a countable union of internal sets.

Uses:
* Gluing across a countable open cover.
* Quantifying over compact sets (sets represented by internal sets).
* Characterizing scalar liftability via openness of strict sub/supergraphs.
-/

/-- Detectable on `U`, by countably many raw tests on representatives. -/
@[expose] def DetectOn (U : Set A) (P : A → Prop) : Prop :=
  ∃ d : Hy (ℕ → R → Prop),
    ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → (P a ↔ ∃ n, Ev (d n x))

variable {ι : Type*} {P Q : A → Prop}

namespace DetectOn

theorem mono (h : DetectOn U P) (hv : V ⊆ U) : DetectOn V P :=
  let ⟨_, h⟩ := h
  ⟨_, fun _ ha => h (hv ha)⟩

theorem congr (h : DetectOn U P) (e : ∀ a ∈ U, P a ↔ Q a) : DetectOn U Q :=
  let ⟨_, h⟩ := h
  ⟨_, fun _ ha _ hx => (e _ ha).symm.trans (h ha hx)⟩

theorem comp {Q : B → Prop} (h : DetectOn W Q) (hf : LiftsOn f U) (hm : Set.MapsTo f U W) :
    DetectOn U (fun a => Q (f a)) :=
  let ⟨d,h⟩ := h
  ⟨fun n x => d n (hf.model x), fun _ ha _ hx => h (hm ha) (hf.models ha hx)⟩

theorem const (p : Prop) : DetectOn U (fun _ => p) :=
  ⟨fun _ _ => p, fun _ _ _ _ => by simp only [ev_const, exists_const]⟩

theorem of_tests [Countable ι] (d : Hy (ι → R → Prop))
    (h : ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → (P a ↔ ∃ i, Ev (d i x))) :
    DetectOn U P := by
  rcases isEmpty_or_nonempty ι with hemp|hne
  · refine (const False).congr fun a ha => ?_
    exact iff_of_false not_false (fun p => isEmptyElim ((h ha (.rep a)).mp p).choose)
  · obtain ⟨e,he⟩ := exists_surjective_nat ι
    exact ⟨fun n => d (e n), fun _ ha _ hx => (h ha hx).trans he.exists⟩

theorem or (h : DetectOn U P) (g : DetectOn U Q) :
    DetectOn U (fun a => P a ∨ Q a) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  refine ⟨fun n x => d n x ∨ e n x, fun _ ha _ hx => ?_⟩
  simp only [h ha hx, g ha hx, ev_or, exists_or]

theorem exists_countable [Countable ι] {p : ι → A → Prop} (h : ∀ i, DetectOn U (p i)) :
    DetectOn U (fun a => ∃ i, p i a) := by
  choose d hd using h
  refine of_tests (ι:=ι × ℕ) (fun i => d i.1 i.2) fun _ ha _ hx => ?_
  simp only [Prod.exists, hd _ ha hx]

theorem and_then (h : DetectOn U P) (g : DetectOn {a ∈ U | P a} Q) :
    DetectOn U (fun a => P a ∧ Q a) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  refine of_tests (ι:=ℕ × ℕ) (fun i x => d i.1 x ∧ e i.2 x) fun _ ha _ hx => ?_
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨m,hm⟩ := (h ha hx).mp hp
    obtain ⟨n,hn⟩ := (g ⟨ha,hp⟩ hx).mp hq
    exact ⟨(m,n),hm.and hn⟩
  · rintro ⟨i,hi⟩
    have hp := (h ha hx).mpr ⟨i.1,hi.left⟩
    exact ⟨hp,(g ⟨ha,hp⟩ hx).mpr ⟨i.2,hi.right⟩⟩

theorem and (h : DetectOn U P) (g : DetectOn U Q) :
    DetectOn U (fun a => P a ∧ Q a) :=
  h.and_then (g.mono fun _ ha => ha.1)

open Filter in
theorem forall_finite [Finite ι] {p : ι → A → Prop} (h : ∀ i, DetectOn U (p i)) :
    DetectOn U (fun a => ∀ i, p i a) := by
  choose d hd using h
  refine of_tests (ι:=ι → ℕ) (fun n x => ∀ i, d i (n i) x) fun _ ha _ hx => ?_
  simp only [hd _ ha hx, Ev, eventually_all, Classical.skolem]

section Order
variable [Zoom] {f g : A → K}

theorem lt (hf : LiftsOn f U) (hg : LiftsOn g U) :
    DetectOn U (fun a => f a < g a) := by
  refine ⟨fun n x => hf.model x + stepR n < hg.model x, fun a ha x hx => ?_⟩
  dsimp only
  rw [(hf.models ha hx).ev_lt_iff (hg.models ha hx)]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨n,hn⟩ := exists_nat_gt p
    exact ⟨n, ((stepR_lt hn).and hp).mono fun e => (add_lt_add_right e.1 _).trans e.2⟩
  · rintro ⟨_,h⟩
    exact ⟨_,h⟩

theorem neK (hf : LiftsOn f U) (hg : LiftsOn g U) :
    DetectOn U (fun a => f a ≠ g a) :=
  ((lt hf hg).or (lt hg hf)).congr fun _ _ => ne_iff_lt_or_gt.symm

theorem highK (hf : LiftsOn f U) (p : ℝ) :
    DetectOn U (fun a => High p (f a)) := by
  let I := {q : ℚ // p < q}
  refine (exists_countable (p:=fun q : I => fun a => |f a| < mon q.1)
    (fun _ => lt hf.abs (.const _))).congr fun a _ => ?_
  constructor
  · rintro ⟨q,h⟩
    exact (Price.of_mon h.le).high q.property
  · rintro ⟨_,hr,h⟩
    obtain ⟨q,hp,hq⟩ := exists_rat_btwn hr
    exact ⟨⟨q,hp⟩,(h.high hq).abs_lt_mon⟩

theorem not_priceK (hf : LiftsOn f U) (p : ℝ) :
    DetectOn U (fun a => ¬ Price p (f a)) := by
  let I := {q : ℚ // (q:ℝ) < p}
  refine (exists_countable (p:=fun q : I => fun a => mon q.1 < |f a|)
    (fun _ => lt (.const _) hf.abs)).congr fun a _ => ?_
  constructor
  · rintro ⟨q,h⟩ g
    exact h.asymm (g.high q.property).abs_lt_mon
  · intro h
    obtain ⟨_,hr,h⟩ := not_price_iff.mp h
    obtain ⟨q,hq,hp⟩ := exists_rat_btwn hr
    exact ⟨⟨q,hp⟩,h.mon_lt_abs hq⟩

end Order

section Cart
variable [Zoom] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem high (hf : LiftsOn f U) (p : ℝ) : DetectOn U (fun a => High p (f a)) :=
  (forall_finite (fun i => highK (hf.coord.apply i) p)).congr fun _ _ => Cart.high_iff.symm

theorem not_price (hf : LiftsOn f U) (p : ℝ) : DetectOn U (fun a => ¬ Price p (f a)) :=
  (exists_countable (fun i => not_priceK (hf.coord.apply i) p)).congr fun _ _ => by
    rw [Cart.price_iff, not_forall]

theorem ne (hf : LiftsOn f U) (hg : LiftsOn f' U) :
    DetectOn U (fun a => f a ≠ f' a) :=
  (exists_countable (fun i => neK (hf.coord.apply i) (hg.coord.apply i))).congr fun _ _ =>
    not_forall.symm.trans (not_congr (funext_iff.symm.trans Cart.coord.injective.eq_iff))

end Cart

/-! ### Quantifying over compact sets -/

open Filter in
theorem tests_mono (h : DetectOn U P) :
    ∃ d : Hy (ℕ → R → Prop),
      (∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → (P a ↔ ∃ n, Ev (d n x))) ∧
      ∀ [UIdx], ∀ x, Monotone (fun n => d n x) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨fun n x => ∃ k ≤ n, d k x, fun a ha x hx => ?_, ?_⟩
  · rw [hd ha hx]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n,h.mono fun e => ⟨n,le_rfl,e⟩⟩
    · rintro ⟨n,h⟩
      by_contra hn
      have h' : Ev (∀ k ≤ n, ¬ d k x) :=
        (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ =>
          ev_not.mpr fun e => hn ⟨k,e⟩
      obtain ⟨i,⟨k,hk,e⟩,g⟩ := (h.and h').exists_point
      exact g k hk e
  · rintro _ _ _ _ le ⟨k,hk,e⟩
    exact ⟨k,hk.trans le,e⟩

section Compact
variable {P : A × B → Prop}

theorem forall_compact (h : DetectOn (U ×ˢ W) P) (w : Hy (Set S))
    (sound : ∀ y : Hy S, Ev (y ∈ w) → ∃ b ∈ W, Reads b y)
    (complete : ∀ b ∈ W, ∃ y : Hy S, Reads b y ∧ Ev (y ∈ w)) :
    DetectOn U (fun a => ∀ b ∈ W, P (a,b)) := by
  obtain ⟨d,hd,hm⟩ := h.tests_mono
  refine ⟨fun n x => ∀ y ∈ w, d n (x,y), fun a ha x hx => ?_⟩
  constructor
  · intro hp
    refine uniformize (fun n y => y ∈ w → d n (x,y))
      (.of_forall fun _ _ _ le hn hw => hm _ le (hn hw)) ?_
    intro y
    by_cases hw : Ev (y ∈ w)
    · obtain ⟨b,hb,hy⟩ := sound y hw
      obtain ⟨n,hn⟩ := (hd ⟨ha,hb⟩ (hx.pair hy)).mp (hp b hb)
      exact ⟨n,ev_imp.mpr fun _ => hn⟩
    · exact ⟨0,ev_imp.mpr fun h => (hw h).elim⟩
  · rintro ⟨n,hn⟩ b hb
    obtain ⟨y,hy,hw⟩ := complete b hb
    exact (hd ⟨ha,hb⟩ (hx.pair hy)).mpr ⟨n,(hn.and hw).mono fun e => e.1 _ e.2⟩

theorem exists_compact (h : DetectOn (U ×ˢ W) P) (w : Hy (Set S))
    (sound : ∀ y : Hy S, Ev (y ∈ w) → ∃ b ∈ W, Reads b y)
    (complete : ∀ b ∈ W, ∃ y : Hy S, Reads b y ∧ Ev (y ∈ w)) :
    DetectOn U (fun a => ∃ b ∈ W, P (a,b)) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨fun n x => ∃ y ∈ w, d n (x,y), fun a ha x hx => ?_⟩
  constructor
  · rintro ⟨b,hb,hp⟩
    obtain ⟨y,hy,hw⟩ := complete b hb
    obtain ⟨n,hn⟩ := (hd ⟨ha,hb⟩ (hx.pair hy)).mp hp
    exact ⟨n,(hw.and hn).mono fun e => ⟨_,e⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨y,hy⟩ := ev_exists.mp hn
    obtain ⟨b,hb,hby⟩ := sound y hy.left
    exact ⟨b,hb,(hd ⟨ha,hb⟩ (hx.pair hby)).mpr ⟨n,hy.right⟩⟩

end Compact

end DetectOn

section Icc
variable [Zoom] {l r : K}

private theorem rawIcc {u v : Hy ℝ} (hu : Reads l u) (hv : Reads r v) (hle : Ev (u ≤ v)) :
    (∀ y : Hy ℝ, Ev (y ∈ Set.Icc u v) → ∃ b ∈ Set.Icc l r, Reads b y) ∧
    (∀ b ∈ Set.Icc l r, ∃ y : Hy ℝ, Reads b y ∧ Ev (y ∈ Set.Icc u v)) := by
  constructor
  · intro y hy
    have hm : Moderate (y-u) := (hv.moderate.sub hu.moderate).of_bound
      (.of_le (hy.mono fun h => sub_nonneg.mpr h.1)
        (hy.mono fun h => sub_le_sub_right h.2 _))
    have hm' : Moderate y := by simpa only [sub_add_cancel] using hm.add hu.moderate
    obtain ⟨b,hb⟩ := hm'.exists_value
    exact ⟨b,⟨hu.le hb (hy.mono fun h => h.1), hb.le hv (hy.mono fun h => h.2)⟩,hb⟩
  · intro b hb
    have h := ((Reads.rep b).max hu).min hv
    rw [max_eq_left hb.1, min_eq_left hb.2] at h
    exact ⟨_,h,hle.mono fun g => ⟨le_min (le_max_right ..) g, min_le_right ..⟩⟩

/-- The interval has a compact model. -/
theorem rep_Icc (l r : K) :
    ∃ w : Hy (Set ℝ),
     (∀ y : Hy ℝ, Ev (y ∈ w) → ∃ b ∈ Set.Icc l r, Reads b y) ∧
     (∀ b ∈ Set.Icc l r, ∃ y : Hy ℝ, Reads b y ∧ Ev (y ∈ w)) := by
  by_cases h : l ≤ r
  · have hv := (Reads.rep r).max (.rep l)
    rw [max_eq_left h] at hv
    exact ⟨_, rawIcc (.rep l) hv (.of_forall (le_max_right ..))⟩
  · refine ⟨∅, fun _ hy => ?_, fun _ hb => (h (hb.1.trans hb.2)).elim⟩
    obtain ⟨_,g⟩ := hy.exists_point
    exact (Set.notMem_empty _ g).elim

variable {P : A × K → Prop}

theorem DetectOn.forall_Icc (h : DetectOn (U ×ˢ Set.Icc l r) P) :
    DetectOn U (fun a => ∀ b ∈ Set.Icc l r, P (a,b)) :=
  let ⟨_,hs,hc⟩ := rep_Icc l r
  h.forall_compact _ hs hc

theorem DetectOn.exists_Icc (h : DetectOn (U ×ˢ Set.Icc l r) P) :
    DetectOn U (fun a => ∃ b ∈ Set.Icc l r, P (a,b)) :=
  let ⟨_,hs,hc⟩ := rep_Icc l r
  h.exists_compact _ hs hc

end Icc

/-! ## Gluing -/

namespace Render

open Classical

/-- First successful index, or zero if none. -/
def search (d : ℕ → Prop) : ℕ :=
  if h : ∃ n, d n then Nat.find h else 0

open Filter in
theorem search_ev {d : Hy (ℕ → Prop)} (h : ∃ n, Ev (d n)) :
    ∃ n, Ev (d n) ∧ Ev (search d = n) := by
  let n := Nat.find h
  have hn : Ev (d n) := Nat.find_spec h
  have hn' : Ev (∀ k < n, ¬ d k) :=
    (eventually_all_finite (Set.finite_Iio n)).mpr fun _ hk =>
      ev_not.mpr (Nat.find_min h hk)
  refine ⟨n,hn,(hn.and hn').mono fun g => ?_⟩
  rw [search, dite_eq_left ⟨n,g.1⟩, Nat.find_eq_iff]
  exact g

end Render

namespace LiftsOn

/-- Glue over a countable detectable cover. -/
theorem glue [Nonempty ι] [Countable ι] (P : ι → A → Prop)
    (h : ∀ i, DetectOn U (P i)) (hc : ∀ a ∈ U, ∃ i, P i a)
    (hf : ∀ i, LiftsOn f {a ∈ U | P i a}) :
    LiftsOn f U := by
  choose d hd using h
  obtain ⟨e,he⟩ := exists_surjective_nat (ι × ℕ)
  let t : Hy (R → ℕ → Prop) := fun x n => d (e n).1 (e n).2 x
  let g : Hy (ι → R → S) := fun i => (hf i).model
  refine ⟨fun x => g (e (Render.search (t x))).1 x, fun a ha x hx => ?_⟩
  have ht : ∃ n, Ev (t x n) := by
    obtain ⟨i,hi⟩ := hc a ha
    obtain ⟨k,hk⟩ := (hd i ha hx).mp hi
    obtain ⟨n,hn⟩ := he (i,k)
    exact ⟨n,by simpa only [t,hn] using hk⟩
  obtain ⟨n,hn,hs⟩ := Render.search_ev ht
  have hg : Reads (f a) (g (e n).1 x) :=
    (hf _).models ⟨ha,(hd _ ha hx).mpr ⟨_,hn⟩⟩ hx
  exact hg.congr (hs.mono fun h => by simp only [h])

theorem glue₂ (hp : DetectOn U P) (hq : DetectOn U Q)
    (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : LiftsOn f {a ∈ U | P a}) (g : LiftsOn f {a ∈ U | Q a}) :
    LiftsOn f U := by
  refine glue (fun b : Bool => cond b P Q) ?_ ?_ ?_
  · rintro (_|_)
    · exact hq
    · exact hp
  · intro a ha
    rcases hc a ha with p|q
    · exact ⟨true,p⟩
    · exact ⟨false,q⟩
  · rintro (_|_)
    · exact g
    · exact h

variable [Zoom]

theorem of_price_comp
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    {g : A → C} (hg : LiftsOn g U)
    (h : ∀ p, LiftsOn f {a ∈ U | Price p (g a)}) :
    LiftsOn f U := by
  refine glue (fun p : ℚ => fun a => High p (g a)) (fun _ => .high hg _) ?_ ?_
  · intro a _
    obtain ⟨p,hp⟩ := exists_price (g a)
    obtain ⟨q,hq⟩ := exists_rat_lt p
    exact ⟨q,hp.high hq⟩
  · exact fun p => (h p).mono fun _ ha => ⟨ha.1,High.price ha.2⟩

theorem of_price
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (h : ∀ p, LiftsOn f {a ∈ U | Price p a}) :
    LiftsOn f U :=
  of_price_comp .id h

end LiftsOn

/-! ## Strict graph criterion -/

variable [Zoom]

open Filter in
/-- The two strict order graphs characterize scalar liftability.

Find a raw output by asking it to meet every detected lower bound
and every detected upper bound. The constraints of course are really
only valid at moderate inputs of the comparison variable; so also
truncate the tests at successive moderation thresholds. -/
theorem liftsOn_iff_graph {f : A → K} :
    LiftsOn f U ↔
      DetectOn (U ×ˢ Set.univ) (fun t : A × K => t.2 < f t.1) ∧
      DetectOn (U ×ˢ Set.univ) (fun t : A × K => f t.1 < t.2) := by
  constructor
  · intro h
    have h' : LiftsOn (fun t : A × K => f t.1) (U ×ˢ Set.univ) :=
      h.comp (.fst .id) (fun _ ha => ha.1)
    exact ⟨.lt (.snd .id) h', .lt h' (.snd .id)⟩
  rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
  let test : Hy (R → ℕ → ℝ → Prop) := fun x i z =>
    ∀ y, |y| ≤ stepR (-i.unpair.1) →
      (d i.unpair.2 (x,y) → y < z) ∧ (e i.unpair.2 (x,y) → z < y)
  let g : Hy (R → ℝ) := fun x => Render.pick UIdx.index (test x)
  refine ⟨g, fun a ha x hx => ?_⟩
  obtain ⟨z,hz⟩ := exists_reads (f a)
  have hU (b : K) : (a,b) ∈ U ×ˢ Set.univ := ⟨ha,Set.mem_univ _⟩
  have ht (i : ℕ) : Ev (test x i z) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hm => ?_
    obtain ⟨b,hb⟩ := (moderate_iff.mpr ⟨_,hm⟩).exists_value
    exact ev_and.mpr
      ⟨ev_imp.mpr fun h => hb.ev_lt hz ((hd (hU b) (hx.pair hb)).mpr ⟨_,h⟩),
       ev_imp.mpr fun h => hz.ev_lt hb ((he (hU b) (hx.pair hb)).mpr ⟨_,h⟩)⟩
  have hg : ∀ i, Ev (test x i (g x)) := by
    refine Render.pick_ev (fun n => ev_index (n+1)) (P:=test x) (fun n => ?_)
    have h : Ev (∀ i ≤ n, test x i z) :=
      (eventually_all_finite (Set.finite_Iic n)).mpr fun i _ => ht i
    exact h.mono fun h => ⟨_,h⟩
  have step (j : ℕ) (y : Hy ℝ) (hy : Moderate y) :
      Ev (d j (x,y) → y < g x) ∧ Ev (e j (x,y) → g x < y) := by
    obtain ⟨p,hp⟩ := moderate_iff.mp hy
    obtain ⟨n,hn⟩ := exists_nat_gt (-p)
    have h := hg (Nat.pair n j)
    simp only [test,Nat.unpair_pair] at h
    exact ev_and.mp (((hp.and (stepR_lt (neg_lt.mp hn))).and h).mono
      fun h => h.2 _ (h.1.1.trans h.1.2.le))
  refine hz.of_flat (flat_iff.mpr fun p => ?_)
  have hl := hz.sub (.mon p)
  have hr := hz.add (.mon p)
  obtain ⟨j,hj⟩ := (hd (hU _) (hx.pair hl)).mp (sub_lt_self _ (mon_pos p))
  obtain ⟨k,hk⟩ := (he (hU _) (hx.pair hr)).mp (lt_add_of_pos_right _ (mon_pos p))
  have gl := hj.mp (step j _ hl.moderate).1
  have gr := hk.mp (step k _ hr.moderate).2
  filter_upwards [gl,gr] with i l r
  exact abs_lt.mpr ⟨neg_lt.mp (by rwa [neg_sub, sub_lt_comm]), sub_lt_iff_lt_add'.mpr r⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
