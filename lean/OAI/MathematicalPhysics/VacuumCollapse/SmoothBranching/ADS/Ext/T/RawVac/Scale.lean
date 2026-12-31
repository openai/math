module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Composing prices and arcs

First, rules for automation on expressions in K and arrays.
The second part (`Audio` etc.) generalizes to infinite-dimensional
spaces of waves, and also treats analytic contraction.

See `Band` for tactics `tune_play`, `tune_price` and attribute `tune_rule`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

open scoped Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

namespace Scale

variable {A B m n : Type} {p q r s : ℝ}

/-! ## Rules for Price -/

attribute [tune_rule]
  Price.zero Price.neg Price.sum Price.one Price.mul Price.smul Price.pow
  Price.ofNat Price.intCast Price.natCast Price.real Price.mon Price.pi_const
  Price.ofK Price.I Price.complex Price.re Price.im Price.conj Price.abs
  Price.div Low.inv
  Price.fst Price.snd Price.sin Price.cos Price.wave Price.phase
attribute [tune_rule 800] Price.matMul Price.mulVec

section
variable [Prices A] [AddCommGroup A] [PriceGroup A] {x y : A}

@[tune_rule] lemma add (h : Price p x) (g : Price q y) : Price (min p q) (x + y) :=
  (h.mono (min_le_left ..)).add (g.mono (min_le_right ..))

@[tune_rule 100] lemma sub
    (h : Band.Plain (Price p x)) (g : Band.Plain (Price q y)) :
    Price (min p q) (x - y) :=
  (Price.mono h (min_le_left ..)).sub (Price.mono g (min_le_right ..))

end

section
variable [Prices A]

@[tune_rule] lemma pair [Prices B] {x : A} {y : B} (h : Price p x) (g : Price q y) :
    Price (min p q) (x,y) :=
  (h.mono (min_le_left ..)).pair (g.mono (min_le_right ..))

@[tune_rule] lemma ite {P : Prop} [Decidable P] {x y : A} (h : Price p x) (g : Price q y) :
    Price (min p q) (if P then x else y) := by
  split
  · exact h.mono (min_le_left ..)
  · exact g.mono (min_le_right ..)

@[tune_rule 30] lemma row {x : Matrix m n A} (h : Price p x) (i : m) : Price p (x i) := h i

@[tune_rule 20] lemma eval {x : m → A} (h : Price p x) (i : m) : Price p (x i) := h i

@[tune_rule 100 strict] lemma build {x : m → A} (h : ∀ i, Price p (x i)) :
    Price p (fun i => x i) := h

@[tune_rule] lemma of {x : m → n → A} (h : Price p x) :
    Price p (Matrix.of x) := h

@[tune_rule] lemma transpose {x : Matrix m n A} (h : Price p x) :
    Price p xᵀ := fun i j => h j i

@[tune_rule] lemma empty : Price p (Matrix.vecEmpty (α := A)) := fun i => Fin.elim0 i

@[tune_rule] lemma cons {k : ℕ} {x : A} {y : Fin k → A} (h : Price p x) (g : Price q y) :
    Price (min p q) (Matrix.vecCons x y) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h.mono (min_le_left p q)
  | succ i => simpa using g.mono (min_le_right p q) i

variable [Ring A] [PriceGroup A] [PriceMul A]

@[tune_rule] lemma dot [Fintype m] {x y : m → A} (h : Price p x) (g : Price q y) :
    Price (p + q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (h i).mul (g i)

end

attribute [tune_rule] ExactPrice.low ExactPrice.one ExactPrice.pi_const ExactPrice.mon
  ExactPrice.mul ExactPrice.ofK ExactPrice.I ExactPrice.neg

@[tune_rule] lemma natK [Zoom] (k : ℕ) [k.AtLeastTwo] : ExactPrice 0 (ofNat(k) : K) := by
  rw [exactPrice_iff_valZ]; simpa using (ZPrice.numeral k).1

@[tune_rule] lemma natKC [Zoom] (k : ℕ) [k.AtLeastTwo] : ExactPrice 0 (ofNat(k) : KC) := by
  rw [← KC.ofK_ofNat]; exact (natK k).ofK

@[tune_rule] lemma mk [Zoom] {a b : K} (h : Price p a) (g : Price q b) :
    Price (min p q) (KC.mk a b) :=
  (h.mono (min_le_left ..)).mk (g.mono (min_le_right ..))

section
variable [Zoom]
variable {x y : Matrix (Fin 2) (Fin 2) K}

example (hx : Price p x) (hy : Price p y) :
    Price p (Matrix.of fun i j => ∑ k, 2 * (x i k - y k j)) := by
  tune_price [hx, hy]
  price []

end

/-! ## Contrast rules for Price

Enable the optional `+contrast` group for a goal on a *difference*
of like expressions. This marks the two terms for recursive comparison.
E.g. for a product, try to bound the **difference** of the first factors,
and the difference of the last factors, besides bounding individual
terms in the ordinary way.
-/

namespace Contrast

open Band

section
variable [Prices A] [AddCommGroup A] [PriceGroup A] {x x' y y' : A}

@[tune_rule 2000 +contrast]
lemma self : Price p (x-x) := by rw [sub_self]; exact .zero

@[tune_rule +contrast]
lemma add (h : Price p (x-x')) (g : Price q (y-y')) :
    Price (min p q) (x+y - (x'+y')) := by
  rw [add_sub_add_comm]
  exact Scale.add h g

@[tune_rule +contrast]
lemma sub (h : Price p (x-x')) (g : Price q (y-y')) :
    Price (min p q) (x-y - (x'-y')) := by
  rw [sub_sub_sub_comm]
  exact Scale.sub h g

@[tune_rule +contrast]
lemma neg (h : Price p (x-x')) : Price p (-x - -x') := by
  simpa only [neg_sub', sub_neg_eq_add] using h.neg

omit [PriceGroup A] in
@[tune_rule +contrast]
lemma ite {P : Prop} [Decidable P] (h : Price p (x-x')) (g : Price q (y-y')) :
    Price (min p q) ((if P then x else y) - if P then x' else y') := by
  split
  · exact h.mono (min_le_left ..)
  · exact g.mono (min_le_right ..)

@[tune_rule +contrast]
lemma sum {ι : Type} {f g : ι → A} {S : Finset ι}
    (h : ∀ i ∈ S, Price p (f i - g i)) :
    Price p ((∑ i ∈ S, f i) - ∑ i ∈ S, g i) := by
  rw [← Finset.sum_sub_distrib]; exact .sum h

variable [Ring B] [Prices B] [Module B A] [PriceSMul B A] {u u' : B}

@[tune_rule +contrast]
lemma smul (d : Price p (u-u')) (e : Price q (x-x'))
    (h : Plain (Price r x)) (g : Plain (Price s u')) :
    Price (min (p+r) (s+q)) (u • x - u' • x') := by
  rw [← sub_add_sub_cancel _ (u' • x), ← sub_smul, ← smul_sub]
  exact Scale.add (d.smul h) (Price.smul g e)

omit [PriceGroup A]

@[tune_rule 1100 +contrast]
lemma smul_left (d : Price p (u-u')) (h : Plain (Price q x)) :
    Price (p+q) (u • x - u' • x) := by
  rw [← sub_smul]; exact d.smul h

@[tune_rule 1100 +contrast]
lemma smul_right (h : Plain (Price p u)) (d : Price q (x-x')) :
    Price (p+q) (u • x - u • x') := by
  rw [← smul_sub]; exact Price.smul h d

end

section
variable [Prices A] [Ring A] [PriceGroup A] [PriceMul A] {x x' y y' : A}

@[tune_rule +contrast]
lemma mul (d : Price p (x-x')) (e : Price q (y-y'))
    (h : Plain (Price r y)) (g : Plain (Price s x')) :
    Price (min (p+r) (s+q)) (x*y - x'*y') :=
  smul d e h g

@[tune_rule +contrast]
lemma sq (d : Price p (x-x'))
    (h : Plain (Price r x)) (g : Plain (Price s x')) :
    Price (min (p+r) (s+p)) (x^2 - x'^2) := by
  rw [pow_two, pow_two]
  exact mul d d h g

omit [PriceGroup A] in
@[tune_rule 1100 +contrast]
lemma mul_left (d : Price p (x-x')) (h : Plain (Price q y)) : Price (p+q) (x*y - x'*y) := by
  rw [← sub_mul]; exact d.mul h

omit [PriceGroup A] in
@[tune_rule 1100 +contrast]
lemma mul_right (h : Plain (Price p x)) (d : Price q (y-y')) : Price (p+q) (x*y - x*y') := by
  rw [← mul_sub]; exact Price.mul h d

variable [Fintype m]

@[tune_rule +contrast]
lemma dot {x x' y y' : m → A}
    (d : Price p (x-x')) (e : Price q (y-y'))
    (h : Plain (Price r y)) (g : Plain (Price s x')) :
    Price (min (p+r) (s+q)) ((x ⬝ᵥ y) - (x' ⬝ᵥ y')) :=
  sum fun i _ => mul (d i) (e i) (h i) (g i)

@[tune_rule +contrast]
lemma mulVec {x x' : Matrix n m A} {y y' : m → A}
    (d : Price p (x-x')) (e : Price q (y-y'))
    (h : Plain (Price r y)) (g : Plain (Price s x')) :
    Price (min (p+r) (s+q)) ((x *ᵥ y) - (x' *ᵥ y')) :=
  fun i => dot (d i) e h (g i)

@[tune_rule 800 +contrast]
lemma matMul {l : Type} {x x' : Matrix n m A} {y y' : Matrix m l A}
    (d : Price p (x-x')) (e : Price q (y-y'))
    (h : Plain (Price r y)) (g : Plain (Price s x')) :
    Price (min (p+r) (s+q)) (x*y - x'*y') :=
  fun i j => sum fun k _ => mul (d i k) (e k j) (h k j) (g i k)

end

@[tune_rule +contrast]
lemma div [Prices A] [Field A] [PriceMul A] [PriceInv A] {x x' y : A}
    (d : Price p (x-x')) (h : Plain (Low q y)) :
    Price (p-q) (x/y - x'/y) := by
  rw [← sub_div]; exact d.div h

section
variable [Prices A] [Sub A]

@[tune_rule 300 +contrast strict]
lemma build {x y : m → A} (d : ∀ i, Price p (x i - y i)) :
    Price p ((fun i => x i) - (fun i => y i)) := d

@[tune_rule 230 +contrast]
lemma row {x y : Matrix m n A} (d : Price p (x - y)) (i : m) :
    Price p (x i - y i) := d i

@[tune_rule 220 +contrast]
lemma eval {x y : m → A} (d : Price p (x - y)) (i : m) :
    Price p (x i - y i) := d i

@[tune_rule +contrast]
lemma of {x y : m → n → A} (d : Price p (x - y)) :
    Price p (Matrix.of x - Matrix.of y) := d

@[tune_rule +contrast]
lemma transpose {x y : Matrix m n A} (d : Price p (x - y)) :
    Price p (xᵀ - yᵀ) := fun i j => d j i

variable [Prices B] [Sub B] {z z' : A × B}

@[tune_rule +contrast]
lemma fst (d : Price p (z-z')) : Price p (z.1 - z'.1) := d.1

@[tune_rule +contrast]
lemma snd (d : Price p (z-z')) : Price p (z.2 - z'.2) := d.2

@[tune_rule +contrast]
lemma pair {x x' : A} {y y' : B} (d : Price p (x-x')) (e : Price q (y-y')) :
    Price (min p q) ((x,y) - (x',y')) := Scale.pair d e

end

section
variable [Zoom] {a b : K} {x y : KC}

attribute [tune_rule +contrast] Price.sin_sub Price.cos_sub Price.wave_sub Price.phase_sub

@[tune_rule +contrast]
lemma ofK (d : Price p (a-b)) : Price p (KC.ofK a - KC.ofK b) := by
  rw [← KC.ofK_sub]; exact d.ofK

@[tune_rule +contrast]
lemma re (d : Price p (x-y)) : Price p (x.re - y.re) := by simpa using d.re

@[tune_rule +contrast]
lemma im (d : Price p (x-y)) : Price p (x.im - y.im) := by simpa using d.im

@[tune_rule +contrast]
lemma conjugate (d : Price p (x-y)) : Price p (conj x - conj y) := by
  rw [← map_sub]; exact d.conj

end

end Contrast

section
variable [Zoom] {x y x' y' : Matrix (Fin 2) (Fin 2) K}

example (d : Price (p+q) (x-x')) (e : Price (p+q) (y-y'))
    (hx : Price q x') (hy : Price q y) :
    Price (p + 2*q)
      (Matrix.of (fun i j => ∑ k, x i k * y k j / 4) -
       Matrix.of (fun i j => ∑ k, x' i k * y' k j / 4)) := by
  tune_price +contrast [d, e, hx, hy]
  price []

example (d : Price p (x-x')) :
    Price p ((2 : K) • x - (2 : K) • x') := by
  tune_price +contrast [d]
  price []

end

/-! ## Rules for Arc -/

namespace Paths

attribute [tune_rule 2000] Arc.const
attribute [tune_rule]
  Arc.id Arc.add Arc.neg Arc.sub Arc.smul' Arc.mul Arc.sum Arc.pow
  Arc.fst Arc.snd Arc.pair Arc.mk Arc.ofK Arc.re Arc.im

variable [Zoom] [Arcs A]

@[tune_rule] lemma ite {P : Prop} [Decidable P] {f g : K → A}
    (h : Arc f) (k : Arc g) : Arc (fun t => if P then f t else g t) := by
  by_cases d : P
  · simp only [ite_eq_left d]; exact h
  · simp only [ite_eq_right d]; exact k

@[tune_rule 30] lemma row {f : K → Matrix m n A} (h : Arc f) (i : m) :
    Arc (fun t => f t i) := h i

@[tune_rule 20] lemma eval {f : K → m → A} (h : Arc f) (i : m) :
    Arc (fun t => f t i) := h i

@[tune_rule 100 strict] lemma build {f : K → m → A} (h : ∀ i, Arc (fun t => f t i)) :
    Arc (fun t i => f t i) := h

@[tune_rule] lemma of {f : K → m → n → A} (h : Arc f) :
    Arc (fun t => Matrix.of (f t)) := h

@[tune_rule] lemma transpose {f : K → Matrix m n A} (h : Arc f) :
    Arc (fun t => (f t)ᵀ) := fun i j => h j i

@[tune_rule] lemma cons {k : ℕ} {f : K → A} {g : K → Fin k → A}
    (h : Arc f) (u : Arc g) :
    Arc (fun t => Matrix.vecCons (f t) (g t)) := by
  intro i; cases i using Fin.cases
  · simpa using h
  · rename_i i; simpa using u i

@[tune_rule] lemma conjugate {f : K → KC} (h : Arc f) : Arc (fun t => conj (f t)) := by
  constructor
  · simpa using h.re
  · simpa using h.im.neg

@[tune_rule] lemma div [Field A] [Prices A] [Module K A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {f : K → A} (h : Arc f) (d : A) :
    Arc (fun t => f t / d) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

variable [Ring A] [Module K A] [Prices A] [Cart A] [IsScalarTower K A A] [SMulCommClass K A A]
variable [Fintype m]

@[tune_rule] lemma dot {f g : K → m → A} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t ⬝ᵥ g t) :=
  Arc.sum (fun i _ => (h i).mul (k i))

@[tune_rule] lemma mulVec {f : K → Matrix n m A} {g : K → m → A}
    (h : Arc f) (k : Arc g) : Arc (fun t => f t *ᵥ g t) :=
  fun i => dot (h i) k

@[tune_rule 1100] lemma matMul {l : Type} {f : K → Matrix n m A} {g : K → Matrix m l A}
    (h : Arc f) (k : Arc g) : Arc (fun t => f t * g t) :=
  fun i j => dot (h i) (fun a => k a j)

end Paths

section
variable [Zoom] {x y : K → Matrix (Fin 2) (Fin 2) KC}

example (hx : Arc x) (hy : Arc y) :
    Arc (fun t => t • Matrix.of (fun i j => ∑ k,
      conj (x t i k) * (x t * y t) k j / 2)) := by
  tune_play [hx, hy]

end

end Scale

end
end

/-!
# Tools for spaces of waves

Function spaces here are infinite-dimensional. Prices and arcs are
detected by samples in K. Operations bounded and linear on a subspace
will preserve arcs.

Together with the complete-space fixed point theorem this lets us construct
solutions by a simple test: have a map of the unit ball in a subspace,
with outputs uniformly smaller, preserving arcs.
-/

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped Matrix

variable {A B m n : Type} {p q : ℝ}

section Tests
variable [Zoom] [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

/-- Bounded arc-preserving scalar samples. -/
structure Sample (L : A →ₗ[K] K) : Prop where
  price {x : A} {p : ℝ} : Price p x → Price p (L x)
  arc {f : K → A} : Arc f → Arc (fun t => L (f t))

end Tests

/-- Prices and arcs tested by linear functionals. -/
class Audio [Zoom] (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] : Prop where
  price {x : A} {p : ℝ} : (∀ L, Sample L → Price p (L x)) → Price p x
  arc {f : K → A} : (∀ L, Sample L → Arc (fun t => L (f t))) → Arc f

namespace Audio

variable [Zoom]

section Modules
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B]

instance (priority := 5) cart [Cart A] : Audio A :=
  let P (i : Cart.Index A) : A →ₗ[K] K :=
    (LinearMap.proj i).comp Cart.coord.toLinearMap
  have s i : Sample (P i) :=
    ⟨fun h => Cart.price_iff.mp h i, fun h => Cart.arc_iff.mp h i⟩
  ⟨fun h => Cart.price_iff.mpr (fun i => h _ (s i)),
   fun h => Cart.arc_iff.mpr (fun i => h _ (s i))⟩

variable [Audio A] [Audio B]

instance prod : Audio (A × B) :=
  have l (L : A →ₗ[K] K) (s : Sample L) : Sample (L.comp (LinearMap.fst K A B)) :=
    ⟨fun h => s.price h.1, fun h => s.arc h.1⟩
  have r (L : B →ₗ[K] K) (s : Sample L) : Sample (L.comp (LinearMap.snd K A B)) :=
    ⟨fun h => s.price h.2, fun h => s.arc h.2⟩
  ⟨fun h => ⟨Audio.price (fun L s => h _ (l L s)), Audio.price (fun L s => h _ (r L s))⟩,
   fun h => ⟨Audio.arc (fun L s => h _ (l L s)), Audio.arc (fun L s => h _ (r L s))⟩⟩

instance pi : Audio (m → A) :=
  have e (i : m) (L : A →ₗ[K] K) (s : Sample L) :
      Sample (L.comp (LinearMap.proj i : (m → A) →ₗ[K] A)) :=
    ⟨fun h => s.price (h i), fun h => s.arc (h i)⟩
  ⟨fun h i => Audio.price (fun L s => h _ (e i L s)),
   fun h i => Audio.arc (fun L s => h _ (e i L s))⟩

instance mat : Audio (Matrix m n A) :=
  show Audio (m → n → A) from inferInstance

omit [Audio A] in
lemma pull (e : A →ₗ[K] B) (hp : ∀ {p x}, Price p (e x) ↔ Price p x)
    (ha : ∀ {f}, Arc (fun t => e (f t)) ↔ Arc f) : Audio A :=
  have s L (g : Sample L) : Sample (L.comp e) :=
    ⟨fun h => g.price (hp.mpr h), fun h => g.arc (ha.mpr h)⟩
  ⟨fun h => hp.mp (Audio.price (fun L g => h _ (s L g))),
   fun h => ha.mp (Audio.arc (fun L g => h _ (s L g)))⟩

variable {f g : K → A}

@[tune_rule 1200] lemma add (h : Arc f) (k : Arc g) : Arc (fun t => f t + g t) :=
  Audio.arc fun L s => by simp only [map_add]; exact (s.arc h).add (s.arc k)

@[tune_rule 1200] lemma neg (h : Arc f) : Arc (fun t => -f t) :=
  Audio.arc fun L s => by simp only [map_neg]; exact (s.arc h).neg

@[tune_rule 1200] lemma sub (h : Arc f) (k : Arc g) : Arc (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact add h (neg k)

@[tune_rule 1210] lemma scale {c : K → K} (hc : Arc c) (h : Arc f) :
    Arc (fun t => c t • f t) :=
  Audio.arc fun L s => by simp only [map_smul]; exact hc.smul (s.arc h)

@[tune_rule 1200] lemma sum {ι : Type} {S : Finset ι} {f : K → ι → A}
    (h : ∀ i ∈ S, Arc (fun t => f t i)) : Arc (fun t => ∑ i ∈ S, f t i) :=
  Audio.arc fun L s => by simp only [map_sum]; exact Arc.sum fun i hi => s.arc (h i hi)

variable [ArcTheory]

lemma arcLimit : ArcLimitZ A :=
  ⟨fun hs h => Audio.arc fun L s =>
    arc_of_convs (fun n => s.arc (hs n)) (fun t ht p =>
      (h t ht p).mono fun n hp => by rw [← map_sub]; exact s.price hp)⟩

lemma diag (f : K → K → A) (h : ∀ t ∈ delta, Arc (f t))
    (g : ∀ u ∈ delta, Arc (fun t => f t u)) : Arc (fun t => f t t) :=
  Audio.arc fun L s =>
    arc_diag (fun t u => L (f t u)) (fun t ht => s.arc (h t ht)) (fun u hu => s.arc (g u hu))

/-- A subspace rule in elementary form. -/
lemma arc_on [PriceFinite A] (T : A → B) (S : A → Prop)
    (zero : S 0)
    (add : ∀ {x y}, S x → S y → ∀ c : K, S (c • x + y))
    (linear : ∀ {x y}, S x → S y → ∀ c : K, T (c • x + y) = c • T x + T y)
    (q : ℝ) (hp : ∀ {p x}, S x → Price p x → Price (p+q) (T x))
    (h : Arc f) (hf : ∀ t ∈ delta, S (f t)) : Arc (fun t => T (f t)) := by
  have hz : T 0 = 0 := by
    have ht := linear zero zero 1
    simpa using ht.symm
  apply Audio.arc
  intro L s
  refine arc_of_linear (ι := {M : A →ₗ[K] K // Sample M})
    (f := fun M t => M.1 (f t)) (fun M => M.2.arc h) (fun t _ => ?_) (fun p => ⟨p-q,?_⟩)
  · obtain ⟨p,hp⟩ := exists_price (f t)
    exact ⟨p,fun M => M.2.price hp⟩
  intro n t u c ht hu _ e
  let a (d : Finset (Fin n)) := ∑ j ∈ d, c j • f (u j)
  have aux d : S (a d) ∧ T (a d) = ∑ j ∈ d, c j • T (f (u j)) := by
    induction d using Finset.induction_on with
    | empty => simpa [a, hz] using zero
    | insert j d hj ih =>
      simp only [a, Finset.sum_insert hj]
      constructor
      · exact add (hf _ (hu j)) ih.1 _
      · rw [linear (hf _ (hu j)) ih.1, ih.2]
  obtain ⟨ha,hb⟩ := aux Finset.univ
  have e' : Price (p-q) ((-1 : K) • a Finset.univ + f t) := by
    rw [neg_one_smul, add_comm, ← sub_eq_add_neg]
    exact Audio.price fun M g => by
      simp only [a,map_sub,map_sum,map_smul]
      exact e ⟨M,g⟩
  have h' := s.price (hp (add ha (hf _ ht) _) e')
  rw [sub_add_cancel, linear ha (hf _ ht), neg_one_smul, hb, add_comm,
      ← sub_eq_add_neg, map_sub, map_sum] at h'
  simpa only [map_smul] using h'

lemma linear [PriceFinite A] (T : A → B)
    (add : ∀ x y (c : K), T (c • x + y) = c • T x + T y)
    (q : ℝ) (hp : ∀ {p x}, Price p x → Price (p+q) (T x))
    (h : Arc f) : Arc (fun t => T (f t)) :=
  arc_on T (fun _ => True) trivial (by intros; trivial) (fun _ _ => add _ _) q
    (fun _ => hp) h (fun _ _ => trivial)

/-- Schwarz difference bound. -/
lemma change (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t)) {t u}
    (ht : t ∈ delta) (hu : u ∈ delta) (hq : Price q (t-u)) :
    Price (p+q) (f t - f u) := Audio.price fun L s => by
  rw [map_sub]
  exact (s.arc h).price_sub (fun t h => s.price (hp t h)) ht hu hq

end Modules

/-! Same pattern of rules as in Paths, for spaces without Cart
(but now requiring ArcTheory and price compatibility). -/

section Times
variable [Ring A] [Module K A] [Prices A] [Arcs A] [PriceFinite A] [Audio A]
variable [ArcTheory]

@[tune_rule 1200] lemma smul
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [PriceFinite B] [Audio B]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B] [PriceSMul A B]
    {f : K → A} {g : K → B} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t • g t) := by
  apply Audio.diag (fun t u => f t • g u)
  · intro t _
    obtain ⟨p,hp⟩ := exists_price (f t)
    exact linear (fun b => f t • b)
      (by intros; rw [smul_add, ← smul_comm]) p
      (fun hb => by rw [add_comm]; exact hp.smul hb) k
  · intro u _
    obtain ⟨p,hp⟩ := exists_price (g u)
    exact linear (fun a => a • g u)
      (by intros; rw [add_smul,smul_assoc]) p
      (fun ha => ha.smul hp) h

variable [IsScalarTower K A A] [SMulCommClass K A A] [PriceMul A]

@[tune_rule 1200] lemma mul {f g : K → A} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t * g t) :=
  smul h k

@[tune_rule 1200] lemma pow {f : K → A} (h : Arc f) (l : ℕ) :
    Arc (fun t => f t ^ l) := by
  induction l with
  | zero => simp only [pow_zero]; exact .const _
  | succ l ih => simp only [pow_succ]; exact mul ih h

variable [Fintype m]

@[tune_rule 1200] lemma dot {f g : K → m → A} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t ⬝ᵥ g t) :=
  sum (fun i _ => mul (h i) (k i))

@[tune_rule 1200] lemma mulVec {f : K → Matrix n m A} {g : K → m → A}
    (h : Arc f) (k : Arc g) : Arc (fun t => f t *ᵥ g t) :=
  fun i => dot (h i) k

@[tune_rule 1300] lemma matMul {l : Type} {f : K → Matrix n m A} {g : K → Matrix m l A}
    (h : Arc f) (k : Arc g) : Arc (fun t => f t * g t) :=
  fun i j => dot (h i) (fun a => k a j)

end Times

end Audio

/-! ## Closed linear constraints, and analytic contraction -/

section
variable [Zoom]
variable [AddCommGroup A] [Module K A] [Prices A]
variable [AddCommGroup B] [Module K B] [Prices B]

structure Choir (S : A → Prop) : Prop where
  zero : S 0
  line {x y} : S x → S y → ∀ c : K, S (c • x + y)
  closed {s x} : Convs s x → (∀ l, S (s l)) → S x

def unitBall (S : A → Prop) : Set A := {x | S x ∧ Price 0 x}

namespace Choir
variable {S T : A → Prop} {x y : A}

lemma sub (h : Choir S) (sx : S x) (sy : S y) : S (x-y) := by
  rw [sub_eq_add_neg, add_comm, ← neg_one_smul K y]
  exact h.line sy sx _

lemma and (h : Choir S) (g : Choir T) : Choir (fun x => S x ∧ T x) :=
  ⟨⟨h.zero, g.zero⟩,
   fun a b c => ⟨h.line a.1 b.1 c, g.line a.2 b.2 c⟩,
   fun e a => ⟨h.closed e fun i => (a i).1, g.closed e fun i => (a i).2⟩⟩

lemma all {ι : Sort*} {S : ι → A → Prop} (h : ∀ i, Choir (S i)) :
    Choir (fun x => ∀ i, S i x) :=
  ⟨fun i => (h i).zero,
   fun a b c i => (h i).line (a i) (b i) c,
   fun e a i => (h i).closed e (fun l => a l i)⟩

lemma prod {U : B → Prop} (h : Choir S) (g : Choir U) :
    Choir (fun x : A × B => S x.1 ∧ U x.2) :=
  ⟨⟨h.zero, g.zero⟩,
   fun a b c => ⟨h.line a.1 b.1 c, g.line a.2 b.2 c⟩,
   fun e a => ⟨h.closed e.limZ.fst fun i => (a i).1, g.closed e.limZ.snd fun i => (a i).2⟩⟩

lemma pi {S : m → A → Prop} (h : ∀ i, Choir (S i)) :
    Choir (fun x : m → A => ∀ i, S i (x i)) :=
  ⟨fun i => (h i).zero,
   fun a b c i => (h i).line (a i) (b i) c,
   fun e a i => (h i).closed (e.limZ.apply i) fun l => a l i⟩

variable [PriceGroup A]

lemma mem (h : Choir S) : (0 : A) ∈ unitBall S := ⟨h.zero, .zero⟩

lemma basin [Arcs A] [Audio A] [PriceSMul K A] [PriceComplete A] [ArcTheory]
    (h : Choir S) {f : A → A} (hp : 0 < p)
    (hf : ∀ x ∈ unitBall S, S (f x) ∧ Price p (f x))
    (ha : Hol f (unitBall S)) :
    BasinZ f (unitBall S) := by
  have co : CompleteZ {x | S x} := .of_closed fun _ _ e c => h.closed c e
  refine ⟨⟨0,h.mem⟩, co.inter (.price 0),
    fun x hx y hy => ⟨0,hx.2.sub hy.2⟩,
    fun x hx => ⟨(hf x hx).1, (hf x hx).2.mono hp.le⟩,
    p, hp, ?_⟩
  intro x hx y hy q hq
  rcases le_or_gt q 0 with he|he
  · exact ((hf x hx).2.sub (hf y hy).2).mono (by price [he])
  let l := fun t => (t * mon (-q)) • (x-y) + y
  have hl : Arc l := by unfold l; tune_play []
  have hm : Set.MapsTo l delta (unitBall S) := by
    intro t ht
    refine ⟨h.line (h.sub hx.1 hy.1) hy.1 _, ?_⟩
    have ht : Price 0 t := (show High 0 t from ht).price
    unfold l
    tune_price [ht, hq, hy.2]
    price []
  have e := Audio.change (ha hl hm) (fun _ ht => (hf _ (hm ht)).2)
    ((Price.mon q).high he) zero_mem_delta (q := q) (by simpa using Price.mon q)
  rw [add_comm]
  simpa [l, mon_neg, (mon_pos q).ne'] using e

end Choir
end

/-! ## Summing decaying families -/

def Fades [Prices A] (f : m → A) : Prop :=
  ∀ p : ℝ, ∀ᶠ i in cofinite, Price p (f i)

def mix [Prices A] [AddCommGroup A] (f : m → A) : A :=
  Classical.epsilon fun x => LimZ atTop (fun s : Finset m => ∑ i ∈ s, f i) x

namespace Fades

variable [Prices A] {f : m → A}

lemma finite (h : Fades f) (p) : {i | ¬ Price p (f i)}.Finite := h p

lemma comp (h : Fades f) {e : n → m} (he : Function.Injective e) :
    Fades (fun i => f (e i)) :=
  fun p => he.tendsto_cofinite.eventually (h p)

lemma pi [Finite n] {g : m → n → A} (h : ∀ j, Fades (fun i => g i j)) :
    Fades g :=
  fun p => eventually_all.mpr fun j => h j p

lemma eval {g : m → n → A} (h : Fades g) (j : n) : Fades (fun i => g i j) :=
  fun p => (h p).mono fun _ h => h j

lemma map [Prices B] (h : Fades f) {g : m → B} (q : ℝ)
    (e : ∀ i p, Price p (f i) → Price (p+q) (g i)) :
    Fades g :=
  fun p => (h (p-q)).mono fun i hi => (sub_add_cancel p q) ▸ e i _ hi

variable [AddCommGroup A] [PriceGroup A]

lemma add (h : Fades f) {g : m → A} (k : Fades g) : Fades (fun i => f i + g i) :=
  fun p => ((h p).and (k p)).mono fun _ hk => hk.1.add hk.2

lemma sub (h : Fades f) {g : m → A} (k : Fades g) : Fades (fun i => f i - g i) :=
  fun p => ((h p).and (k p)).mono fun _ hk => hk.1.sub hk.2

variable [Countable m] [PriceComplete A]

lemma lim (h : Fades f) :
    LimZ atTop (fun s : Finset m => ∑ i ∈ s, f i) (mix f) := by
  classical
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atTop (α := Finset m))
  let g := fun s : Finset m => ∑ i ∈ s, f i
  have e (p) : ∃ c, ∀ᶠ s in atTop, Price p (g s - c) := by
    let t := (h.finite p).toFinset
    refine ⟨g t, eventually_atTop.mpr ⟨t,fun s hs => ?_⟩⟩
    rw [show g s - g t = g (s \ t) from (Finset.sum_sdiff_eq_sub hs).symm]
    exact Price.sum fun i hi => by simpa [t] using (Finset.mem_sdiff.mp hi).2
  have hc : PriceCauchy (fun l => g (a l)) := by
    intro p
    obtain ⟨c,hc⟩ := e p
    obtain ⟨l,hl⟩ := eventually_atTop.mp (ha.eventually hc)
    exact ⟨l,fun i hi j hj => (hl _ hi).sub_trans (hl _ hj).sub_symm⟩
  obtain ⟨x,hx⟩ := hc.complete
  unfold mix; apply Classical.epsilon_spec
  refine ⟨x,?_⟩
  intro p
  obtain ⟨c,hc⟩ := e p
  have cx := (hx.limZ.sub_price (ha.eventually hc)).sub_symm
  exact hc.mono fun _ hs => hs.sub_trans cx

lemma price (h : Fades f) (hp : ∀ i, Price p (f i)) : Price p (mix f) :=
  h.lim.price (Eventually.of_forall fun _ => Price.sum fun i _ => hp i)

lemma arc [Zoom] [Module K A] [Arcs A] [Audio A] [ArcTheory] {f : K → m → A}
    (h : ∀ t ∈ delta, Fades (f t)) (ha : Arc f) :
    Arc (fun t => mix (f t)) := by
  obtain ⟨a, g⟩ := exists_seq_tendsto (atTop (α := Finset m))
  exact Audio.arcLimit.arc (s := fun l t => ∑ i ∈ a l, f t i)
    (fun l => Audio.sum fun i _ => ha i)
    (fun t ht => (h t ht).lim.comp g)

end Fades

/-! ## Sign grades -/

attribute [tune_norm] Bool.xor_assoc Bool.xor_comm Bool.xor_left_comm
  Bool.xor_self Bool.xor_false Bool.false_xor

@[tune_norm] lemma xor_pair (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
