module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Integration in the zoom calculus: generic API

Use `[GenericTheory]` for these results. See a separate API for boxes, volume,
lattice, analyticity and derivatives under integrals, with `[IntegrationTheory]`.
This file is a cut point; proofs are provided elsewhere.

We avoid assumptions of topological compactness, classical measurability,
absolute convergence, etc. at this symbolic level. Instead we use **sampling**:
measures available as hyperfinite sums, with a moderate total (unsigned)
mass. Boxes with reversed orientation may carry a negative sign, else
our examples are positive. Total integral operations are for linearity, not
promises about positivity or Fubini for nonintegrable functions. The compact
sets here are not a topological notion but *internal images*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open Ultra

/-- A compact support for the whole family, in the second argument. -/
@[expose] def SupportFamilyZ {α β S B : Type} [Reps β S] [Zero B]
    (f : α → β → B) (s : Set α) (t : Set β) : Prop :=
  ∃ u, CompactZ u ∧ u ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, f x y ≠ 0 → y ∈ u

/-- Positivity on integrable functions. -/
class MeasureZ.Pos [Zoom] {α R : Type} [Reps α R] (μ : MeasureZ α) : Prop where
  nonneg {f : α → K} : IntegrableZ f μ → (∀ x ∈ μ.set, 0 ≤ f x) → 0 ≤ integralZ μ f

@[expose] def Rule.map {R S : Type} (q : Rule R) (f : R → S) : Rule S where
  Index := q.Index
  indices := q.indices
  x i := f (q.x i)
  weight := q.weight

namespace GenericAPI

local macro "∀rep " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [Reps $A $R], $e)

local macro "∀cart " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

class CompactTheory : Prop where
  -- CompactZ
  empty : ∀rep α R, CompactZ (∅ : Set α)
  singleton : ∀rep α R, ∀ x : α, CompactZ ({x} : Set α)
  union : ∀rep α R, ∀ {s t : Set α}, CompactZ s → CompactZ t → CompactZ (s ∪ t)
  insert : ∀rep α R, ∀ {s : Set α}, CompactZ s → ∀ x : α, CompactZ (insert x s)
  of_finite : ∀rep α R, ∀ {s : Set α}, s.Finite → CompactZ s
  iUnion : ∀rep α R, ∀ {ι : Type} [Finite ι] {s : ι → Set α},
    (∀ i, CompactZ (s i)) → CompactZ (⋃ i, s i)
  prod : ∀rep α R, ∀rep β S, ∀ {s : Set α} {t : Set β},
    CompactZ s → CompactZ t → CompactZ (s ×ˢ t)
  pi : ∀ {ι : Type} [Finite ι] {α R : ι → Type} [∀ i, Reps (α i) (R i)]
      {s : ∀ i, Set (α i)},
    (∀ i, CompactZ (s i)) → CompactZ {x : ∀ i, α i | ∀ i, x i ∈ s i}
  image : ∀rep α R, ∀rep β S, ∀ {s : Set α} {f : α → β},
    CompactZ s → LiftsOn f s → CompactZ (f '' s)
  fst : ∀rep α R, ∀rep β S, ∀ {s : Set (α × β)}, CompactZ s → CompactZ (Prod.fst '' s)
  snd : ∀rep α R, ∀rep β S, ∀ {s : Set (α × β)}, CompactZ s → CompactZ (Prod.snd '' s)

  exists_isMaxOn : ∀ [Zoom], ∀rep α R, ∀ {s : Set α} {f : α → K},
    CompactZ s → s.Nonempty → LiftsOn f s → ∃ x ∈ s, IsMaxOn f s x
  exists_isMinOn : ∀ [Zoom], ∀rep α R, ∀ {s : Set α} {f : α → K},
    CompactZ s → s.Nonempty → LiftsOn f s → ∃ x ∈ s, IsMinOn f s x
  exists_price : ∀ [Zoom], ∀cart A R, ∀ {s : Set A},
    CompactZ s → ∃ p, ∀ x ∈ s, Price p x
  exists_price_image : ∀ [Zoom], ∀rep α R, ∀cart B S, ∀ {s : Set α} {f : α → B},
    CompactZ s → LiftsOn f s → ∃ p, ∀ x ∈ s, Price p (f x)

  /-- Cut between a strict and weak inequality. Exact level sets require care. -/
  sandwich : ∀ [Zoom], ∀rep α R, ∀ {s : Set α} {f : α → K},
    CompactZ s → LiftsOn f s → ∀ c : K,
    ∃ t, CompactZ t ∧ {x ∈ s | f x < c} ⊆ t ∧ t ⊆ {x ∈ s | f x ≤ c}

  /-- Qualitative vanishing, uniformized. -/
  price_imp_price : ∀ [Zoom], ∀rep α R, ∀cart B S, ∀cart C T,
    ∀ {s : Set α} {f : α → B} {g : α → C},
    CompactZ s → LiftsOn f s → LiftsOn g s → (∀ x ∈ s, f x = 0 → g x = 0) →
    ∀ p, ∃ q, ∀ x ∈ s, Price q (f x) → Price p (g x)

  uniform : ∀ [Zoom], ∀cart A R, ∀cart B S, ∀ {s : Set A} {f : A → B},
    CompactZ s → LiftsOn f s →
    ∀ p, ∃ q, ∀ x ∈ s, ∀ y ∈ s, Price q (x - y) → Price p (f x - f y)
  -- LiftsOn
  maxOn : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀ {s : Set α} {t : Set β}
      {f : α → β → K} {g : α → K},
    LiftsOn (Function.uncurry f) (s ×ˢ t) → CompactZ t →
    (∀ x ∈ s, IsGreatest (f x '' t) (g x)) → LiftsOn g s
  minOn : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀ {s : Set α} {t : Set β}
      {f : α → β → K} {g : α → K},
    LiftsOn (Function.uncurry f) (s ×ˢ t) → CompactZ t →
    (∀ x ∈ s, IsLeast (f x '' t) (g x)) → LiftsOn g s

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

class SizeTheory : Prop where
  -- Cart
  size_nonneg : ∀ [Zoom], ∀shape A, ∀ x : A, 0 ≤ Cart.size x
  size_le_iff : ∀ [Zoom], ∀shape A, ∀ {x : A} {r : K},
    Cart.size x ≤ r ↔ 0 ≤ r ∧ ∀ i, |Cart.coord x i| ≤ r
  abs_coord_le_size : ∀ [Zoom], ∀shape A, ∀ (x : A) (i), |Cart.coord x i| ≤ Cart.size x
  size_zero : ∀ [Zoom], ∀shape A, Cart.size (0 : A) = 0
  size_eq_zero : ∀ [Zoom], ∀shape A, ∀ {x : A}, Cart.size x = 0 ↔ x = 0
  size_neg : ∀ [Zoom], ∀shape A, ∀ x : A, Cart.size (-x) = Cart.size x
  size_add_le : ∀ [Zoom], ∀shape A, ∀ x y : A, Cart.size (x+y) ≤ Cart.size x + Cart.size y
  size_smul : ∀ [Zoom], ∀shape A, ∀ (c : K) (x : A), Cart.size (c • x) = |c| * Cart.size x
  size_k : ∀ [Zoom], ∀ x : K, Cart.size x = |x|
  price_size : ∀ [Zoom], ∀shape A, ∀ {p} {x : A}, Price p (Cart.size x) ↔ Price p x
  high_size : ∀ [Zoom], ∀shape A, ∀ {p} {x : A}, High p (Cart.size x) ↔ High p x
  lifts_size : ∀ [Zoom], ∀cart A R, Lifts (Cart.size (A := A))

class FubiniTheory : Prop where
  -- root
  integralZ_swap_finite : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀cart B T,
    ∀ {μ : MeasureZ α} {ν : MeasureZ β} [μ.Finite] [ν.Finite] {f : α → β → B},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set) →
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ y, (∫ᶻ x, f x y ∂μ) ∂ν

  integralZ_swap : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀cart B T,
    ∀ {μ : MeasureZ α} {ν : MeasureZ β} [μ.Local] [ν.Local] {f : α → β → B},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set) →
    SupportZ (Function.uncurry f) (μ.set ×ˢ ν.set) →
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ y, (∫ᶻ x, f x y ∂μ) ∂ν

  -- LiftsOn
  integralZ_finite : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀cart B T,
    ∀ {s : Set α} {μ : MeasureZ β} [μ.Finite] {f : α → β → B},
    LiftsOn (Function.uncurry f) (s ×ˢ μ.set) →
    LiftsOn (fun x => ∫ᶻ y, f x y ∂μ) s

  integralZ : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀cart B T,
    ∀ {s : Set α} {μ : MeasureZ β} [μ.Local] {f : α → β → B},
    LiftsOn (Function.uncurry f) (s ×ˢ μ.set) →
    SupportFamilyZ f s μ.set →
    LiftsOn (fun x => ∫ᶻ y, f x y ∂μ) s

  -- root
  integrableZ_integralZ : ∀ [Zoom], ∀rep α R, ∀rep β S, ∀cart B T,
    ∀ {μ : MeasureZ α} {ν : MeasureZ β} [ν.Local] {f : α → β → B},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set) →
    SupportZ (Function.uncurry f) (μ.set ×ˢ ν.set) →
    IntegrableZ (fun x => ∫ᶻ y, f x y ∂ν) μ

class BoundTheory : Prop where
  -- root
  /-- If the measure set is empty there needn't be a point to sample at. -/
  size_integralZ_le_or_zero : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Finite] {f : α → B},
    LiftsOn f μ.set →
    integralZ μ f = 0 ∨ ∃ x ∈ μ.set, Cart.size (integralZ μ f) ≤ |μ.mass| * Cart.size (f x)

  size_integralZ_le : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Finite] {f : α → B} {c : K},
    LiftsOn f μ.set → (∀ x ∈ μ.set, Cart.size (f x) ≤ c) →
    Cart.size (integralZ μ f) ≤ |μ.mass| * c

  abs_integralZ_le : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Finite] {f : α → K} {c : K},
    LiftsOn f μ.set → (∀ x ∈ μ.set, |f x| ≤ c) →
    |integralZ μ f| ≤ |μ.mass| * c

  price_integralZ_finite : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Finite] {p q : ℝ} {f : α → B},
    Price p μ.mass → LiftsOn f μ.set → (∀ x ∈ μ.set, Price q (f x)) →
    Price (p + q) (integralZ μ f)

  high_integralZ_finite : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Finite] {p q : ℝ} {f : α → B},
    Price p μ.mass → LiftsOn f μ.set → (∀ x ∈ μ.set, High q (f x)) →
    High (p + q) (integralZ μ f)

  integralZ_eq_zero_of_mass_zero : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Finite] {f : α → B},
    μ.mass = 0 → LiftsOn f μ.set → integralZ μ f = 0

  pos_of_mass_nonneg : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Finite], 0 ≤ μ.mass → μ.Pos

  integralZ_mono_finite : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Finite] {f g : α → K},
    0 ≤ μ.mass → LiftsOn f μ.set → LiftsOn g μ.set →
    (∀ x ∈ μ.set, f x ≤ g x) → integralZ μ f ≤ integralZ μ g

  integralZ_anti_finite : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Finite] {f g : α → K},
    μ.mass ≤ 0 → LiftsOn f μ.set → LiftsOn g μ.set →
    (∀ x ∈ μ.set, f x ≤ g x) → integralZ μ g ≤ integralZ μ f

  /-- Crop to bound the price cost uniformly for liftable integrands
  supported in a fixed compact set. -/
  exists_price_integralZ : ∀ [Zoom], ∀rep α R,
    ∀ (μ : MeasureZ α) [μ.Local] {t : Set α},
    CompactZ t → t ⊆ μ.set →
    ∃ p, ∀cart B S, ∀ (q : ℝ) (f : α → B),
    LiftsOn f μ.set → (∀ x ∈ μ.set, f x ≠ 0 → x ∈ t) →
    (∀ x ∈ μ.set, Price q (f x)) → Price (p + q) (integralZ μ f)

class PositiveTheory : Prop where
  -- root
  integralZ_nonneg : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f : α → K},
    IntegrableZ f μ → (∀ x ∈ μ.set, 0 ≤ f x) → 0 ≤ integralZ μ f

  integralZ_mono : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f g : α → K},
    IntegrableZ f μ → IntegrableZ g μ →
    (∀ x ∈ μ.set, f x ≤ g x) → integralZ μ f ≤ integralZ μ g

  abs_integralZ_le_integralZ_abs : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f : α → K},
    IntegrableZ f μ → |integralZ μ f| ≤ ∫ᶻ x, |f x| ∂μ

  size_integralZ_le_integralZ_size : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} [μ.Pos] {f : α → B},
    IntegrableZ f μ → Cart.size (integralZ μ f) ≤ ∫ᶻ x, Cart.size (f x) ∂μ

  norm_integralZ_le_integralZ_norm : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f : α → KC},
    IntegrableZ f μ → KC.abs (integralZ μ f) ≤ ∫ᶻ x, KC.abs (f x) ∂μ

  integralZ_mul_sq_le : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f g : α → K},
    IntegrableZ f μ → IntegrableZ g μ →
    (∫ᶻ x, f x * g x ∂μ)^2 ≤ (∫ᶻ x, f x ^ 2 ∂μ) * ∫ᶻ x, g x ^ 2 ∂μ

  norm_integralZ_mul_sq_le : ∀ [Zoom], ∀rep α R,
    ∀ {μ : MeasureZ α} [μ.Pos] {f g : α → KC},
    IntegrableZ f μ → IntegrableZ g μ →
    KC.abs (∫ᶻ x, f x * g x ∂μ) ^ 2 ≤
      (∫ᶻ x, KC.abs (f x) ^ 2 ∂μ) * ∫ᶻ x, KC.abs (g x) ^ 2 ∂μ

class SamplingTheory : Prop where
  -- Rule.Valid
  samples : ∀ [Zoom], ∀rep α R, ∀ {s : Set α} {q : Hy (Rule R)},
    Rule.Valid s @q → Samples (MeasureZ.ofRule s @q) @q
  finite : ∀ [Zoom], ∀rep α R, ∀ {s : Set α} {q : Hy (Rule R)},
    Rule.Valid s @q → CompactZ s → (MeasureZ.ofRule s @q).Finite

  -- Samples
  mass : ∀ [Zoom], ∀rep α R, ∀ {μ : MeasureZ α} {q : Hy (Rule R)},
    Samples μ @q → Reads μ.mass (Rule.mass q)

  reads : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} {q : Hy (Rule R)} {f : α → B} {g : Hy (R → S)},
    Samples μ @q → ModelsOn f @g μ.set →
    Reads (integralZ μ f) (Rule.eval q g)

  /-- Only test on actual nodes of this sampler; still need some full lift. -/
  reads_nodes : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ : MeasureZ α} {q : Hy (Rule R)} {f : α → B} {g : Hy (R → S)},
    Samples μ @q → LiftsOn f μ.set →
    (∀ x ∈ μ.set, ∀ y : Hy R, Ev (y ∈ Rule.set q) → Reads x @y → Reads (f x) (g y)) →
    Reads (integralZ μ f) (Rule.eval q g)

  map : ∀ [Zoom], ∀rep α R, ∀rep β S,
    ∀ {μ : MeasureZ α} {q : Hy (Rule R)} {t : Set β} {f : α → β} {g : Hy (R → S)},
    Samples μ @q → ∀ h : Set.MapsTo f μ.set t, ModelsOn f @g μ.set →
    Samples (μ.map t f h) (Rule.map q g)

  -- MeasureZ
  finite_map : ∀ [Zoom], ∀rep α R, ∀rep β S,
    ∀ {μ : MeasureZ α} [μ.Finite] {t : Set β} {f : α → β} (h : Set.MapsTo f μ.set t),
    LiftsOn f μ.set → CompactZ t → (μ.map t f h).Finite

  -- MeasureZ.Crop
  integral : ∀ [Zoom], ∀rep α R, ∀cart B S,
    ∀ {μ ν : MeasureZ α} {t : Set α} {f : α → B},
    μ.Crop t ν → LiftsOn f μ.set → (∀ x ∈ μ.set, f x ≠ 0 → x ∈ t) →
    integralZ μ f = integralZ ν f

end GenericAPI

/-- Integration API independent of particular measures. **Assembly** uses
`[GenericTheory]`; do not assume individual subtheories in assembly providers. -/
class GenericTheory : Prop where
  toCompactTheory : GenericAPI.CompactTheory
  toSizeTheory : GenericAPI.SizeTheory
  toFubiniTheory : GenericAPI.FubiniTheory
  toBoundTheory : GenericAPI.BoundTheory
  toPositiveTheory : GenericAPI.PositiveTheory
  toSamplingTheory : GenericAPI.SamplingTheory

attribute [instance] GenericTheory.toCompactTheory GenericTheory.toSizeTheory
  GenericTheory.toFubiniTheory GenericTheory.toBoundTheory GenericTheory.toPositiveTheory
  GenericTheory.toSamplingTheory

namespace CompactZ
export GenericAPI.CompactTheory (empty singleton union insert of_finite iUnion prod pi image fst
  snd exists_isMaxOn exists_isMinOn exists_price exists_price_image sandwich price_imp_price
  uniform)
end CompactZ

namespace LiftsOn
export GenericAPI.CompactTheory (maxOn minOn)
export GenericAPI.FubiniTheory (integralZ_finite integralZ)
end LiftsOn

namespace Cart
export GenericAPI.SizeTheory (size_nonneg size_le_iff abs_coord_le_size size_zero size_eq_zero
  size_neg size_add_le size_smul size_k price_size high_size lifts_size)
end Cart

export GenericAPI.FubiniTheory (integralZ_swap_finite integralZ_swap integrableZ_integralZ)
export GenericAPI.BoundTheory (size_integralZ_le_or_zero size_integralZ_le abs_integralZ_le
  price_integralZ_finite high_integralZ_finite integralZ_eq_zero_of_mass_zero pos_of_mass_nonneg
  integralZ_mono_finite integralZ_anti_finite exists_price_integralZ)
export GenericAPI.PositiveTheory (integralZ_nonneg integralZ_mono abs_integralZ_le_integralZ_abs
  size_integralZ_le_integralZ_size norm_integralZ_le_integralZ_norm integralZ_mul_sq_le
  norm_integralZ_mul_sq_le)

namespace Rule.Valid
export GenericAPI.SamplingTheory (samples finite)
end Rule.Valid

namespace Samples
export GenericAPI.SamplingTheory (mass reads reads_nodes map)
end Samples

namespace MeasureZ
export GenericAPI.SamplingTheory (finite_map)
end MeasureZ

namespace MeasureZ.Crop
export GenericAPI.SamplingTheory (integral)
end MeasureZ.Crop

/-! ## Elementary support calculus -/

namespace SupportZ

variable {α R A B : Type} [Reps α R] {s : Set α}

theorem of_compact [Zero A] (hs : CompactZ s) (f : α → A) : SupportZ f s :=
  ⟨s, hs, fun _ h => h, fun _ h _ => h⟩

theorem of_support [Zero A] [Zero B] {f : α → A} {g : α → B} (hf : SupportZ f s)
    (h : ∀ x ∈ s, f x = 0 → g x = 0) : SupportZ g s :=
  let ⟨_, hu, hus, huv⟩ := hf
  ⟨_, hu, hus, fun x hx hne => huv x hx (fun e => hne (h x hx e))⟩

theorem congr [Zero A] {f g : α → A} (hf : SupportZ f s) (h : Set.EqOn f g s) : SupportZ g s :=
  hf.of_support fun _ hx e => (h hx).symm.trans e

theorem comp [Zero A] [Zero B] {f : α → A} (hf : SupportZ f s)
    (g : A → B) (h : g 0 = 0) : SupportZ (fun x => g (f x)) s :=
  hf.of_support fun _ _ e => (congrArg g e).trans h

theorem neg [NegZeroClass A] {f : α → A} (hf : SupportZ f s) : SupportZ (fun x => -f x) s :=
  hf.comp _ neg_zero

theorem mul_right [MulZeroClass A] {f : α → A} (hf : SupportZ f s)
    (g : α → A) : SupportZ (fun x => f x * g x) s :=
  hf.of_support (by intro x hx h; simp only [h, zero_mul])

theorem mul_left [MulZeroClass A] {g : α → A} (hg : SupportZ g s)
    (f : α → A) : SupportZ (fun x => f x * g x) s :=
  hg.of_support (by intro x hx h; simp only [h, mul_zero])

theorem smul_right [Zero A] [Zero B] [SMulWithZero A B] {f : α → A} (hf : SupportZ f s)
    (g : α → B) : SupportZ (fun x => f x • g x) s :=
  hf.of_support (by intro x hx h; simp only [h, zero_smul])

theorem smul_left [Zero B] [SMulZeroClass A B] {g : α → B} (hg : SupportZ g s)
    (f : α → A) : SupportZ (fun x => f x • g x) s :=
  hg.of_support (by intro x hx h; simp only [h, smul_zero])

variable [GenericAPI.CompactTheory]

theorem zero [Zero A] (s : Set α) : SupportZ (fun _ => (0 : A)) s :=
  ⟨∅, .empty, Set.empty_subset _, fun _ _ h => (h rfl).elim⟩

theorem pair [Zero A] [Zero B] {f : α → A} {g : α → B}
    (hf : SupportZ f s) (hg : SupportZ g s) :
    SupportZ (fun x => (f x, g x)) s := by
  obtain ⟨u, hu, hus, huf⟩ := hf
  obtain ⟨v, hv, hvs, hvg⟩ := hg
  refine ⟨u ∪ v, hu.union hv, Set.union_subset hus hvs, fun x hx hne => ?_⟩
  by_cases h : f x = 0
  · exact Or.inr (hvg x hx (fun e => hne (Prod.ext h e)))
  · exact Or.inl (huf x hx h)

theorem add [AddZeroClass A] {f g : α → A}
    (hf : SupportZ f s) (hg : SupportZ g s) :
    SupportZ (fun x => f x + g x) s :=
  (hf.pair hg).comp (fun x => x.1 + x.2) (zero_add _)

theorem sub [AddGroup A] {f g : α → A}
    (hf : SupportZ f s) (hg : SupportZ g s) :
    SupportZ (fun x => f x - g x) s :=
  (hf.pair hg).comp (fun x => x.1 - x.2) (sub_self _)

variable {β S : Type} [Reps β S] [Zero B] {f : α → β → B} {t : Set β}

theorem family (hf : SupportZ (Function.uncurry f) (s ×ˢ t)) :
    SupportFamilyZ f s t :=
  let ⟨_, hu, hs, hv⟩ := hf
  ⟨_, hu.snd, Set.image_subset_iff.mpr (fun _ h => (hs h).2),
    fun x hx y hy hne => ⟨(x,y), hv _ ⟨hx, hy⟩ hne, rfl⟩⟩

theorem family_swap (hf : SupportZ (Function.uncurry f) (s ×ˢ t)) :
    SupportFamilyZ (fun y x => f x y) t s :=
  let ⟨_, hu, hs, hv⟩ := hf
  ⟨_, hu.fst, Set.image_subset_iff.mpr (fun _ h => (hs h).1),
    fun y hy x hx hne => ⟨(x,y), hv _ ⟨hx, hy⟩ hne, rfl⟩⟩

end SupportZ

namespace SupportFamilyZ

variable {α β S B : Type} [Reps β S] [Zero B] {f : α → β → B} {s : Set α} {t : Set β}

theorem of_compact (ht : CompactZ t) (f : α → β → B) (s : Set α) : SupportFamilyZ f s t :=
  ⟨t, ht, fun _ h => h, fun _ _ _ hy _ => hy⟩

theorem slice (hf : SupportFamilyZ f s t) {x : α} (hx : x ∈ s) : SupportZ (f x) t :=
  let ⟨_, hu, ht, hv⟩ := hf
  ⟨_, hu, ht, hv x hx⟩

variable [GenericAPI.CompactTheory] {R : Type} [Reps α R]

theorem uncurry (hf : SupportFamilyZ f s t)
    (hg : SupportFamilyZ (fun y x => f x y) t s) :
    SupportZ (Function.uncurry f) (s ×ˢ t) :=
  let ⟨_, hv, hvt, hvf⟩ := hf
  let ⟨_, hu, hus, hug⟩ := hg
  ⟨_, hu.prod hv, Set.prod_mono hus hvt, fun _ h hne =>
    ⟨hug _ h.2 _ h.1 hne, hvf _ h.1 _ h.2 hne⟩⟩

theorem uncurry_of_compact (hf : SupportFamilyZ f s t) (hs : CompactZ s) :
    SupportZ (Function.uncurry f) (s ×ˢ t) :=
  hf.uncurry (.of_compact hs ..)

end SupportFamilyZ

section

variable [Zoom] {α R B S C T : Type} [Reps α R] [Reps B S] [Reps C T]
variable {μ : MeasureZ α} {f : α → B}

theorem LiftsOn.integrableZ [Zero B] [μ.Finite] (hf : LiftsOn f μ.set) :
    IntegrableZ f μ := ⟨hf, .of_compact μ.compact_set f⟩

theorem Lifts.integrableZ [Zero B] (hf : Lifts f) (μ : MeasureZ α) [μ.Finite] :
    IntegrableZ f μ :=
  let ⟨_, hg⟩ := hf
  LiftsOn.integrableZ ⟨_, fun _ _ => hg (Set.mem_univ _)⟩

namespace IntegrableZ

theorem congr [Zero B] {g : α → B}
    (hf : IntegrableZ f μ) (h : Set.EqOn f g μ.set) : IntegrableZ g μ :=
  let ⟨_, hf'⟩ := hf.lifts
  ⟨⟨_, fun _ hx _ h' => h hx ▸ hf' hx h'⟩, hf.support.congr h⟩

theorem comp [Zero B] [Zero C] (hf : IntegrableZ f μ) {g : B → C}
    (hg : Lifts g) (h : g 0 = 0) : IntegrableZ (fun x => g (f x)) μ :=
  let ⟨f', hf'⟩ := hf.lifts
  let ⟨g', hg'⟩ := hg
  ⟨⟨fun x => g' (f' x), fun _ hx _ h' => hg' (Set.mem_univ _) (hf' hx h')⟩, hf.support.comp g h⟩

theorem const [Zero B] (μ : MeasureZ α) [μ.Finite] (b : B) :
    IntegrableZ (fun _ => b) μ :=
  LiftsOn.integrableZ ⟨fun _ => rep b, fun _ _ _ _ => .rep _⟩

theorem neg [AddCommGroup B] [AddCommGroup S] [RepsGroup B S] (hf : IntegrableZ f μ) :
    IntegrableZ (fun x => -f x) μ :=
  hf.comp (g := fun x => -x) ⟨fun x => -x, fun _ _ _ h => h.neg⟩ neg_zero

section Mul
variable [MulZeroClass B] [Mul S] [RepsMul B S] {g : α → B}

theorem mul_right (hf : IntegrableZ f μ) (hg : LiftsOn g μ.set) :
    IntegrableZ (fun x => f x * g x) μ :=
  let ⟨f', hf'⟩ := hf.lifts
  let ⟨g', hg'⟩ := hg
  ⟨⟨fun x => f' x * g' x, fun _ hx _ h => (hf' hx h).mul (hg' hx h)⟩, hf.support.mul_right g⟩

theorem mul_left (hg : IntegrableZ g μ) (hf : LiftsOn f μ.set) :
    IntegrableZ (fun x => f x * g x) μ :=
  let ⟨f', hf'⟩ := hf
  let ⟨g', hg'⟩ := hg.lifts
  ⟨⟨fun x => f' x * g' x, fun _ hx _ h => (hf' hx h).mul (hg' hx h)⟩, hg.support.mul_left f⟩

theorem mul (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x => f x * g x) μ := hf.mul_right hg.lifts

end Mul

section SMul
variable [Zero B] [Zero C] [SMulWithZero B C] [SMul S T] [RepsSMul B S C T] {g : α → C}

theorem smul_right (hf : IntegrableZ f μ) (hg : LiftsOn g μ.set) :
    IntegrableZ (fun x => f x • g x) μ :=
  let ⟨f', hf'⟩ := hf.lifts
  let ⟨g', hg'⟩ := hg
  ⟨⟨fun x => f' x • g' x, fun _ hx _ h => (hf' hx h).smul (hg' hx h)⟩, hf.support.smul_right g⟩

theorem smul_left (hg : IntegrableZ g μ) (hf : LiftsOn f μ.set) :
    IntegrableZ (fun x => f x • g x) μ :=
  let ⟨f', hf'⟩ := hf
  let ⟨g', hg'⟩ := hg.lifts
  ⟨⟨fun x => f' x • g' x, fun _ hx _ h => (hf' hx h).smul (hg' hx h)⟩, hg.support.smul_left f⟩

theorem smul (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x => f x • g x) μ := hf.smul_right hg.lifts

include S in
theorem const_smul (hg : IntegrableZ g μ) (b : B) :
    IntegrableZ (fun x => b • g x) μ :=
  hg.smul_left (f := fun _ => b) ⟨fun _ => rep b, fun _ _ _ _ => .rep _⟩

end SMul

variable [GenericAPI.CompactTheory]

theorem zero [Zero B] (μ : MeasureZ α) : IntegrableZ (fun _ => (0 : B)) μ :=
  ⟨⟨fun _ => rep (0 : B), fun _ _ _ _ => .rep _⟩, .zero μ.set⟩

theorem pair [Zero B] [Zero C] {g : α → C} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x => (f x, g x)) μ :=
  let ⟨f', hf'⟩ := hf.lifts
  let ⟨g', hg'⟩ := hg.lifts
  ⟨⟨fun x => (f' x, g' x), fun _ hx _ h => (hf' hx h).pair (hg' hx h)⟩,
    hf.support.pair hg.support⟩

variable [AddCommGroup B] [AddCommGroup S] [RepsGroup B S] {g : α → B}

theorem add (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x => f x + g x) μ :=
  (hf.pair hg).comp (g := fun x => x.1 + x.2)
    ⟨fun x => x.1 + x.2, fun _ _ _ h => h.fst.add h.snd⟩ (zero_add _)

theorem sub (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x => f x - g x) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type} {s : Finset ι} {f : ι → α → B}
    (h : ∀ i ∈ s, IntegrableZ (f i) μ) :
    IntegrableZ (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end IntegrableZ

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
