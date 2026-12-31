module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Sparse torus Fourier theory: API

Use `[TorusTheory]`. See also `Core` for definitions and elementary
algebra (which do not need this hypothesis).

Given liftability and periodicity, coefficients test the function
faithfully under the sole extra hypothesis of **finite difference order**.
Even with a hyperfinite lattice, we can detect zero, translate masks on
frequency support back to difference/order properties, and transfer bounds
and analyticity.

Take care: Haar is positive (on integrable functions), **not**
positive-definite in general, even on smooth functions. A function
supported near the origin in all phases may have zero Haar mass because
the dimension can be super-standard. On finite-order functions we give a
positive-definiteness result.

Proofs separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

namespace Phase

variable [Request] [Design] [Block] [Loom]

/-- Frequency array supported at single sites. The word-frequency
bound `Price 0` is a coarse restriction (`Short` is sufficient). -/
structure Input {A R : Type} [Reps A R] [Zero A] (b : Site → Word → A) : Prop where
  lifts : LiftsOn (Function.uncurry b) {p | IntWord p.2}
  zero (i : Site) : b i 0 = 0
  bound (i : Site) (w : Word) : IntWord w → b i w ≠ 0 → Price 0 w

/-- Synthesis at single sites. -/
@[expose] def render {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] (b : Site → Word → A) (θ : Phase) : A :=
  ∫ᶻ i, (∫ᶻ w, (single i w).wave θ • b i w ∂gridZ) ∂siteZ

/-- Pull back along a liftable site permutation. -/
@[expose] def reindex (e : Site ≃ Site) (he : Lifts e) (θ : Phase) : Phase :=
  ⟨fun i => θ (e i),
    let ⟨f,hf⟩ := he
    ⟨fun i => rep θ (f i), fun _ h _ hx => Reads.rep θ (hf h hx)⟩⟩

@[simp] theorem reindex_apply (e : Site ≃ Site) (he : Lifts e) (θ : Phase) (i) :
    reindex e he θ i = θ (e i) := rfl

end Phase

namespace TorusAPI

open Phase
open scoped ComplexConjugate
open Classical

local macro "∀loom, " e:term : term =>
  `(∀ [Request] [Design] [Block] [Loom], $e)

local macro "∀cart " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

local macro "∀cc " A:ident R:ident ", " e:term : term =>
  `(∀cart $A $R, ∀ [Module KC $A] [IsScalarTower K KC $A], $e)

class SpaceTheory : Prop where
  -- Phase
  priceFinite : ∀loom, PriceFinite Phase
  priceComplete : ∀loom, PriceComplete Phase
  high_iff : ∀loom, ∀ {p : ℝ} {θ : Phase}, High p θ ↔ ∀ i, High p (θ i)
  cube_compact : ∀loom, CompactZ cube
  /-- Any coordinate interval box is compact. -/
  box_compact : ∀loom, ∀ a b : Phase,
    CompactZ {θ : Phase | ∀ i c, θ i c ∈ Set.Icc (a i c) (b i c)}
  /-- Any price ball lies in a compact set. -/
  exists_compact : ∀loom, ∀ p : ℝ, ∃ s, CompactZ s ∧ ∀ θ : Phase, Price p θ → θ ∈ s
  exists_price_compact : ∀loom, ∀ {s : Set Phase}, CompactZ s → ∃ p, ∀ θ ∈ s, Price p θ
  reduce : ∀loom, ∀ θ : Phase, ∃ k : Phase, Label k ∧ θ + (2 * K.pi) • k ∈ cube

  /-- A liftable scalar size realizing the maximum price-test. -/
  exists_size : ∀loom, ∃ g : Phase → K, Lifts g ∧ ∀ θ p, Price p (g θ) ↔ Price p θ

  -- Phase.Per
  exists_cube : ∀loom, ∀ {A : Type} {f : Phase → A}, Per f →
    ∀ θ, ∃ φ ∈ cube, f θ = f φ
  exists_price : ∀loom, ∀cart A R, ∀ {f : Phase → A}, Per f → Lifts f →
    ∃ p, ∀ θ, Price p (f θ)

class DotTheory : Prop where
  -- Phase
  dot_def : ∀loom, ∀ k θ : Phase,
    k.dot θ = ∫ᶻ i, (∑ c, k i c * θ i c) ∂siteZ
  lifts_dot : ∀loom, Lifts (Function.uncurry dot)
  dot_comm : ∀loom, ∀ k θ : Phase, k.dot θ = θ.dot k
  dot_single : ∀loom, ∀ (k : Phase) i w, k.dot (single i w) = ∑ c, k i c * w c
  single_dot : ∀loom, ∀ i w (θ : Phase), (single i w).dot θ = ∑ c, w c * θ i c
  price_dot : ∀loom, ∀ {p q} {k θ : Phase},
    Price p k → Price q θ → Price (p + q - Jj) (k.dot θ)
  /-- Arcs pair bilinearly despite no price bounds. -/
  arc_dot : ∀loom, ∀ {k θ : K → Phase},
    Arc k → Arc θ → Arc (fun t => (k t).dot (θ t))
  lifts_wave : ∀loom, Lifts (Function.uncurry wave)
  zero_dot : ∀loom, ∀ θ : Phase, (0 : Phase).dot θ = 0
  add_dot : ∀loom, ∀ k l θ : Phase, (k + l).dot θ = k.dot θ + l.dot θ
  sub_dot : ∀loom, ∀ k l θ : Phase, (k - l).dot θ = k.dot θ - l.dot θ
  neg_dot : ∀loom, ∀ k θ : Phase, (-k).dot θ = -k.dot θ
  smul_dot : ∀loom, ∀ (c : K) (k θ : Phase), (c • k).dot θ = c * k.dot θ
  dot_zero : ∀loom, ∀ k : Phase, k.dot 0 = 0
  dot_add : ∀loom, ∀ k θ φ : Phase, k.dot (θ + φ) = k.dot θ + k.dot φ
  dot_sub : ∀loom, ∀ k θ φ : Phase, k.dot (θ - φ) = k.dot θ - k.dot φ
  dot_neg : ∀loom, ∀ k θ : Phase, k.dot (-θ) = -k.dot θ
  dot_smul : ∀loom, ∀ (c : K) (k θ : Phase), k.dot (c • θ) = c * k.dot θ
  zero_wave : ∀loom, ∀ θ : Phase, (0 : Phase).wave θ = 1
  add_wave : ∀loom, ∀ k l θ : Phase, (k + l).wave θ = k.wave θ * l.wave θ
  sub_wave : ∀loom, ∀ k l θ : Phase, (k - l).wave θ = k.wave θ / l.wave θ
  neg_wave : ∀loom, ∀ k θ : Phase, (-k).wave θ = (k.wave θ)⁻¹
  wave_zero : ∀loom, ∀ k : Phase, k.wave 0 = 1
  wave_add : ∀loom, ∀ k θ φ : Phase, k.wave (θ + φ) = k.wave θ * k.wave φ
  wave_sub : ∀loom, ∀ k θ φ : Phase, k.wave (θ - φ) = k.wave θ / k.wave φ
  wave_neg : ∀loom, ∀ k θ : Phase, k.wave (-θ) = (k.wave θ)⁻¹

  per_wave_iff : ∀loom, ∀ {k : Phase}, Per (wave k) ↔ Label k
  wave_injective : ∀loom, Function.Injective wave
  wave_single_eq_one : ∀loom, ∀ {k : Phase} {i : Site},
    (∀ w, k.wave (single i w) = 1) ↔ k i = 0

  single_wave_deck_one : ∀loom, ∀ {i : Site} {w : Word},
    (single i w).wave deck = 1 ↔ EvenWord w
  red_single : ∀loom, ∀ {i : Site} {w : Word}, Red (single i w) ↔ OddWord w

  -- Phase.AtMost
  dot_price : ∀loom, ∀ {n} {p q} {k θ : Phase},
    AtMost n k → Price p k → Price q θ → Price (p + q) (k.dot θ)
  /-- Analyticity in a moving phase. -/
  arc_wave : ∀loom, ∀ {n} {p} {k : Phase} {θ : K → Phase},
    AtMost n k → Price (-p) k → Arc θ → (∀ t ∈ delta, Price p (θ t - θ 0)) →
    Arc (fun t => k.wave (θ t))
  order_wave : ∀loom, ∀ {n} {k : Phase}, AtMost n k → Order n (wave k)

  -- Phase.Label
  dot_int : ∀loom, ∀ {k l : Phase}, Label k → Label l → IntK (k.dot l)
  per_wave : ∀loom, ∀ {k : Phase}, Label k → Per (wave k)
  red_iff : ∀loom, ∀ {k : Phase}, Label k → (Red k ↔ k.wave deck ≠ 1)

class HaarTheory : Prop where
  -- Phase
  haar_finite : ∀loom, haar.Finite
  haar_mass : ∀loom, haar.mass = 1
  haar_pos : ∀loom, haar.Pos
  haar_const : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
      [Cart A] (a : A),
    (∫ᶻ _, a ∂haar) = a
  haar_translate : ∀loom, ∀cart A R, ∀ {f : Phase → A},
    Lifts f → Per f → ∀ φ, (∫ᶻ θ, f (θ + φ) ∂haar) = integralZ haar f
  /-- Surjective additive substitutions, provided the composition is periodic. -/
  haar_comp : ∀loom, ∀cart A R,
    ∀ {g : Phase → Phase} {f : Phase → A},
    Lifts g → (∀ θ φ, g (θ + φ) = g θ + g φ) → Function.Surjective g →
    Lifts f → Per f → Per (fun θ => f (g θ)) →
    (∫ᶻ θ, f (g θ) ∂haar) = integralZ haar f
  haar_neg : ∀loom, ∀cart A R, ∀ {f : Phase → A},
    Lifts f → Per f → (∫ᶻ θ, f (-θ) ∂haar) = integralZ haar f
  price_haar : ∀loom, ∀cart A R, ∀ {f : Phase → A} {p : ℝ},
    Lifts f → (∀ θ, Price p (f θ)) → Price p (integralZ haar f)
  haar_wave_of_ne : ∀loom, ∀ {k : Phase},
    Label k → k ≠ 0 → integralZ haar (wave k) = 0

class CoeffTheory : Prop where
  -- Phase
  lifts_coeff : ∀loom, ∀cc A R, ∀ {f : Phase → A},
    Lifts f → Lifts (coeff f)

  liftsOn_coeff : ∀loom, ∀cc A R, ∀ {X S : Type} [Reps X S] {s : Set X}
      {f : X → Phase → A} {k : X → Phase},
    LiftsOn (Function.uncurry f) (s ×ˢ Set.univ) → LiftsOn k s →
    LiftsOn (fun x => coeff (f x) (k x)) s

  coeff_zero_label : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A] (f : Phase → A),
    coeff f 0 = integralZ haar f

  price_coeff : ∀loom, ∀cc A R, ∀ [PriceSMul KC A] {f : Phase → A} {p},
    Lifts f → (∀ θ, Price p (f θ)) → ∀ k, Price p (coeff f k)

  coeff_translate : ∀loom, ∀cc A R, ∀ {f : Phase → A} {k},
    Lifts f → Per f → Label k →
    ∀ φ, coeff (fun θ => f (θ + φ)) k = k.wave φ • coeff f k
  coeff_reflect : ∀loom, ∀cc A R, ∀ {f : Phase → A} {k},
    Lifts f → Per f → Label k →
    coeff (fun θ => f (-θ)) k = coeff f (-k)
  coeff_modulate : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A]
      (f : Phase → A) (a k : Phase),
    coeff (fun θ => a.wave θ • f θ) k = coeff f (k-a)

  coeff_wave : ∀loom, ∀ {a k : Phase}, Label a → Label k →
    coeff (wave a) k = if a = k then 1 else 0

  coeff_const : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A] [IsScalarTower K KC A]
      (x : A) {k}, Label k →
    coeff (fun _ => x) k = if k = 0 then x else 0

  coeff_conj : ∀loom, ∀ (f : Phase → KC) (k),
    coeff (fun θ => conj (f θ)) k = conj (coeff f (-k))

  coeff_integralZ : ∀loom, ∀cc A R, ∀ {X S : Type} [Reps X S]
      {μ : MeasureZ X} [μ.Finite] {f : X → Phase → A},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ) →
    ∀ k, coeff (fun θ => ∫ᶻ x, f x θ ∂μ) k = ∫ᶻ x, coeff (f x) k ∂μ

  signal_neg : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A] {f : Phase → A} {k},
    Signal f (-k) ↔ Signal f k

  signal_k : ∀loom, ∀ {f : Phase → K} {k}, Signal f k ↔ coeff (fun θ => (f θ : KC)) k ≠ 0

  signal_complex : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A] [IsScalarTower K KC A]
      {f : Phase → A} {k},
    Signal f k ↔ coeff f k ≠ 0 ∨ coeff f (-k) ≠ 0

class SparseTheory : Prop where
  -- Phase
  price_of_coeff : ∀loom, ∀cc A R, ∀ [PriceSMul KC A] {n : ℕ} {f : Phase → A} {p : ℝ},
    Lifts f → Per f → Order n f →
    (∀ k, Label k → coeff f k ≠ 0 → Price 0 k) →
    (∀ k, Label k → Price p (coeff f k)) →
    ∀ θ, Price (p - n * Jj) (f θ)

  zero_of_coeff : ∀loom, ∀cc A R, ∀ {f : Phase → A},
    Lifts f → Per f → Spectral f →
    (∀ k, Label k → coeff f k = 0) →
    ∀ θ, f θ = 0

  eq_of_coeff : ∀loom, ∀cc A R, ∀ {f g : Phase → A},
    Lifts f → Per f → Spectral f →
    Lifts g → Per g → Spectral g →
    (∀ k, Label k → coeff f k = coeff g k) →
    f = g

  zero_of_no_signal : ∀loom, ∀cart A R, ∀ {f : Phase → A},
    Lifts f → Per f → Spectral f →
    (∀ k, Label k → ¬ Signal f k) →
    ∀ θ, f θ = 0

  atMost_of_signal : ∀loom, ∀cart A R, ∀ {n : ℕ} {f : Phase → A},
    Lifts f → Per f → Order n f →
    ∀ k, Label k → Signal f k → AtMost n k

  order_iff_signal : ∀loom, ∀cart A R, ∀ {n : ℕ} {f : Phase → A},
    Lifts f → Per f → Spectral f →
    (Order n f ↔ ∀ k, Label k → Signal f k → AtMost n k)

  atMost_of_coeff : ∀loom, ∀cc A R, ∀ {n : ℕ} {f : Phase → A},
    Lifts f → Per f → Order n f →
    ∀ k, Label k → coeff f k ≠ 0 → AtMost n k

  order_iff_coeff : ∀loom, ∀cc A R, ∀ {n : ℕ} {f : Phase → A},
    Lifts f → Per f → Spectral f →
    (Order n f ↔ ∀ k, Label k → coeff f k ≠ 0 → AtMost n k)

  /-- Frequency characterization of dependence on any site set. -/
  depends_iff : ∀loom, ∀cart A R, ∀ {f : Phase → A} {s : Set Site},
    Lifts f → Per f → Spectral f →
    ((∀ θ φ : Phase, (∀ i ∈ s, θ i = φ i) → f θ = f φ) ↔
      ∀ k, Label k → Signal f k → ∀ i, k i ≠ 0 → i ∈ s)

  eigen_iff : ∀loom, ∀cc A R, ∀ {f : Phase → A} {φ : Phase} {c : KC},
    Lifts f → Per f → Spectral f →
    ((∀ θ, f (θ+φ) = c • f θ) ↔
      ∀ k, Label k → coeff f k ≠ 0 → k.wave φ = c)

  eigen_iff_signal : ∀loom, ∀cart A R, ∀ {f : Phase → A} {φ : Phase} {c : K},
    Lifts f → Per f → Spectral f →
    ((∀ θ, f (θ+φ) = c • f θ) ↔
      ∀ k, Label k → Signal f k → k.wave φ = c)

  /-- Haar detects nonnegative nonzero liftable periodic functions
  of finite order. -/
  zero_of_haar_zero : ∀loom, ∀ {f : Phase → K},
    Lifts f → Per f → Spectral f → (∀ θ, 0 ≤ f θ) →
    integralZ haar f = 0 → ∀ θ, f θ = 0

class StainTheory : Prop where
  -- Phase
  stain_coeff : ∀loom, ∀cc A R, ∀cc B S, ∀cc C T, ∀ {f : Phase → A} {g : Phase → B},
    Lifts f → Per f → Lifts g →
    ∀ (e : A →ₗ[KC] B →ₗ[KC] C) k {l}, Label l →
    coeff (fun φ => coeff (fun θ => e (f (θ+φ)) (g θ)) k) l =
      e (coeff f l) (coeff g (k-l))

  /-- Frequency interaction for bilinear images. -/
  stain : ∀loom, ∀cc A R, ∀cc B S, ∀cc C T, ∀ {f : Phase → A} {g : Phase → B},
    Lifts f → Per f → Spectral f →
    Lifts g →
    ∀ k (e : A →ₗ[KC] B →ₗ[KC] C),
    coeff (fun θ => e (f θ) (g θ)) k ≠ 0 →
    ∃ l, Label l ∧ e (coeff f l) (coeff g (k-l)) ≠ 0

  stain_mul : ∀loom, ∀ {f g : Phase → KC},
    Lifts f → Per f → Spectral f →
    Lifts g →
    ∀ {k}, Label k → coeff (fun θ => f θ * g θ) k ≠ 0 →
    ∃ a b, Label a ∧ Label b ∧ a + b = k ∧ coeff f a ≠ 0 ∧ coeff g b ≠ 0

  stain_signal : ∀loom, ∀cart A R, ∀cart B S, ∀ {C : Type} [AddCommGroup C] [Module K C]
      {f : Phase → A} {g : Phase → B},
    Lifts f → Per f → Spectral f →
    Lifts g →
    ∀ {k}, Label k → ∀ e : A →ₗ[K] B →ₗ[K] C,
    Signal (fun θ => e (f θ) (g θ)) k →
    ∃ a b, Label a ∧ Label b ∧ a + b = k ∧ Signal f a ∧ Signal g b

  /-- Frequency interaction under additional testing, e.g. a spatial WF test. -/
  stain_integralZ : ∀loom, ∀cc A R, ∀cc B S, ∀cc C T,
    ∀ {X U : Type} [Reps X U] {μ : MeasureZ X} [μ.Finite]
      {f : X → Phase → A} {g : X → Phase → B} {n : ℕ},
    LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ) →
    LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ) →
    (∀ x ∈ μ.set, Per (f x)) →
    (∀ x ∈ μ.set, Order n (f x)) →
    ∀ k (e : A →ₗ[KC] B →ₗ[KC] C),
    (∫ᶻ x, coeff (fun θ => e (f x θ) (g x θ)) k ∂μ) ≠ 0 →
    ∃ l, Label l ∧ (∫ᶻ x, e (coeff (f x) l) (coeff (g x) (k-l)) ∂μ) ≠ 0

class FlowTheory : Prop where
  -- Phase
  arc_coeff : ∀loom, ∀cc A R, ∀ {f : K → Phase → A},
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ θ, Arc (fun t => f t θ)) →
    ∀ k, Arc (fun t => coeff (f t) k)

  arc_of_coeff : ∀loom, ∀cc A R, ∀ {f : K → Phase → A} {n : ℕ},
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ t ∈ delta, Per (f t)) →
    (∀ t ∈ delta, Order n (f t)) →
    (∀ t ∈ delta, ∀ k, Label k → coeff (f t) k ≠ 0 → Price 0 k) →
    (∀ k, Label k → Arc (fun t => coeff (f t) k)) →
    ∀ θ, Arc (fun t => f t θ)

  arc_shift : ∀loom, ∀cart A R, ∀ {f : K → Phase → A} {n : ℕ},
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ t ∈ delta, Per (f t)) →
    (∀ t ∈ delta, Order n (f t)) →
    (∀ t ∈ delta, ∀ k, Label k → Signal (f t) k → Price 0 k) →
    (∀ θ, Arc (fun t => f t θ)) →
    ∀ {θ : K → Phase}, Arc θ → (∀ t ∈ delta, Price 0 (θ t - θ 0)) →
    Arc (fun t => f t (θ t))

  arc_shift_complex : ∀loom, ∀cc A R, ∀ {f : K → Phase → A} {n : ℕ},
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ t ∈ delta, Per (f t)) →
    (∀ t ∈ delta, Order n (f t)) →
    (∀ t ∈ delta, ∀ k, Label k → coeff (f t) k ≠ 0 → Price 0 k) →
    (∀ θ, Arc (fun t => f t θ)) →
    ∀ {θ : K → Phase}, Arc θ → (∀ t ∈ delta, Price 0 (θ t - θ 0)) →
    Arc (fun t => f t (θ t))

  hasDifZ_wave : ∀loom, ∀ k θ v : Phase,
    HasDifZ (wave k) θ v (KC.I * k.dot v * k.wave θ)

  haar_hasDifZ : ∀loom, ∀cart A R, ∀ {f g : Phase → A} {v : Phase},
    Lifts f → Per f → Lifts g → (∀ θ, HasDifZ f θ v (g θ)) →
    integralZ haar g = 0

  coeff_hasDifZ : ∀loom, ∀cc A R, ∀ {f g : Phase → A} {v : Phase},
    Lifts f → Per f → Lifts g → (∀ θ, HasDifZ f θ v (g θ)) →
    ∀ {k}, Label k → coeff g k = (KC.I * k.dot v) • coeff f k

  per_difZ : ∀loom, ∀cart A R, ∀ {f : Phase → A},
    Per f → ∀ v, Per (fun θ => difZ f θ v)

  order_hasDifZ : ∀loom, ∀cart A R, ∀ {n : ℕ} {f g : Phase → A} {v : Phase},
    Order n f → (∀ θ, HasDifZ f θ v (g θ)) → Order n g

  order_limit : ∀loom, ∀cart A R, ∀ {n : ℕ} {f : ℕ → Phase → A} {g : Phase → A},
    (∀ j, Order n (f j)) → (∀ θ, Convs (fun j => f j θ) (g θ)) → Order n g

class RenderTheory : Prop where
  -- Phase
  liftsOn_render : ∀loom, ∀cc A R,
    ∀ {X S : Type} [Reps X S] {s : Set X} {b : X → Site → Word → A},
    (∀ x ∈ s, Input (b x)) →
    LiftsOn (fun p : X × Site × Word => b p.1 p.2.1 p.2.2)
      {p | p.1 ∈ s ∧ IntWord p.2.2} →
    LiftsOn (fun p : X × Phase => render (b p.1) p.2) (s ×ˢ Set.univ)

  arc_render : ∀loom, ∀cc A R, ∀ {b : K → Site → Word → A},
    (∀ t ∈ delta, Input (b t)) →
    (∀ i w, IntWord w → Arc (fun t => b t i w)) →
    ∀ θ, Arc (fun t => render (b t) θ)

  per_render : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A] (b : Site → Word → A),
    Per (render b)

  order_render : ∀loom, ∀ {A : Type} [AddCommGroup A] [Module K A]
      [Prices A] [Arcs A] [Cart A] [Module KC A] (b : Site → Word → A),
    Order 1 (render b)

  -- Phase.Input
  lifts_render : ∀loom, ∀cc A R, ∀ {b : Site → Word → A},
    Input b → Lifts (render b)

  coeff_render_single : ∀loom, ∀cc A R, ∀ {b : Site → Word → A},
    Input b → ∀ i {w}, IntWord w →
    coeff (render b) (single i w) = b i w

  coeff_render_ne : ∀loom, ∀cc A R, ∀ {b : Site → Word → A},
    Input b → ∀ {k}, Label k → coeff (render b) k ≠ 0 →
    ∃ i w, IntWord w ∧ k = single i w ∧ b i w ≠ 0

  price_render : ∀loom, ∀cc A R, ∀ [PriceSMul KC A] {b : Site → Word → A} {p},
    Input b → (∀ i w, IntWord w → Price p (b i w)) →
    ∀ θ, Price (p - Jj) (render b θ)

  /-- Pair an arbitrary field against a single-site synthesis.
  Bilinear (balanced) version. -/
  pair_render : ∀loom, ∀cc A R, ∀cc B S, ∀cart C T,
    ∀ {b : Site → Word → A}, Input b → ∀ {g : Phase → B}, Lifts g →
    ∀ e : A →ₗ[K] B →ₗ[K] C, (∀ (c : KC) x y, e (c • x) y = e x (c • y)) →
    (∫ᶻ θ, e (render b θ) (g θ) ∂haar) =
    ∫ᶻ i, (∫ᶻ w, e (b i w) (coeff g (-(single i w))) ∂gridZ) ∂siteZ

  /-- Pair an arbitrary field against a single-site synthesis.
  Hermitian (conjugate-balanced) version. -/
  pair_render_conj : ∀loom, ∀cc A R, ∀cc B S, ∀cart C T,
    ∀ {b : Site → Word → A}, Input b → ∀ {g : Phase → B}, Lifts g →
    ∀ e : A →ₗ[K] B →ₗ[K] C, (∀ (c : KC) x y, e (c • x) y = e x (conj c • y)) →
    (∫ᶻ θ, e (render b θ) (g θ) ∂haar) =
    ∫ᶻ i, (∫ᶻ w, e (b i w) (coeff g (single i w)) ∂gridZ) ∂siteZ

class ReindexTheory : Prop where
  -- Phase
  lifts_reindex : ∀loom, ∀ (e : Site ≃ Site) (he : Lifts e), Lifts (reindex e he)
  surjective_reindex : ∀loom, ∀ (e : Site ≃ Site) (he : Lifts e),
    Function.Surjective (reindex e he)
  reindex_label : ∀loom, ∀ (e : Site ≃ Site) (he : Lifts e) {k},
    Label (reindex e he k) ↔ Label k
  reindex_single : ∀loom, ∀ (e : Site ≃ Site) (he : Lifts e) i w,
    reindex e he (single i w) = single (e.symm i) w
  dot_reindex : ∀loom, ∀ (e : Site ≃ Site) (he : Lifts e) k θ,
    dot (reindex e he k) (reindex e he θ) = dot k θ
  haar_reindex : ∀loom, ∀cart A R, ∀ (e : Site ≃ Site) (he : Lifts e) {f : Phase → A},
    Lifts f → Per f →
    (∫ᶻ θ, f (reindex e he θ) ∂haar) = integralZ haar f

  coeff_reindex : ∀loom, ∀cc A R, ∀ (e : Site ≃ Site) (he : Lifts e)
      {f : Phase → A},
    Lifts f → Per f → ∀ {k}, Label k →
    coeff (fun θ => f (reindex e he θ)) k = coeff f (reindex e he k)
  per_reindex : ∀loom, ∀ {A : Type} (e : Site ≃ Site) (he : Lifts e) {f : Phase → A},
    Per f → Per (fun θ => f (reindex e he θ))
  order_reindex : ∀loom, ∀ {A : Type} [Zero A] [Sub A] (e : Site ≃ Site) (he : Lifts e)
      {n} {f : Phase → A},
    Order n f → Order n (fun θ => f (reindex e he θ))
  render_reindex : ∀loom, ∀cc A R, ∀ (e : Site ≃ Site) (he : Lifts e)
      {b : Site → Word → A},
    Input b → ∀ θ,
    render (fun i => b (e i)) (reindex e he θ) = render b θ

end TorusAPI

/-- Sparse phase Fourier theory. Use this bundled contract in assembly. -/
class TorusTheory : Prop where
  toSpaceTheory : TorusAPI.SpaceTheory
  toDotTheory : TorusAPI.DotTheory
  toHaarTheory : TorusAPI.HaarTheory
  toCoeffTheory : TorusAPI.CoeffTheory
  toSparseTheory : TorusAPI.SparseTheory
  toStainTheory : TorusAPI.StainTheory
  toFlowTheory : TorusAPI.FlowTheory
  toRenderTheory : TorusAPI.RenderTheory
  toReindexTheory : TorusAPI.ReindexTheory

attribute [instance] TorusTheory.toSpaceTheory TorusTheory.toDotTheory TorusTheory.toHaarTheory
  TorusTheory.toCoeffTheory TorusTheory.toSparseTheory TorusTheory.toStainTheory
  TorusTheory.toFlowTheory TorusTheory.toRenderTheory TorusTheory.toReindexTheory

namespace Phase
export TorusAPI.SpaceTheory (priceFinite priceComplete high_iff cube_compact box_compact
  exists_compact exists_price_compact reduce exists_size)
export TorusAPI.DotTheory (dot_def lifts_dot dot_comm dot_single single_dot price_dot arc_dot
  lifts_wave zero_dot add_dot sub_dot neg_dot smul_dot dot_zero dot_add dot_sub dot_neg dot_smul
  zero_wave add_wave sub_wave neg_wave wave_zero wave_add wave_sub wave_neg per_wave_iff
  wave_injective wave_single_eq_one single_wave_deck_one red_single)
export TorusAPI.HaarTheory (haar_finite haar_mass haar_pos haar_const haar_translate haar_comp
  haar_neg price_haar haar_wave_of_ne)
export TorusAPI.CoeffTheory (lifts_coeff liftsOn_coeff coeff_zero_label price_coeff
  coeff_translate coeff_reflect coeff_modulate coeff_wave coeff_const coeff_conj coeff_integralZ
  signal_neg signal_k signal_complex)
export TorusAPI.SparseTheory (price_of_coeff zero_of_coeff eq_of_coeff zero_of_no_signal
  atMost_of_signal order_iff_signal atMost_of_coeff order_iff_coeff depends_iff eigen_iff
  eigen_iff_signal zero_of_haar_zero)
export TorusAPI.StainTheory (stain_coeff stain stain_mul stain_signal stain_integralZ)
export TorusAPI.FlowTheory (arc_coeff arc_of_coeff arc_shift arc_shift_complex hasDifZ_wave
  haar_hasDifZ coeff_hasDifZ per_difZ order_hasDifZ order_limit)
export TorusAPI.RenderTheory (liftsOn_render arc_render per_render order_render)
export TorusAPI.ReindexTheory (lifts_reindex surjective_reindex reindex_label reindex_single
  dot_reindex haar_reindex coeff_reindex per_reindex order_reindex render_reindex)
end Phase

namespace Phase.Per
export TorusAPI.SpaceTheory (exists_cube exists_price)
end Phase.Per

namespace Phase.AtMost
export TorusAPI.DotTheory (dot_price arc_wave order_wave)
end Phase.AtMost

namespace Phase.Label
export TorusAPI.DotTheory (dot_int per_wave red_iff)
end Phase.Label

namespace Phase.Input
export TorusAPI.RenderTheory (lifts_render coeff_render_single coeff_render_ne price_render
  pair_render pair_render_conj)
end Phase.Input

attribute [instance] TorusAPI.SpaceTheory.priceFinite TorusAPI.SpaceTheory.priceComplete
  TorusAPI.HaarTheory.haar_finite TorusAPI.HaarTheory.haar_pos

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
