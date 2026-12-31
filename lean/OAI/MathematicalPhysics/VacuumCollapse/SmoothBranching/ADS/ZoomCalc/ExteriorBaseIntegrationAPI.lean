module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Integration: Cartesian API

Main integral identities. At this cut the substantive facts are collected
in a contract `IntegrationTheory`. Assumptions for abstract Cartesian
domains and targets include compatible representation (see `∀shape`,
`RepsCart`).

* `boxZ a b`: continuous oriented box. Usually assume
  `LiftsOn f (boxZ a b).set`. On `K` this set is `Set.uIcc a b`
  (see `boxZ_set_k`).
* `unitZ`: the unit box. Translation-invariant on periodic integrands.
* `volumeZ`: full volume. Use `IntegrableZ f volumeZ` (liftable, bounded
  support).
* `gridBoxZ a b`: lattice points in a closed box (not oriented).
* `gridZ`: full lattice.
* `hasDifZ_primitive`, `integralZ_eq_sub`: FTC in `K`.

Some results handle `Arc` families given **no joint liftability**.
See also the generic API for measures (Fubini, order and price estimates);
there are instances of `MeasureZ.Finite` on boxes and of `MeasureZ.Local` on
all these measures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra

section

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

namespace Cart

/-- A map reindexing coordinates. -/
@[expose] def Reindex (e : A → B) : Prop :=
  ∃ σ : Index B ≃ Index A, ∀ x i, coord (e x) i = coord x (σ i)

/-- Product of affine maps from the unit box to the target box. -/
@[expose] def boxMap (a b x : A) : A :=
  coord.symm (fun i => coord a i + (coord b i - coord a i) * coord x i)

@[simp] theorem coord_boxMap (a b x : A) (i : Index A) :
    coord (boxMap a b x) i = coord a i + (coord b i - coord a i) * coord x i := by
  rw [boxMap, LinearEquiv.apply_symm_apply]

theorem content_def [h : Fintype (Index A)] (a b : A) :
    content a b = ∏ i, (coord b i - coord a i) := by
  obtain rfl := Subsingleton.elim h (Fintype.ofFinite (Index A))
  rfl

@[simp] theorem content_k (a b : K) : content a b = b - a := by
  let : Fintype (Index K) := inferInstanceAs (Fintype Unit)
  rw [content_def]
  change ∏ _ : Unit, (b - a) = _
  exact Fintype.prod_unique _

theorem content_nonneg {a b : A} (h : LE a b) : 0 ≤ content a b := by
  let := Fintype.ofFinite (Index A)
  rw [content_def]
  exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (h i))

theorem mem_uIcc_of_le {a b x : A} (h : LE a b) :
    x ∈ uIcc a b ↔ LE a x ∧ LE x b := by
  simp only [uIcc, Set.mem_ofPred, Set.uIcc_of_le (h _), Set.mem_Icc, forall_and]
  rfl

theorem zero_le_one : LE (0 : A) one := by
  intro i; simp

end Cart

theorem boxZ_mass_k (a b : K) : (boxZ a b).mass = b - a := by
  rw [boxZ_mass, Cart.content_k]

theorem integralZ_const_boxZ (a b : A) (c : B) :
    ∫ᶻ _ in a..b, c = Cart.content a b • c := by
  rw [integralZ_const, boxZ_mass]

theorem mem_unitZ_set {x : A} :
    x ∈ unitZ.set ↔ ∀ i, Cart.coord x i ∈ Set.Icc (0:K) 1 := by
  rw [unitZ, boxZ_set]
  simp only [Cart.uIcc, Set.mem_ofPred, map_zero, Pi.zero_apply, Cart.coord_one,
    Set.uIcc_of_le zero_le_one]

theorem unitZ_set_k : (unitZ : MeasureZ K).set = Set.Icc (0:K) 1 :=
  (boxZ_set_k ..).trans (Set.uIcc_of_le (show (0:K) ≤ 1 from zero_le_one))

theorem Cart.mapsTo_boxMap (a b : A) :
    Set.MapsTo (boxMap a b) unitZ.set (boxZ a b).set := by
  intro x hx i
  rw [coord_boxMap]
  have ⟨hl, hu⟩ := mem_unitZ_set.mp hx i
  rcases le_total (coord a i) (coord b i) with h | h
  · rw [Set.uIcc_of_le h]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hl),
      (add_le_add_right
        (mul_le_of_le_one_right (sub_nonneg.mpr h) hu) _).trans (add_sub_cancel ..).le⟩
  · rw [Set.uIcc_of_ge h]
    exact ⟨by
      have := mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr h)
      rw [mul_one] at this
      exact sub_le_iff_le_add'.mp this,
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl)⟩

variable {α R : Type} [Reps α R]

/-- Has an exhaustion cofinal among compact subsets. -/
class MeasureZ.Exhaust (μ : MeasureZ α) : Prop where
  witness : ∃ s : ℕ → Set α, (∀ n, CompactZ (s n) ∧ s n ⊆ μ.set) ∧
    ∀ t, CompactZ t → t ⊆ μ.set → ∃ n, t ⊆ s n

instance (priority := low) (μ : MeasureZ α) [μ.Finite] : μ.Exhaust where
  witness := ⟨fun _ => μ.set, fun _ => ⟨μ.compact_set, .rfl⟩, fun _ _ h => ⟨0, h⟩⟩

end

local macro "∀shape " A:ident R:ident ", " b:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $b)

class IntegrationTheory : Prop where
  -- Instances
  finite_boxZ : ∀ [Zoom], ∀shape A R, ∀ a b : A, (boxZ a b).Finite
  finite_unitZ : ∀ [Zoom], ∀shape A R, (unitZ : MeasureZ A).Finite
  finite_gridBoxZ : ∀ [Zoom], ∀shape A R, ∀ a b : A, (gridBoxZ a b).Finite
  local_volumeZ : ∀ [Zoom], ∀shape A R, (volumeZ : MeasureZ A).Local
  local_gridZ : ∀ [Zoom], ∀shape A R, (gridZ : MeasureZ A).Local
  exhaust_volumeZ : ∀ [Zoom], ∀shape A R, (volumeZ : MeasureZ A).Exhaust
  exhaust_gridZ : ∀ [Zoom], ∀shape A R, (gridZ : MeasureZ A).Exhaust

  -- Support
  hasCompactSupportZ_iff_bound : ∀ [Zoom], ∀shape A R,
    ∀ {β : Type} [Zero β] {f : A → β},
    HasCompactSupportZ f ↔ BoundSupportZ f

  integrableZ_volumeZ : ∀ [Zoom], ∀shape A R,
    ∀ {β S : Type} [Zero β] [Reps β S] {f : A → β},
    IntegrableZ f volumeZ ↔ Lifts f ∧ BoundSupportZ f

  integrableZ_gridZ : ∀ [Zoom], ∀shape A R,
    ∀ {β S : Type} [Zero β] [Reps β S] {f : A → β},
    IntegrableZ f gridZ ↔ LiftsOn f gridZ.set ∧
      ∃ p, ∀ x, CartInt x → f x ≠ 0 → Price p x

  volumeZ_eq_boxZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {a b : A}, Lifts f → Cart.LE a b →
    (∀ x, f x ≠ 0 → x ∈ (boxZ a b).set) →
    integralZ volumeZ f = integralZ (boxZ a b) f

  gridZ_eq_gridBoxZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {a b : A}, LiftsOn f gridZ.set →
    (∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ a b).set) →
    integralZ gridZ f = integralZ (gridBoxZ a b) f

  gridBoxZ_mass : ∀ [Zoom] {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Fintype (Cart.Index A)]
    (a b : A), (gridBoxZ a b).mass =
    ∏ i, max 0 ((Cart.coord b i).floor + (-(Cart.coord a i)).floor + 1)

  -- Order
  volumeZ_nonneg : ∀ [Zoom], ∀shape A R, ∀ {f : A → K},
    IntegrableZ f volumeZ → (∀ x, 0 ≤ f x) → 0 ≤ integralZ volumeZ f

  volumeZ_pos : ∀ [Zoom], ∀shape A R, ∀ {f : A → K} {x},
    IntegrableZ f volumeZ → (∀ y, 0 ≤ f y) → 0 < f x → 0 < integralZ volumeZ f

  boxZ_pos : ∀ [Zoom], ∀shape A R, ∀ {f : A → K} {a b x},
    LiftsOn f (boxZ a b).set → 0 < Cart.content a b →
    (∀ y ∈ (boxZ a b).set, 0 ≤ f y) → x ∈ (boxZ a b).set → 0 < f x →
    0 < integralZ (boxZ a b) f

  gridZ_nonneg : ∀ [Zoom], ∀shape A R, ∀ {f : A → K},
    IntegrableZ f gridZ → (∀ x, CartInt x → 0 ≤ f x) → 0 ≤ integralZ gridZ f

  le_gridZ : ∀ [Zoom], ∀shape A R, ∀ {f : A → K} {x},
    IntegrableZ f gridZ → (∀ y, CartInt y → 0 ≤ f y) → CartInt x →
    f x ≤ integralZ gridZ f

  le_gridBoxZ : ∀ [Zoom], ∀shape A R, ∀ {f : A → K} {a b x},
    LiftsOn f (gridBoxZ a b).set → (∀ y ∈ (gridBoxZ a b).set, 0 ≤ f y) →
    x ∈ (gridBoxZ a b).set → f x ≤ integralZ (gridBoxZ a b) f

  -- Price over full space/lattice (see also bounds via box reduction)
  price_volumeZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {b p : ℝ}, Lifts f →
    (∀ x, Price b (f x)) → (∀ x, f x ≠ 0 → Price p x) →
    Price (b + Nat.card (Cart.Index A) * p) (integralZ volumeZ f)

  price_gridZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {b p : ℝ}, LiftsOn f gridZ.set →
    (∀ x, CartInt x → Price b (f x)) → (∀ x, CartInt x → f x ≠ 0 → Price p x) →
    Price (b + Nat.card (Cart.Index A) * min p 0) (integralZ gridZ f)

  -- Box manipulations
  boxZ_eq_unitZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {a b : A} {f : A → B}, LiftsOn f (boxZ a b).set →
    integralZ (boxZ a b) f = Cart.content a b • ∫ᶻ x, f (Cart.boxMap a b x) ∂unitZ

  boxZ_translate : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {a b t : A} {f : A → B}, LiftsOn f (boxZ (a+t) (b+t)).set →
    ∫ᶻ x in a..b, f (x+t) = integralZ (boxZ (a+t) (b+t)) f

  boxZ_scale : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {a b : A} {c : K} {f : A → B}, LiftsOn f (boxZ (c • a) (c • b)).set →
    (c ^ Nat.card (Cart.Index A)) • (∫ᶻ x in a..b, f (c • x)) =
      integralZ (boxZ (c • a) (c • b)) f

  gridBoxZ_translate : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {a b t : A} {f : A → B}, LiftsOn f (gridBoxZ (a+t) (b+t)).set → CartInt t →
    ∫ᶻ x, f (x+t) ∂gridBoxZ a b = integralZ (gridBoxZ (a+t) (b+t)) f

  liftsOn_boxZ : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀ {α T : Type} [Reps α T]
    {s : Set α} {a b : α → A} {f : α → A → B}, LiftsOn a s → LiftsOn b s →
    LiftsOn (Function.uncurry f) {z | z.1 ∈ s ∧ z.2 ∈ (boxZ (a z.1) (b z.1)).set} →
    LiftsOn (fun t => integralZ (boxZ (a t) (b t)) (f t)) s

  liftsOn_gridBoxZ : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀ {α T : Type} [Reps α T]
    {s : Set α} {a b : α → A} {f : α → A → B}, LiftsOn a s → LiftsOn b s →
    (∀ t ∈ s, CartInt (a t)) → (∀ t ∈ s, CartInt (b t)) →
    LiftsOn (Function.uncurry f) {z | z.1 ∈ s ∧ z.2 ∈ (gridBoxZ (a z.1) (b z.1)).set} →
    LiftsOn (fun t => integralZ (gridBoxZ (a t) (b t)) (f t)) s

  volumeZ_translate : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} (t : A), IntegrableZ f volumeZ →
    ∫ᶻ x, f (x+t) = integralZ volumeZ f

  volumeZ_scale : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {c : K}, IntegrableZ f volumeZ → c ≠ 0 →
    (|c| ^ Nat.card (Cart.Index A)) • (∫ᶻ x, f (c • x)) = integralZ volumeZ f

  gridZ_translate : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {t : A}, IntegrableZ f gridZ → CartInt t →
    ∫ᶻ x, f (x+t) ∂gridZ = integralZ gridZ f

  gridZ_neg : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f gridZ →
    ∫ᶻ x, f (-x) ∂gridZ = integralZ gridZ f

  -- Coordinates and products

  boxZ_reindex : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {e : A → B} {f : B → C} {a b : A}, Cart.Reindex e →
    LiftsOn f (boxZ (e a) (e b)).set →
    ∫ᶻ x, f (e x) ∂boxZ a b = integralZ (boxZ (e a) (e b)) f

  gridBoxZ_reindex : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {e : A → B} {f : B → C} {a b : A}, Cart.Reindex e →
    LiftsOn f (gridBoxZ (e a) (e b)).set →
    ∫ᶻ x, f (e x) ∂gridBoxZ a b = integralZ (gridBoxZ (e a) (e b)) f

  volumeZ_reindex : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {e : A → B} {f : B → C}, Cart.Reindex e → IntegrableZ f volumeZ →
    ∫ᶻ x, f (e x) ∂volumeZ = integralZ volumeZ f

  gridZ_reindex : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {e : A → B} {f : B → C}, Cart.Reindex e → IntegrableZ f gridZ →
    ∫ᶻ x, f (e x) ∂gridZ = integralZ gridZ f

  boxZ_prod : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : A × B → C} {a b}, LiftsOn f (boxZ a b).set →
    integralZ (boxZ a b) f =
      ∫ᶻ x, (∫ᶻ y, f (x,y) ∂boxZ a.2 b.2) ∂boxZ a.1 b.1

  gridBoxZ_prod : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : A × B → C} {a b}, LiftsOn f (gridBoxZ a b).set →
    integralZ (gridBoxZ a b) f =
      ∫ᶻ x, (∫ᶻ y, f (x,y) ∂gridBoxZ a.2 b.2) ∂gridBoxZ a.1 b.1

  volumeZ_prod : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : A × B → C}, IntegrableZ f volumeZ →
    integralZ volumeZ f = ∫ᶻ x, (∫ᶻ y, f (x,y) ∂volumeZ) ∂volumeZ

  gridZ_prod : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : A × B → C}, IntegrableZ f gridZ →
    integralZ gridZ f = ∫ᶻ x, (∫ᶻ y, f (x,y) ∂gridZ) ∂gridZ

  unitZ_update : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} (i : Cart.Index A), LiftsOn f unitZ.set →
    integralZ unitZ f = ∫ᶻ t, (∫ᶻ x, f (Cart.update x i t) ∂unitZ) ∂unitZ

  -- Tiling and periodicity
  volumeZ_tile : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f volumeZ →
    integralZ volumeZ f = ∫ᶻ x, (∫ᶻ z, f (x+z) ∂gridZ) ∂unitZ

  lifts_gridZ_periodize : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f volumeZ →
    Lifts (fun x => ∫ᶻ z, f (x+z) ∂gridZ)

  unitZ_translate : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} (t : A), PeriodicZ f → Lifts f →
    ∫ᶻ x, f (x+t) ∂unitZ = integralZ unitZ f

  unitZ_neg : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, PeriodicZ f → Lifts f →
    ∫ᶻ x, f (-x) ∂unitZ = integralZ unitZ f

  -- Lattice
  gridBoxZ_eq_single : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {x a b}, x ∈ (gridBoxZ a b).set →
    (∀ y ∈ (gridBoxZ a b).set, y ≠ x → f y = 0) →
    integralZ (gridBoxZ a b) f = f x

  gridZ_eq_single : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {x}, CartInt x → (∀ y, CartInt y → y ≠ x → f y = 0) →
    integralZ gridZ f = f x

  reads_gridBoxZ_nat : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {g : Hy (ℕ → S)} {n : K} {N : Hy ℕ}, Reads n (↑N) →
    (∀ (i : Hy ℕ) (x : K), Ev (i ≤ N) → Reads x (↑i) → Reads (f x) (g i)) →
    Reads (integralZ (gridBoxZ 0 n) f) (∑ i ∈ Finset.range (N+1), g i)

  reads_gridBoxZ_k : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {g : Hy (ℝ → S)} {a b : K} {a' b' : Hy ℤ},
    ModelsOn f g (gridBoxZ a b).set → Reads a (↑a') → Reads b (↑b') →
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc a' b', g (i:ℝ))

  reads_gridBoxZ_pi : ∀ [Zoom], ∀shape B S, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)} {a b} {a' b' : Hy (ι → ℤ)},
    ModelsOn f g (gridBoxZ a b).set →
    Reads a (fun j => ↑(a' j)) → Reads b (fun j => ↑(b' j)) →
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc a' b', g (fun j => ↑(i j)))

  gridBoxZ_telescope : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {a b : K}, IntK a → IntK b → a ≤ b →
    LiftsOn f (gridBoxZ a b).set →
    ∫ᶻ x, f (x+1) - f x ∂gridBoxZ a (b-1) = f b - f a

  -- One-dimensional calculus
  boxZ_symm_k : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {a b}, LiftsOn f (Set.uIcc a b) →
    integralZ (boxZ b a) f = -integralZ (boxZ a b) f

  boxZ_add_k : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {a b c}, LiftsOn f (Set.uIcc a b ∪ Set.uIcc b c) →
    integralZ (boxZ a b) f + integralZ (boxZ b c) f = integralZ (boxZ a c) f

  mean_valueZ : ∀ [Zoom] {f f' : K → K} {a b}, a < b →
    LiftsOn f (Set.Icc a b) → (∀ x ∈ Set.Ioo a b, HasDifZ f x 1 (f' x)) →
    ∃ x ∈ Set.Ioo a b, f b - f a = f' x * (b-a)

  intermediate_valueZ : ∀ [Zoom] {f : K → K} {a b y},
    LiftsOn f (Set.uIcc a b) → y ∈ Set.uIcc (f a) (f b) →
    ∃ x ∈ Set.uIcc a b, f x = y

  hasDifZ_primitive : ∀ [Zoom], ∀shape B S,
    ∀ {f : K → B} {a b} {s : Set K}, LiftsOn f s → Set.uIcc a b ⊆ s → NearZ b s →
    HasDifZ (fun x => integralZ (boxZ a x) f) b 1 (f b)

  integralZ_eq_sub : ∀ [Zoom], ∀shape B S,
    ∀ {f g : K → B} {a b}, LiftsOn f (Set.uIcc a b) → LiftsOn g (Set.uIcc a b) →
    (∀ x ∈ Set.uIoo a b, HasDifZ f x 1 (g x)) →
    integralZ (boxZ a b) g = f b - f a

  volumeZ_dif : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f g : A → B} {v}, IntegrableZ f volumeZ → IntegrableZ g volumeZ →
    (∀ x, HasDifZ f x v (g x)) → integralZ volumeZ g = 0

  unitZ_dif : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f g : A → B} {v}, PeriodicZ f → Lifts f → Lifts g →
    (∀ x, HasDifZ f x v (g x)) → integralZ unitZ g = 0

  integrableZ_volumeZ_dif : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f g : A → B} {v}, IntegrableZ f volumeZ → Lifts g →
    (∀ x, HasDifZ f x v (g x)) → IntegrableZ g volumeZ

  -- Regularity through the integral
  hasDifZ_integralZ : ∀ [Zoom], ∀shape B S, ∀ {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Finite] {f g : K → α → B} {s : Set K} {t}, NearZ t s →
    LiftsOn (Function.uncurry f) (s ×ˢ μ.set) → LiftsOn (Function.uncurry g) (s ×ˢ μ.set) →
    (∀ y ∈ s, ∀ x ∈ μ.set, HasDifZ (fun z => f z x) y 1 (g y x)) →
    HasDifZ (fun y => integralZ μ (f y)) t 1 (integralZ μ (g t))

  arc_integralZ_local : ∀ [Zoom], ∀shape B S, ∀ {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Local] {f : K → α → B} {s : Set α},
    (∀ x ∈ μ.set, Arc (fun y => f y x)) → (∀ y ∈ delta, LiftsOn (f y) μ.set) →
    CompactZ s → s ⊆ μ.set → (∀ y ∈ delta, ∀ x ∈ μ.set, f y x ≠ 0 → x ∈ s) →
    Arc (fun y => integralZ μ (f y))

  arc_common_support : ∀ [Zoom], ∀shape B S, ∀ {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Exhaust] {f : K → α → B},
    (∀ x ∈ μ.set, Arc (fun y => f y x)) → (∀ y ∈ delta, IntegrableZ (f y) μ) →
    ∃ s, CompactZ s ∧ s ⊆ μ.set ∧ ∀ y ∈ delta, ∀ x ∈ μ.set, f y x ≠ 0 → x ∈ s

  hasDifZ_integralZ_arc : ∀ [Zoom], ∀shape B S, ∀ {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Local] [μ.Exhaust] {f : K → α → B} {t} (v : K),
    (∀ x ∈ μ.set, Arc (fun y => f y x)) → (∀ y ∈ delta, IntegrableZ (f y) μ) → t ∈ delta →
    HasDifZ (fun y => integralZ μ (f y)) t v (∫ᶻ x, difZ (fun y => f y x) t v ∂μ)

  integrableZ_difZ_arc : ∀ [Zoom], ∀shape B S, ∀ {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Exhaust] {f : K → α → B} {t} (v : K),
    (∀ x ∈ μ.set, Arc (fun y => f y x)) → (∀ y ∈ delta, IntegrableZ (f y) μ) → t ∈ delta →
    IntegrableZ (fun x => difZ (fun y => f y x) t v) μ

  arc_boxZ : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : K → A → B} {a b : K → A}, Arc a → Arc b →
    (∀ t ∈ delta, LiftsOn (f t) (boxZ (a t) (b t)).set) →
    (∀ x ∈ unitZ.set, Arc (fun t => f t (Cart.boxMap (a t) (b t) x))) →
    Arc (fun t => integralZ (boxZ (a t) (b t)) (f t))

attribute [instance] IntegrationTheory.finite_boxZ IntegrationTheory.finite_unitZ
  IntegrationTheory.finite_gridBoxZ IntegrationTheory.local_volumeZ IntegrationTheory.local_gridZ
  IntegrationTheory.exhaust_volumeZ IntegrationTheory.exhaust_gridZ

export IntegrationTheory (
  hasCompactSupportZ_iff_bound integrableZ_volumeZ integrableZ_gridZ volumeZ_eq_boxZ
  gridZ_eq_gridBoxZ gridBoxZ_mass volumeZ_nonneg volumeZ_pos boxZ_pos gridZ_nonneg le_gridZ
  le_gridBoxZ price_volumeZ price_gridZ boxZ_eq_unitZ boxZ_translate boxZ_scale gridBoxZ_translate
  liftsOn_boxZ liftsOn_gridBoxZ volumeZ_translate volumeZ_scale gridZ_translate gridZ_neg
  boxZ_reindex gridBoxZ_reindex volumeZ_reindex gridZ_reindex boxZ_prod gridBoxZ_prod volumeZ_prod
  gridZ_prod unitZ_update volumeZ_tile lifts_gridZ_periodize unitZ_translate unitZ_neg
  gridBoxZ_eq_single gridZ_eq_single reads_gridBoxZ_k reads_gridBoxZ_pi gridBoxZ_telescope
  boxZ_symm_k boxZ_add_k mean_valueZ intermediate_valueZ hasDifZ_primitive integralZ_eq_sub
  volumeZ_dif unitZ_dif integrableZ_volumeZ_dif hasDifZ_integralZ arc_integralZ_local
  reads_gridBoxZ_nat arc_common_support hasDifZ_integralZ_arc integrableZ_difZ_arc arc_boxZ)

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-! ## Reindexing -/

namespace Cart

namespace Reindex
variable {e : A → B}

theorem comp {e' : B → C} (h' : Reindex e') (h : Reindex e) :
    Reindex (fun x => e' (e x)) :=
  let ⟨σ', h'⟩ := h'
  let ⟨σ, h⟩ := h
  ⟨σ'.trans σ, fun x i => (h' _ i).trans (h x _)⟩

theorem symm {e : A ≃ₗ[K] B} (h : Reindex e) : Reindex e.symm := by
  obtain ⟨σ,h⟩ := h
  exact ⟨σ.symm, fun x i => by rw [← e.apply_symm_apply x, e.symm_apply_apply, h, σ.apply_symm_apply]⟩

theorem bijective (h : Reindex e) : Function.Bijective e := by
  obtain ⟨σ,h⟩ := h
  constructor
  · intro x y hxy
    apply coord.injective
    funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [← h, ← h, hxy]
  · intro y
    refine ⟨coord.symm (coord y ∘ σ.symm), coord.injective ?_⟩
    funext i
    rw [h, LinearEquiv.apply_symm_apply, Function.comp_apply, σ.symm_apply_apply]

theorem const (h : Reindex e) (x : K) : e (Cart.const x) = Cart.const x := by
  obtain ⟨_,h⟩ := h
  exact coord.injective (funext fun i => by rw [h, coord_const, coord_const])

theorem zero (h : Reindex e) : e 0 = 0 := by simpa only [const_zero] using h.const 0

theorem one (h : Reindex e) : e Cart.one = Cart.one := h.const 1

theorem price_iff (h : Reindex e) {p x} : Price p (e x) ↔ Price p x := by
  obtain ⟨σ,h⟩ := h
  rw [Cart.price_iff (A := A), Cart.price_iff (A := B)]
  simp only [h]
  symm
  exact σ.surjective.forall

theorem cartInt_iff (h : Reindex e) {x} : CartInt (e x) ↔ CartInt x := by
  obtain ⟨σ,h⟩ := h
  simp only [CartInt, h]
  symm
  exact σ.surjective.forall

theorem le_iff (h : Reindex e) {x y} : LE (e x) (e y) ↔ LE x y := by
  obtain ⟨σ,h⟩ := h
  simp only [LE, h]
  symm
  exact σ.surjective.forall

theorem mem_uIcc_iff (h : Reindex e) {x a b} :
    e x ∈ uIcc (e a) (e b) ↔ x ∈ uIcc a b := by
  obtain ⟨σ,h⟩ := h
  simp only [uIcc, Set.mem_ofPred, h]
  symm
  exact σ.surjective.forall

theorem mem_gridBox_iff (h : Reindex e) {x a b} :
    e x ∈ (gridBoxZ (e a) (e b)).set ↔ x ∈ (gridBoxZ a b).set := by
  simp only [mem_gridBoxZ_set, h.cartInt_iff, h.le_iff]

theorem lifts {R S : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] (h : Reindex e) :
    Lifts e := by
  obtain ⟨σ,h⟩ := h
  refine ⟨fun x => (RepsCart.coord (A := B)).symm
    (fun i => RepsCart.coord (A := A) x (σ i)), ?_⟩
  intro _ _ _ hx
  rw [RepsCart.reads_iff]
  simp only [h, LinearEquiv.apply_symm_apply]
  exact fun i => RepsCart.reads_iff.mp hx (σ i)

end Reindex

theorem reindex_coord : Reindex (coord (A := A)) := by
  let σ : Index (Index A → K) ≃ Index A :=
    { toFun := fun i => i.1
      invFun := fun i => ⟨i, ()⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨σ, fun _ _ => rfl⟩

theorem const_prod (x : K) :
    (const x : A × B) = (const x, const x) := rfl

end Cart

theorem cartInt_prod {x : A × B} :
    CartInt x ↔ CartInt x.1 ∧ CartInt x.2 :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, by
    rintro h (i|i)
    · exact h.1 i
    · exact h.2 i⟩

theorem Cart.le_prod {x y : A × B} :
    LE x y ↔ LE x.1 y.1 ∧ LE x.2 y.2 :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, by
    rintro h (i|i)
    · exact h.1 i
    · exact h.2 i⟩

theorem boxZ_set_prod (a b : A × B) :
    (boxZ a b).set = (boxZ a.1 b.1).set ×ˢ (boxZ a.2 b.2).set :=
  Set.ext fun _ => ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, by
    rintro h (i|i)
    · exact h.1 i
    · exact h.2 i⟩

theorem unitZ_set_prod :
    (unitZ : MeasureZ (A × B)).set = unitZ.set ×ˢ unitZ.set :=
  boxZ_set_prod 0 Cart.one

theorem gridBoxZ_set_prod (a b : A × B) :
    (gridBoxZ a b).set = (gridBoxZ a.1 b.1).set ×ˢ (gridBoxZ a.2 b.2).set := by
  ext
  simp only [Set.mem_prod, mem_gridBoxZ_set, cartInt_prod, Cart.le_prod]
  rw [and_and_and_comm
    (a := Cart.LE _ _) (b := Cart.LE _ _), and_and_and_comm]

theorem gridZ_set_prod :
    (gridZ : MeasureZ (A × B)).set = gridZ.set ×ˢ gridZ.set :=
  Set.ext fun _ => cartInt_prod

section
variable {ι : Type} [Finite ι] {D : ι → Type} [∀ i, AddCommGroup (D i)]
  [∀ i, Module K (D i)] [∀ i, Prices (D i)] [∀ i, Arcs (D i)] [∀ i, Cart (D i)]

theorem cartInt_pi {x : ∀ i, D i} : CartInt x ↔ ∀ i, CartInt (x i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h i => h i.1 i.2⟩

theorem Cart.le_pi {x y : ∀ i, D i} : LE x y ↔ ∀ i, LE (x i) (y i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h i => h i.1 i.2⟩

theorem mem_boxZ_set_pi {x a b : ∀ i, D i} :
    x ∈ (boxZ a b).set ↔ ∀ i, x i ∈ (boxZ (a i) (b i)).set :=
  ⟨fun h i j => h ⟨i,j⟩, fun h i => h i.1 i.2⟩

theorem mem_unitZ_set_pi {x : ∀ i, D i} : x ∈ unitZ.set ↔ ∀ i, x i ∈ unitZ.set :=
  mem_boxZ_set_pi (a := 0) (b := Cart.one)

theorem mem_gridBoxZ_set_pi {x a b : ∀ i, D i} :
    x ∈ (gridBoxZ a b).set ↔ ∀ i, x i ∈ (gridBoxZ (a i) (b i)).set := by
  simp only [mem_gridBoxZ_set, cartInt_pi, Cart.le_pi, forall_and]

end

/-! ## Specializations and wrappers -/

variable [IntegrationTheory]

theorem gridBoxZ_mass_nonneg (a b : A) : 0 ≤ (gridBoxZ a b).mass := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [gridBoxZ_mass]
  exact Finset.prod_nonneg fun _ _ => le_max_left _ _

theorem gridBoxZ_mass_k (a b : K) :
    (gridBoxZ a b).mass = max 0 (b.floor + (-a).floor + 1) := by
  let : Fintype (Cart.Index K) := inferInstanceAs (Fintype Unit)
  rw [gridBoxZ_mass]
  change (∏ _ : Unit, max 0 (b.floor + (-a).floor + 1)) = _
  exact Fintype.prod_unique _

variable {R S T : Type}
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

theorem unitZ_pos {f : A → K} {x}
    (hf : LiftsOn f unitZ.set) (hn : ∀ y ∈ unitZ.set, 0 ≤ f y)
    (hx : x ∈ unitZ.set) (hp : 0 < f x) : 0 < integralZ unitZ f :=
  boxZ_pos (a := 0) (b := Cart.one) hf
    (by rw [← boxZ_mass]; rw [← unitZ, unitZ_mass]; exact zero_lt_one)
    hn hx hp

theorem volumeZ_neg {f : A → B} (hf : IntegrableZ f volumeZ) :
    ∫ᶻ x, f (-x) = integralZ volumeZ f := by
  simpa using volumeZ_scale hf (c := -1) (neg_ne_zero.mpr one_ne_zero)

include R in
theorem unitZ_reindex {e : A → B} {f : B → C}
    (he : Cart.Reindex e) (hf : LiftsOn f unitZ.set) :
    ∫ᶻ x, f (e x) ∂unitZ = integralZ unitZ f := by
  rw [unitZ, boxZ_reindex he]
  · rw [he.zero, he.one]; rfl
  · rw [he.zero, he.one]
    exact hf

theorem unitZ_prod {f : A × B → C} (hf : LiftsOn f unitZ.set) :
    integralZ unitZ f = ∫ᶻ x, (∫ᶻ y, f (x,y) ∂unitZ) ∂unitZ :=
  boxZ_prod (a := 0) (b := Cart.one) hf

theorem eq_of_hasDifZ_zero {f : K → B} {a b}
    (hf : LiftsOn f (Set.uIcc a b)) (h : ∀ x ∈ Set.uIoo a b, HasDifZ f x 1 0) : f b = f a := by
  rw [← sub_eq_zero, ← integralZ_eq_sub (g := fun _ => 0) hf _ h, integralZ_zero]
  refine ⟨fun _ => 0, ?_⟩
  intro _ _ _ _
  exact .zero

section
variable {α β U : Type} [Reps α U] {μ : MeasureZ α}

theorem arc_integralZ [μ.Local] [μ.Exhaust] {f : K → α → B}
    (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hi : ∀ y ∈ delta, IntegrableZ (f y) μ) :
    Arc (fun y => integralZ μ (f y)) := by
  obtain ⟨_,hs,hsub,h⟩ := arc_common_support ha hi
  exact arc_integralZ_local ha (fun _ hy => (hi _ hy).lifts) hs hsub h

theorem arc_integralZ_finite [μ.Finite] {f : K → α → B}
    (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hi : ∀ y ∈ delta, LiftsOn (f y) μ.set) :
    Arc (fun y => integralZ μ (f y)) :=
  arc_integralZ_local ha hi μ.compact_set .rfl (fun _ _ _ hx _ => hx)

theorem hol_integralZ [μ.Local] [μ.Exhaust] [Arcs β] {f : β → α → B} {s : Set β}
    (ha : ∀ x ∈ μ.set, Hol (fun y => f y x) s) (hi : ∀ y ∈ s, IntegrableZ (f y) μ) :
    Hol (fun y => integralZ μ (f y)) s := by
  intro g hg hgs
  exact arc_integralZ (fun x hx => ha x hx hg hgs) (fun _ ht => hi _ (hgs ht))

end

section
variable {β : Type} [Zero β] {f : A → β}

theorem BoundSupportZ.hasCompactSupport (h : BoundSupportZ f) :
    HasCompactSupportZ f :=
  hasCompactSupportZ_iff_bound.mpr h

variable {U : Type} [Reps β U]

theorem LiftsOn.integrable_volumeZ (h : LiftsOn f Set.univ) (hs : BoundSupportZ f) :
    IntegrableZ f volumeZ :=
  integrableZ_volumeZ.mpr ⟨h,hs⟩

theorem IntegrableZ.boundSupport (h : IntegrableZ f volumeZ) :
    BoundSupportZ f :=
  (integrableZ_volumeZ.mp h).2

theorem LiftsOn.integrable_gridZ (h : LiftsOn f gridZ.set)
    (hs : ∃ p, ∀ x, CartInt x → f x ≠ 0 → Price p x) :
    IntegrableZ f gridZ :=
  integrableZ_gridZ.mpr ⟨h,hs⟩

theorem IntegrableZ.grid_bound (h : IntegrableZ f gridZ) :
    ∃ p, ∀ x, CartInt x → f x ≠ 0 → Price p x :=
  (integrableZ_gridZ.mp h).2

end

@[instance] theorem volumeZ_pos_inst : (volumeZ : MeasureZ A).Pos where
  nonneg h g := volumeZ_nonneg h (fun x => g x (Set.mem_univ x))

@[instance] theorem gridZ_pos_inst : (gridZ : MeasureZ A).Pos where
  nonneg h g := gridZ_nonneg h g

variable [GenericTheory]

@[instance] theorem unitZ_pos_inst : (unitZ : MeasureZ A).Pos :=
  pos_of_mass_nonneg (by rw [unitZ_mass]; exact zero_le_one)

@[instance] theorem gridBoxZ_pos_inst (a b : A) : (gridBoxZ a b).Pos :=
  pos_of_mass_nonneg (gridBoxZ_mass_nonneg a b)

theorem boxZ_pos_of_le {a b : A} (h : Cart.LE a b) : (boxZ a b).Pos :=
  pos_of_mass_nonneg (by rw [boxZ_mass]; exact Cart.content_nonneg h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
