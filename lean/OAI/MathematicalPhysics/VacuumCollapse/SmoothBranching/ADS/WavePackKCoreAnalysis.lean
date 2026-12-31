module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import Mathlib.LinearAlgebra.Determinant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKIP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Packet analysis over K

Basic API for the calculations of ADS (chapter Q etc.) on wave packets
modulo flat errors. Such packets live on a Cartesian space over `K`. We
usually work in `SoftZ` (an analogue of Schwartz space); there the Wigner,
oscillator, etc. algebra will be available without approximation.

Here:
* `kip2` and `knorm2` (`L²` pairing and norm) — elementary identities.
* Phase-space definitions (`kwig`, `kwin`, `kRotate` etc.)
* Orthogonal and symplectic algebra.
* Contract `LinChangeTheory` — linear covariance of `volumeZ`.
* Contract `KIPTheory` — `L²` on `volumeZ`, including sharp price bounds
  relating `L²` to sup on each band. Also a few Fourier facts, such as
  band preservation by partial Fourier transform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

section
namespace Pack
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-! ## L² algebra

Unconditional sesquilinearity and norm homogeneity. For positivity,
norm inequalities etc. use `IntegrableZ`; see below.
-/

section

theorem knorm2_nonneg (f : A → B) : 0 ≤ knorm2 f := K.sqrt_nonneg _

@[simp] theorem knorm2_zero : knorm2 (0 : A → B) = 0 := by simp [knorm2]

@[simp] theorem knorm2_neg (f : A → B) : knorm2 (-f) = knorm2 f := by simp [knorm2]

theorem knorm2_smulK (c : K) (f : A → B) : knorm2 (c • f) = |c| * knorm2 f := by
  simp only [knorm2, Pi.smul_apply, pairZ_smul_left, pairZ_smul_right, integralZ_const_mul]
  rw [← mul_assoc, ← sq, K.sqrt_mul (sq_nonneg _), K.sqrt_sq_eq_abs]

theorem pairZ_integralZ_left {α : Type} (μ : MeasureZ α) (f : α → B) (g : B) :
    pairZ (∫ᶻ a, f a ∂μ) g = ∫ᶻ a, pairZ (f a) g ∂μ :=
  map_integralZ μ f (pairZLinear.flip g)

theorem pairZ_integralZ_right {α : Type} (μ : MeasureZ α) (f : B) (g : α → B) :
    pairZ f (∫ᶻ a, g a ∂μ) = ∫ᶻ a, pairZ f (g a) ∂μ :=
  map_integralZ μ g (pairZLinear f)

theorem kip2_kc (f g : A → KC) :
    kip2 f g = ∫ᶻ a, conj (f a) * g a := by
  simp only [kip2, kip_kc]

theorem kip2_pi {ι : Type} [Fintype ι] {C : ι → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] [∀ i, Cart (C i)] [∀ i, Module KC (C i)]
    (f g : A → ∀ i, C i) :
    kip2 f g = ∑ i, kip2 (fun a ↦ f a i) (fun a ↦ g a i) := by
  simp only [kip2, kip_pi, integralZ_sum]

variable [Module KC B]

theorem kip2_matrix {m n : Type} [Fintype m] [Fintype n] (f g : A → Matrix m n B) :
    kip2 f g = ∑ i, ∑ j, kip2 (fun a ↦ f a i j) (fun a ↦ g a i j) := by
  simp only [kip2, kip_matrix, integralZ_sum]

theorem kip2_prod {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]
    [Cart C] [Module KC C] (f g : A → B × C) :
    kip2 f g = kip2 (fun a ↦ (f a).1) (fun a ↦ (g a).1) +
      kip2 (fun a ↦ (f a).2) (fun a ↦ (g a).2) := by
  simp only [kip2, kip_prod, integralZ_add]

theorem kip2_re (f g : A → B) :
    (kip2 f g).re = ∫ᶻ a, pairZ (f a) (g a) :=
  (map_integralZ volumeZ _ KC.reₗ).trans (integralZ_congr' fun _ _ => kip_re ..)

theorem kip2_im (f g : A → B) :
    (kip2 f g).im = ∫ᶻ a, pairZ (KC.I • f a) (g a) :=
  (map_integralZ volumeZ _ KC.imₗ).trans (integralZ_congr' fun _ _ => kip_im ..)

theorem kip2_add_left (f g h : A → B) :
    kip2 (f+g) h = kip2 f h + kip2 g h := by
  simp only [kip2, Pi.add_apply, kip_add_left, integralZ_add]

theorem kip2_add_right (f g h : A → B) :
    kip2 f (g+h) = kip2 f g + kip2 f h := by
  simp only [kip2, Pi.add_apply, kip_add_right, integralZ_add]

@[simp] theorem kip2_neg_left (f g : A → B) : kip2 (-f) g = -kip2 f g := by
  simp only [kip2, Pi.neg_apply, kip_neg_left, integralZ_neg]

@[simp] theorem kip2_neg_right (f g : A → B) : kip2 f (-g) = -kip2 f g := by
  simp only [kip2, Pi.neg_apply, kip_neg_right, integralZ_neg]

@[simp] theorem kip2_zero_left (g : A → B) : kip2 0 g = 0 := by simp [kip2]

@[simp] theorem kip2_zero_right (f : A → B) : kip2 f 0 = 0 := by simp [kip2]

theorem kip2_sub_left (f g h : A → B) :
    kip2 (f-g) h = kip2 f h - kip2 g h := by
  rw [sub_eq_add_neg, kip2_add_left, kip2_neg_left, sub_eq_add_neg]

theorem kip2_sub_right (f g h : A → B) :
    kip2 f (g-h) = kip2 f g - kip2 f h := by
  rw [sub_eq_add_neg, kip2_add_right, kip2_neg_right, sub_eq_add_neg]

theorem kip2_sum_left {ι : Type*} (s : Finset ι) (f : ι → A → B) (g : A → B) :
    kip2 (∑ i ∈ s, f i) g = ∑ i ∈ s, kip2 (f i) g :=
  map_sum (show (A → B) →+ KC from
    ⟨⟨(kip2 · g), kip2_zero_left _⟩, fun _ _ => kip2_add_left ..⟩) f s

theorem kip2_sum_right (f : A → B) {ι : Type*} (s : Finset ι) (g : ι → A → B) :
    kip2 f (∑ i ∈ s, g i) = ∑ i ∈ s, kip2 f (g i) :=
  map_sum (show (A → B) →+ KC from
    ⟨⟨kip2 f, kip2_zero_right _⟩, kip2_add_right _⟩) g s

theorem kip2_real_right (f : A → B) (c : K) (g : A → B) :
    kip2 f (c • g) = c • kip2 f g := by
  simp only [kip2, Pi.smul_apply, kip_real_right, integralZ_smul]

theorem kip2_I_left (f g : A → B) :
    kip2 (KC.I • f) g = -KC.I * kip2 f g := by
  simp only [kip2, Pi.smul_apply, kip_I_left]
  exact (map_integralZ volumeZ _ (LinearMap.mul K KC (-KC.I))).symm

variable [UnitaryCart B]

theorem kip_integralZ_left {α : Type} (μ : MeasureZ α) (f : α → B) (g : B) :
    kip (∫ᶻ a, f a ∂μ) g = ∫ᶻ a, kip (f a) g ∂μ :=
  map_integralZ μ f (kipLinear.flip g)

theorem kip_integralZ_right {α : Type} (μ : MeasureZ α) (f : B) (g : α → B) :
    kip f (∫ᶻ a, g a ∂μ) = ∫ᶻ a, kip f (g a) ∂μ :=
  map_integralZ μ g (kipLinear f)

theorem kip2_real_left (c : K) (f g : A → B) :
    kip2 (c • f) g = c • kip2 f g := by
  simp only [kip2, Pi.smul_apply, kip_real_left, integralZ_smul]

theorem kip2_conj_symm (f g : A → B) : conj (kip2 g f) = kip2 f g :=
  (map_integralZ volumeZ _ (starLinearEquiv K (A := KC)).toLinearMap).trans
    (integralZ_congr' fun _ _ => kip_conj_symm ..)

theorem kip2_self_pairZ (f : A → B) :
    kip2 f f = ((∫ᶻ a, pairZ (f a) (f a)) : K) :=
  (integralZ_congr' fun _ _ => kip_self ..).trans
    (map_integralZ volumeZ _ (Algebra.linearMap K KC)).symm

/-- Curried L² pairing as a bilinear map over K. -/
@[expose] def kip2Linear : (A → B) →ₗ[K] (A → B) →ₗ[K] KC where
  toFun f :=
    { toFun := kip2 f
      map_add' := kip2_add_right f
      map_smul' := kip2_real_right f }
  map_add' f g := LinearMap.ext (kip2_add_left f g)
  map_smul' c f := LinearMap.ext (kip2_real_left c f)

@[simp] theorem kip2Linear_apply (f g : A → B) : kip2Linear f g = kip2 f g := rfl

variable [IsScalarTower K KC B]

theorem kip2_smul_left (c : KC) (f g : A → B) :
    kip2 (c • f) g = conj c * kip2 f g := by
  simp only [kip2, Pi.smul_apply, kip_smul_left]
  exact (map_integralZ volumeZ _ (LinearMap.mul K KC (conj c))).symm

theorem kip2_smul_right (f : A → B) (c : KC) (g : A → B) :
    kip2 f (c • g) = c * kip2 f g := by
  simp only [kip2, Pi.smul_apply, kip_smul_right]
  exact (map_integralZ volumeZ _ (LinearMap.mul K KC c)).symm

theorem knorm2_smul (c : KC) (f : A → B) :
    knorm2 (c • f) = c.abs * knorm2 f := by
  simp only [knorm2, ← knorm_sq, Pi.smul_apply, knorm_smul, mul_pow, integralZ_const_mul]
  rw [K.sqrt_mul (sq_nonneg _), K.sqrt_sq c.abs_nonneg]

end

/-! ## Phase space -/

/-- Partial Fourier transform on the second variable. -/
@[expose] def fourierZSND {C : Type} [AddCommGroup C] [Module K C] [Prices C]
    [Arcs C] [Cart C] [Module KC C] (f : A × B → C) (z : A × B) : C :=
  fourierZ (fun y ↦ f (z.1,y)) z.2

/-- Symplectic pairing, position then frequency. -/
@[expose] def psPair (v w : A × A) : K := pairZ v.1 w.2 - pairZ v.2 w.1

/-- Orthogonal map. -/
@[expose] def KOrth (f : A → A) : Prop :=
  ∀ x y, pairZ (f x) (f y) = pairZ x y

/-- Linear symplectic map. -/
@[expose] def KSympl (M : A × A → A × A) : Prop :=
  ∀ v w, psPair (M v) (M w) = psPair v w

section
variable [Module KC B]

/-- Weyl translation. -/
@[expose] def weylShift (v : A × A) (x : A → B) (q : A) : B :=
  KC.phase (pairZ v.2 (q - (1/2 : K) • v.1)) • x (q - v.1)

/-- Wigner function (ket, bra). Normalized to L² mass. -/
@[expose] def kwig (x y : A → B) (v : A × A) : KC :=
  fourierScale A • fourierZ (fun t ↦ kip (y (v.1 - (1/2 : K) • t)) (x (v.1 + (1/2 : K) • t))) v.2

/-- Short-time Fourier transform (window, signal). -/
@[expose] def kwin (h x : A → B) (v : A × A) : KC :=
  kip2 (weylShift v h) x

end

/-- Counterclockwise phase-space rotation. -/
@[expose] def phaseRot (t : K) (v : A × A) : A × A :=
  (K.cos t • v.1 - K.sin t • v.2, K.sin t • v.1 + K.cos t • v.2)

/-- Normalized isotropic Gaussian at unit scale. -/
@[expose] def kVac (x : A) : KC :=
  (((K.sqrt (K.sqrt K.pi))⁻¹ ^ Nat.card (Cart.Index A) * K.exp (-pairZ x x / 2)) : K)

/-- Coherent-state quantization of a unitary map: for `M` both orthogonal
and symplectic. Phase fixed so that the vacuum is invariant. -/
@[expose] def kRotate (M : A × A → A × A) (x : A → KC) (q : A) : KC :=
  (fourierScale A ^ 2) •
    ∫ᶻ v, weylShift (M v) kVac q * kwin kVac x v

end Pack
end

section
namespace Pack
open ZoomCalc
open scoped ComplexConjugate

-- Local shorthand for Cartesian shapes with representation

local macro "∀shape " A:ident R:ident ", " t:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $t)
local macro "∀unit " B:ident S:ident ", " t:term : term =>
  `(∀shape $B $S, ∀ [Module KC $B] [IsScalarTower K KC $B] [UnitaryCart $B], $t)

/-! ## Linear change of variables -/

class LinChangeTheory : Prop where
  comp_linearEquiv : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : B → C}, IntegrableZ f volumeZ → ∀ e : A ≃ₗ[K] B,
      IntegrableZ (fun x ↦ f (e x)) volumeZ

  volumeZ_comp_linearEquiv : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f volumeZ → ∀ e : A ≃ₗ[K] A,
      (∫ᶻ x, f (e x)) = |LinearMap.det e.toLinearMap|⁻¹ • ∫ᶻ y, f y

export LinChangeTheory (volumeZ_comp_linearEquiv)

/-! ## L² and partial Fourier transform -/

class KIPTheory : Prop where
  -- Definiteness and norm inequalities
  knorm2_sq : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f volumeZ →
      knorm2 f ^ 2 = ∫ᶻ a, pairZ (f a) (f a)

  knorm2_eq_zero : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B}, IntegrableZ f volumeZ → (knorm2 f = 0 ↔ f = 0)

  knorm2_mono : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ {f : A → B}, IntegrableZ f volumeZ → ∀ {g : A → C}, IntegrableZ g volumeZ →
      (∀ a, knorm (f a) ≤ knorm (g a)) → knorm2 f ≤ knorm2 g

  knorm2_add_le : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f g : A → B}, IntegrableZ f volumeZ → IntegrableZ g volumeZ →
      knorm2 (f+g) ≤ knorm2 f + knorm2 g

  abs_integralZ_pairZ_le : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f g : A → B}, IntegrableZ f volumeZ → IntegrableZ g volumeZ →
      |∫ᶻ a, pairZ (f a) (g a)| ≤ knorm2 f * knorm2 g

  kip2_abs_le : ∀ [Zoom], ∀shape A R, ∀unit B S,
    ∀ {f g : A → B}, IntegrableZ f volumeZ → IntegrableZ g volumeZ →
      (kip2 f g).abs ≤ knorm2 f * knorm2 g

  -- Price
  price_knorm2 : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {p q b : ℝ}, PhaseBand p q f → Price b f →
      Price (b - Nat.card (Cart.Index A) * p / 2) (knorm2 f)

  price_of_price_knorm2 : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {p q b : ℝ}, PhaseBand p q f → Price b (knorm2 f) →
      Price (b - Nat.card (Cart.Index A) * q / 2) f

  price_knorm2_iff : ∀ [Zoom], ∀shape A R, ∀unit B S,
    ∀ {f : A → B} {p q b : ℝ}, PhaseBand p q f →
      (Price b (knorm2 f) ↔ ∀ g, PhaseBand p q g → Price 0 (knorm2 g) → Price b (kip2 g f))

  kip2_ext : ∀ [Zoom], ∀shape A R, ∀unit B S,
    ∀ {f g : A → B}, SoftZ f → SoftZ g → (∀ h, SoftZ h → kip2 h f = kip2 h g) → f = g

  -- Parameters
  liftsOn_kip2 : ∀ [Zoom], ∀shape A R, ∀unit B S,
    ∀ {α T : Type} [Reps α T] {s : Set α} {f g : α → A → B} {p : ℝ},
      LiftsOn (Function.uncurry f) (s ×ˢ Set.univ) →
      LiftsOn (Function.uncurry g) (s ×ˢ Set.univ) →
      (∀ t ∈ s, ∀ a, f t a ≠ 0 → g t a ≠ 0 → Price p a) →
        LiftsOn (fun t ↦ kip2 (f t) (g t)) s

  liftsOn_knorm2 : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {α T : Type} [Reps α T] {s : Set α} {f : α → A → B} {p : ℝ},
      LiftsOn (Function.uncurry f) (s ×ˢ Set.univ) →
      (∀ t ∈ s, ∀ a, f t a ≠ 0 → Price p a) →
        LiftsOn (fun t ↦ knorm2 (f t)) s

  arc_kip2 : ∀ [Zoom], ∀shape A R, ∀unit B S, ∀ {f g : K → A → B},
    Arc f → Arc g →
    (∀ t ∈ delta, IntegrableZ (f t) volumeZ) → (∀ t ∈ delta, IntegrableZ (g t) volumeZ) →
      Arc (fun t ↦ kip2 (f t) (g t))

  hasDifZ_kip2_arc : ∀ [Zoom], ∀shape A R, ∀unit B S, ∀ {f g : K → A → B},
    Arc f → Arc g →
    (∀ t ∈ delta, IntegrableZ (f t) volumeZ) → (∀ t ∈ delta, IntegrableZ (g t) volumeZ) →
    ∀ {t}, t ∈ delta → ∀ w, HasDifZ (fun t ↦ kip2 (f t) (g t)) t w
      (kip2 (fun a ↦ difZ (fun t ↦ f t a) t w) (g t) + kip2 (f t) (fun a ↦ difZ (fun t ↦ g t a) t w))

  kip2_integralZ : ∀ [Zoom], ∀shape A R, ∀unit B S,
    ∀ {α T : Type} [Reps α T] {μ : MeasureZ α} [μ.Local] {f : A → B} {g : α → A → B},
    Lifts f → LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ) →
    SupportZ (Function.uncurry g) (μ.set ×ˢ Set.univ) →
      kip2 f (fun a ↦ ∫ᶻ t, g t a ∂μ) = ∫ᶻ t, kip2 f (g t) ∂μ

  kip2_volumeZ_prod : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀unit C T, ∀ {f g : A × B → C},
    IntegrableZ f volumeZ → IntegrableZ g volumeZ →
      kip2 f g = ∫ᶻ a, kip2 (fun b ↦ f (a,b)) (fun b ↦ g (a,b))

  -- Fourier
  kip2_fourierZ : ∀ [Zoom], ∀shape A R, ∀unit B S, ∀ {f g : A → B},
    SoftZ f → SoftZ g → kip2 (fourierZ f) (fourierZ g) = kip2 f g

  knorm2_fourierZ : ∀ [Zoom], ∀shape A R, ∀unit B S, ∀ {f : A → B},
    SoftZ f → knorm2 (fourierZ f) = knorm2 f

  band_fourierZSND : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀shape C T,
    ∀ [Module KC C] [IsScalarTower K KC C] {f : A × B → C} {p : ℝ},
      Band p f → Band p (fourierZSND f)

  kip2_fourierZSND : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀unit C T, ∀ {f g : A × B → C},
    SoftZ f → SoftZ g → kip2 (fourierZSND f) (fourierZSND g) = kip2 f g

  knorm2_fourierZSND : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀unit C T, ∀ {f : A × B → C},
    SoftZ f → knorm2 (fourierZSND f) = knorm2 f

export KIPTheory (liftsOn_kip2 liftsOn_knorm2 arc_kip2 hasDifZ_kip2_arc kip2_integralZ)

end Pack
end

section
namespace ZoomCalc
open Pack

namespace PhaseBand

export Pack.KIPTheory (price_knorm2 price_of_price_knorm2 price_knorm2_iff band_fourierZSND)

end PhaseBand

namespace SoftZ

export Pack.KIPTheory (kip2_ext kip2_fourierZ knorm2_fourierZ kip2_fourierZSND knorm2_fourierZSND)

end SoftZ

namespace IntegrableZ

export Pack.LinChangeTheory (comp_linearEquiv)
export Pack.KIPTheory (knorm2_sq knorm2_eq_zero knorm2_mono knorm2_add_le abs_integralZ_pairZ_le
  kip2_abs_le kip2_volumeZ_prod)

end IntegrableZ

/-! ## Further lemmas -/

section

variable [Zoom] {α R : Type} [Reps α R] {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {s : Set α} {f g : α → B}

theorem LiftsOn.knorm (hf : LiftsOn f s) :
    LiftsOn (fun a ↦ knorm (f a)) s :=
  (hf.pairZ hf).sqrt

theorem LiftsOn.kip [Module KC B] [IsScalarTower K KC B] (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun a ↦ kip (f a) (g a)) s :=
  (hf.pairZ hg).mk ((hf.linear ((LinearMap.lsmul KC B KC.I).restrictScalars K)).pairZ hg)

end

variable [Zoom] [KIPTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem SoftZ.fourierZSND {C T : Type}
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    [Module KC C] [IsScalarTower K KC C]
    {f : A × B → C} (hf : SoftZ f) : SoftZ (fourierZSND f) :=
  let ⟨_,h⟩ := hf
  h.band_fourierZSND.softZ

namespace IntegrableZ

variable {f g : A → B}

theorem knorm2_pos (hf : IntegrableZ f volumeZ) : 0 < knorm2 f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (knorm2_nonneg _), ne_comm, Ne, hf.knorm2_eq_zero]

theorem price_knorm2_add (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) {p : ℝ}
    (hf' : Price p (knorm2 f)) (hg' : Price p (knorm2 g)) : Price p (knorm2 (f+g)) :=
  (hf'.add hg').of_abs_le (by
    rw [abs_of_nonneg (knorm2_nonneg _)]
    exact (hf.knorm2_add_le hg).trans (le_abs_self _))

variable [Module KC B] [UnitaryCart B]

theorem kip2_self (hf : IntegrableZ f volumeZ) : kip2 f f = (knorm2 f ^ 2 : K) := by
  rw [kip2_self_pairZ, hf.knorm2_sq]

theorem kip2_self_eq_zero (hf : IntegrableZ f volumeZ) : kip2 f f = 0 ↔ f = 0 := by
  rw [hf.kip2_self, KC.ofK_eq_zero, sq_eq_zero_iff, hf.knorm2_eq_zero]

variable [IsScalarTower K KC B]

theorem price_kip2 (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) {p q : ℝ}
    (hf' : Price p (knorm2 f)) (hg' : Price q (knorm2 g)) : Price (p+q) (kip2 f g) :=
  price_norm_iff.mp ((hf'.mul hg').of_abs_le (by
    rw [abs_of_nonneg (KC.abs_nonneg _)]
    exact (hf.kip2_abs_le hg).trans (le_abs_self _)))

end IntegrableZ

end ZoomCalc
end

namespace Pack
open ZoomCalc

/-! ## Orthogonal and symplectic algebra -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

open Module

variable (A) in
theorem finite_cart : FiniteDimensional K A :=
  .of_injective Cart.coord.toLinearMap Cart.coord.injective

private theorem pairZLinear_bijective :
    Function.Bijective (pairZLinear (A:=A)) := by
  constructor
  · exact fun _ _ h => pairZ_left_ext (LinearMap.congr_fun h)
  intro ℓ
  let := Fintype.ofFinite (Cart.Index A)
  refine ⟨Cart.coord.symm (fun i ↦ ℓ (Cart.unit i)), LinearMap.ext fun y => ?_⟩
  rw [pairZLinear_apply, pairZ_comm, pairZ_eq, LinearEquiv.apply_symm_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg ℓ (Cart.sum_coord y)

/-- Duality isomorphism by the Cartesian pairing. -/
def kDual : A ≃ₗ[K] Dual K A :=
  LinearEquiv.ofBijective pairZLinear pairZLinear_bijective

theorem kDual_apply (x y : A) : kDual x y = pairZ x y := Eq.refl _

/-- Adjoint equivalence. -/
@[expose] def kAdj (e : A ≃ₗ[K] B) : B ≃ₗ[K] A :=
  kDual.trans (e.dualMap.trans kDual.symm)

theorem pairZ_kAdj_left (e : A ≃ₗ[K] B) (x : B) (y : A) :
    pairZ (kAdj e x) y = pairZ x (e y) := by
  rw [← kDual_apply, kAdj, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, ← kDual_apply]
  rfl

theorem pairZ_kAdj_right (e : A ≃ₗ[K] B) (x : A) (y : B) :
    pairZ x (kAdj e y) = pairZ (e x) y := by rw [pairZ_comm, pairZ_kAdj_left, pairZ_comm]

@[simp] theorem kAdj_kAdj (e : A ≃ₗ[K] B) : kAdj (kAdj e) = e :=
  LinearEquiv.ext fun _ => pairZ_left_ext fun _ => by rw [pairZ_kAdj_left, pairZ_kAdj_right]

theorem det_kAdj (e : A ≃ₗ[K] A) :
    LinearMap.det (kAdj e).toLinearMap = LinearMap.det e.toLinearMap := by
  let := finite_cart A
  let D : A ≃ₗ[K] Dual K A := kDual
  have eqn : (kAdj e).toLinearMap =
      D.symm.toLinearMap ∘ₗ e.toLinearMap.dualMap ∘ₗ D.toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [eqn]
  exact (LinearMap.det_conj e.toLinearMap.dualMap D.symm).trans
    (LinearMap.det_dualMap e.toLinearMap)

theorem kAdj_symm (e : A ≃ₗ[K] B) : kAdj e.symm = (kAdj e).symm :=
  LinearEquiv.ext fun _ => (kAdj e).injective <| pairZ_left_ext fun _ => by
    rw [LinearEquiv.apply_symm_apply, pairZ_kAdj_left, pairZ_kAdj_left, LinearEquiv.symm_apply_apply]

private theorem linear_of_form (E : A ≃ₗ[K] Dual K A) (f : A → A)
    (h : ∀ x y, E (f x) (f y) = E x y) :
    IsLinearMap K f ∧ Function.Bijective f := by
  let := finite_cart A
  let b := Free.chooseBasis K A
  let T := b.constr K (fun i ↦ f (b i))
  let G := E.symm.toLinearMap ∘ₗ T.dualMap ∘ₗ E.toLinearMap
  have hG (x : A) : G (f x) = x := by
    change E.symm (T.dualMap (E (f x))) = x
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    apply b.ext
    intro i
    change E (f x) (b.constr K _ (b i)) = _
    rw [Basis.constr_basis, h]
  have surj : Function.Surjective G := fun x => ⟨_, hG x⟩
  let e := LinearEquiv.ofBijective G ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩
  have : f = e.symm :=
    funext fun x => e.injective <| (hG x).trans (e.apply_symm_apply x).symm
  rw [this]
  exact ⟨⟨map_add _, map_smul _⟩, e.symm.bijective⟩

private theorem abs_det_form (E : A ≃ₗ[K] Dual K A) (f : A →ₗ[K] A)
    (h : ∀ x y, E (f x) (f y) = E x y) :
    |LinearMap.det f| = 1 := by
  let := finite_cart A
  let G := E.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ E.toLinearMap
  have hG : G.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply E.injective
    change E (E.symm (f.dualMap (E (f x)))) = E x
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.ext (h x)
  have d : LinearMap.det G = LinearMap.det f :=
    (LinearMap.det_conj f.dualMap E.symm).trans (LinearMap.det_dualMap f)
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, sq]
  nth_rw 1 [← d]
  rw [← LinearMap.det_comp, hG, LinearMap.det_id]

/-- Symplectic rotation (positive quarter turn). -/
@[expose] def psJ : (A × A) ≃ₗ[K] (A × A) where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := Prod.ext rfl (neg_neg v.2)
  right_inv v := Prod.ext (neg_neg v.1) rfl
  map_add' _ _ := Prod.ext (neg_add ..) rfl
  map_smul' _ _ := Prod.ext (smul_neg ..).symm rfl

omit [Prices A] [Arcs A] [Cart A] in
theorem psJ_apply (v : A × A) : psJ v = (-v.2, v.1) := rfl

theorem pairZ_psJ (v w : A × A) : pairZ (psJ v) w = psPair v w := by
  rw [psJ_apply, pairZ_prod, psPair, sub_eq_add_neg]
  exact (congrArg (· + _) (pairZ_neg_left ..)).trans (add_comm ..)

private def psDual : (A × A) ≃ₗ[K] Dual K (A × A) :=
  psJ.trans kDual

private theorem psDual_apply (v w : A × A) : psDual v w = psPair v w :=
  (kDual_apply ..).trans (pairZ_psJ ..)

theorem psPair_swap (v w : A × A) : psPair v w = -psPair w v := by
  rw [psPair, psPair, pairZ_comm v.1, pairZ_comm v.2, neg_sub]

@[simp] theorem psPair_self (v : A × A) : psPair v v = 0 := by
  rw [psPair, pairZ_comm, sub_self]

theorem psPair_left_ext {x y : A × A} (h : ∀ z, psPair x z = psPair y z) : x = y :=
  psDual.injective <| LinearMap.ext fun z => by rw [psDual_apply, psDual_apply, h]

theorem psPair_right_ext {x y : A × A} (h : ∀ z, psPair z x = psPair z y) : x = y :=
  psPair_left_ext fun z => by rw [psPair_swap, h, ← psPair_swap]

theorem psPair_add_left (v w z : A × A) :
    psPair (v+w) z = psPair v z + psPair w z := by
  simp only [← pairZ_psJ, map_add, pairZ_add_left]

theorem psPair_sub_left (v w z : A × A) :
    psPair (v-w) z = psPair v z - psPair w z := by
  simp only [← pairZ_psJ, map_sub, pairZ_sub_left]

@[simp] theorem psPair_neg_left (v z : A × A) :
    psPair (-v) z = -psPair v z := by
  simp only [← pairZ_psJ, map_neg, pairZ_neg_left]

@[simp] theorem psPair_zero_left (z : A × A) :
    psPair 0 z = 0 := by
  simp only [← pairZ_psJ, map_zero, pairZ_zero_left]

theorem psPair_smul_left (c : K) (v z : A × A) :
    psPair (c • v) z = c * psPair v z := by
  simp only [← pairZ_psJ, map_smul, pairZ_smul_left]

theorem psPair_add_right (v w z : A × A) :
    psPair z (v+w) = psPair z v + psPair z w := by
  simp only [← pairZ_psJ, pairZ_add_right]

theorem psPair_sub_right (v w z : A × A) :
    psPair z (v-w) = psPair z v - psPair z w := by
  simp only [← pairZ_psJ, pairZ_sub_right]

@[simp] theorem psPair_neg_right (v z : A × A) :
    psPair z (-v) = -psPair z v := by
  simp only [← pairZ_psJ, pairZ_neg_right]

@[simp] theorem psPair_zero_right (z : A × A) :
    psPair z 0 = 0 := by
  simp only [← pairZ_psJ, pairZ_zero_right]

theorem psPair_smul_right (c : K) (v z : A × A) :
    psPair z (c • v) = c * psPair z v := by
  simp only [← pairZ_psJ, pairZ_smul_right]

namespace KOrth
variable {f g : A → A}

theorem id : KOrth (fun x : A ↦ x) := fun _ _ => rfl

theorem comp (hf : KOrth f) (hg : KOrth g) : KOrth (f ∘ g) :=
  fun _ _ => (hf ..).trans (hg ..)

theorem linear (hf : KOrth f) : IsLinearMap K f :=
  (linear_of_form kDual f hf).1

theorem bijective (hf : KOrth f) : Function.Bijective f :=
  (linear_of_form kDual f hf).2

/-- The induced linear equivalence. -/
@[expose] def equiv (hf : KOrth f) : A ≃ₗ[K] A :=
  LinearEquiv.ofBijective hf.linear.mk' hf.bijective

@[simp] theorem equiv_apply (hf : KOrth f) (x : A) : hf.equiv x = f x := rfl

theorem symm {e : A ≃ₗ[K] A} (h : KOrth e) : KOrth e.symm :=
  fun x y => by rw [← h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem invFun (hf : KOrth f) : KOrth (Function.invFun f) :=
  fun x y => by
    have h := Function.rightInverse_invFun hf.bijective.2
    rw [← hf, h x, h y]

theorem abs_det {f : A →ₗ[K] A} (hf : KOrth f) : |LinearMap.det f| = 1 :=
  abs_det_form kDual f hf

end KOrth

namespace KSympl
variable {f g : (A × A) → (A × A)}

theorem id : KSympl (fun x : (A × A) ↦ x) := fun _ _ => rfl

theorem comp (hf : KSympl f) (hg : KSympl g) : KSympl (f ∘ g) :=
  fun _ _ => (hf ..).trans (hg ..)

theorem linear (hf : KSympl f) : IsLinearMap K f :=
  (linear_of_form psDual f (fun _ _ => by rw [psDual_apply, psDual_apply, hf])).1

theorem bijective (hf : KSympl f) : Function.Bijective f :=
  (linear_of_form psDual f (fun _ _ => by rw [psDual_apply, psDual_apply, hf])).2

/-- The induced linear equivalence. -/
@[expose] def equiv (hf : KSympl f) : (A × A) ≃ₗ[K] (A × A) :=
  LinearEquiv.ofBijective hf.linear.mk' hf.bijective

@[simp] theorem equiv_apply (hf : KSympl f) (x : (A × A)) : hf.equiv x = f x := rfl

theorem symm {e : (A × A) ≃ₗ[K] (A × A)} (h : KSympl e) : KSympl e.symm :=
  fun x y => by rw [← h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem invFun (hf : KSympl f) : KSympl (Function.invFun f) :=
  fun x y => by
    have h := Function.rightInverse_invFun hf.bijective.2
    rw [← hf, h x, h y]

theorem abs_det {f : (A × A) →ₗ[K] (A × A)} (hf : KSympl f) : |LinearMap.det f| = 1 :=
  abs_det_form psDual f (fun _ _ => by rw [psDual_apply, psDual_apply, hf])

end KSympl

theorem KOrth.kAdj_eq {e : A ≃ₗ[K] A} (h : KOrth e) : kAdj e = e.symm :=
  LinearEquiv.ext fun _ => pairZ_left_ext fun y => by
    rw [pairZ_kAdj_left, ← h (e.symm _) y, LinearEquiv.apply_symm_apply]

theorem KOrth.knorm {f : A → A} (hf : KOrth f) (x : A) : knorm (f x) = knorm x := by
  rw [Pack.knorm, Pack.knorm, hf]

theorem KOrth.price_iff {f : A → A} (hf : KOrth f) {p : ℝ} {x : A} :
    Price p (f x) ↔ Price p x := by rw [← price_knorm_iff, hf.knorm, price_knorm_iff]

theorem KOrth.kSympl_iff {M : A × A → A × A} (h : KOrth M) :
    KSympl M ↔ ∀ v, psJ (M v) = M (psJ v) := by
  constructor
  · intro hm v
    apply pairZ_left_ext
    intro w
    obtain ⟨w,rfl⟩ := h.bijective.2 w
    rw [pairZ_psJ, hm, h, pairZ_psJ]
  · intro hm v w
    rw [← pairZ_psJ, hm, h, pairZ_psJ]

theorem kOrth_psJ : KOrth (psJ (A:=A)) := fun v w => by
  rw [psJ_apply, psJ_apply, pairZ_prod, pairZ_prod]
  change pairZ (-_) (-_) + _ = _
  rw [pairZ_neg_left, pairZ_neg_right, neg_neg, add_comm]

theorem kSympl_psJ : KSympl (psJ (A:=A)) :=
  kOrth_psJ.kSympl_iff.mpr fun _ => rfl

section
omit [Prices A] [Arcs A] [Cart A]

theorem phaseRot_eq (t : K) (v : A × A) :
    phaseRot t v = K.cos t • v + K.sin t • psJ v := by
  ext
  · simp only [phaseRot, sub_eq_add_neg, psJ_apply, Prod.fst_add, Prod.smul_fst, smul_neg]
  · exact add_comm ..

@[simp] theorem psJ_psJ (v : A × A) : psJ (psJ v) = -v := rfl

@[simp] theorem phaseRot_zero (v : A × A) : phaseRot 0 v = v := by simp [phaseRot_eq]

theorem phaseRot_add (s t : K) (v : A × A) :
    phaseRot (s+t) v = phaseRot s (phaseRot t v) := by
  simp only [phaseRot_eq, map_add, map_smul, psJ_psJ, K.sin_add, K.cos_add, add_smul,
    sub_smul, mul_smul, smul_add, smul_neg]
  rw [sub_eq_add_neg]
  ac_rfl

theorem phaseRot_pi_div_two (v : A × A) : phaseRot (K.pi/2) v = psJ v := by
  rw [phaseRot_eq, K.cos_pi_div_two, K.sin_pi_div_two, zero_smul, one_smul, zero_add]

theorem phaseRot_pi (v : A × A) : phaseRot K.pi v = -v := by
  rw [phaseRot_eq, K.cos_pi, K.sin_pi, neg_one_smul, zero_smul, add_zero]

end

theorem kOrth_phaseRot (t : K) : KOrth (phaseRot (A:=A) t) := by
  intro v w
  simp only [phaseRot_eq, pairZ_add_left, pairZ_add_right, pairZ_smul_left, pairZ_smul_right,
    kOrth_psJ _ _]
  rw [pairZ_comm v (psJ w), pairZ_psJ, pairZ_psJ, psPair_swap w v]
  linear_combination pairZ v w * K.sin_sq_add_cos_sq t

theorem kSympl_phaseRot (t : K) : KSympl (phaseRot (A:=A) t) :=
  (kOrth_phaseRot t).kSympl_iff.mpr fun v => by
    rw [phaseRot_eq, map_add, map_smul, map_smul, ← phaseRot_eq]

theorem KOrth.phaseRot {M : A × A → A × A} (h : KOrth M) (hm : KSympl M)
    (t : K) (v : A × A) : phaseRot t (M v) = M (phaseRot t v) := by
  rw [phaseRot_eq, phaseRot_eq, h.kSympl_iff.mp hm, h.linear.map_add, h.linear.map_smul,
    h.linear.map_smul]

variable {R S : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [LinChangeTheory]

theorem KOrth.integralZ_comp {e : A → A} (he : KOrth e) {f : A → B}
    (hf : IntegrableZ f volumeZ) : (∫ᶻ x, f (e x)) = ∫ᶻ x, f x := by
  refine (volumeZ_comp_linearEquiv hf he.equiv).trans ?_
  rw [KOrth.abs_det he, inv_one, one_smul]

theorem KSympl.integralZ_comp {e : A × A → A × A} (he : KSympl e) {f : A × A → B}
    (hf : IntegrableZ f volumeZ) : (∫ᶻ x, f (e x)) = ∫ᶻ x, f x := by
  refine (volumeZ_comp_linearEquiv hf he.equiv).trans ?_
  rw [KSympl.abs_det he, inv_one, one_smul]

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
