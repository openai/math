module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Exact Fourier calculus

The core API. Assume `[FourierTheory]`; the implementation assembles
it from earlier Zoom-calculus results.

Highlights:

* `fourierCoeffZ_inj`: periodic liftable functions are determined by
  their Fourier coefficients, i.e. `fourierCoeffZ` at lattice points.
* `fourierZ_inj`: liftable functions of bounded support are determined
  by their Fourier transform.
* `arc_iff_fourierCoeffZ` and `arc_iff_fourierZ` detect arcs on either
  side, with no uniformity hypotheses!
* `hol_iff_fourierCoeffZ` and `hol_iff_fourierZ`: regularity at a scale is
  **equivalent** to exact support at the dual scale. Directional versions too,
  yielding anisotropic variants.
* `synthZ_fourierCoeffZ` and `fourierInvZ_fourierZ`: inversion whenever
  there is bounded support on both sides.
* `PhaseBand.fourierZ`.

All statements with vector values, with compatibility `[IsScalarTower]`.
Amplitude bounds also assume `[PriceSMul KC B]` on the target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
public section
noncomputable section

open Classical
open scoped ComplexConjugate

-- For build speed. On a variable Cartesian shape we infer `AddCommMonoid`
-- frequently and it's much faster to try this path first.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

-- Binders for Cartesian shapes A with raw shape R;
-- `∀ccart` for targets with compatible complex multiplication.

local macro "∀cart " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type}
       [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
       [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R],
       $e)

local macro "∀ccart " A:ident R:ident ", " e:term : term =>
  `(∀cart $A $R, ∀ [Module KC $A] [IsScalarTower K KC $A], $e)

/-- Core Fourier series and Fourier transform results. -/
class FourierTheory : Prop where
  -- Cube coefficients

  lifts_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → Lifts (fourierCoeffZ f)

  liftsOn_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {D T : Type} [Reps D T] {s : Set D} {f : D → A → B} {k : D → A},
      LiftsOn (Function.uncurry f) (s ×ˢ unitZ.set) → LiftsOn k s →
      LiftsOn (fun d => fourierCoeffZ (f d) (k d)) s

  price_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ [PriceSMul KC B] {f : A → B} {p : ℝ},
      LiftsOn f unitZ.set → (∀ x ∈ unitZ.set, Price p (f x)) →
      ∀ k, Price p (fourierCoeffZ f k)

  fourierCoeffZ_translate : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → PeriodicZ f → ∀ (y : A) {k}, CartInt k →
      fourierCoeffZ (fun x => f (x + y)) k = waveZ k y • fourierCoeffZ f k

  fourierCoeffZ_reflect : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → PeriodicZ f → ∀ {k}, CartInt k →
      fourierCoeffZ (fun x => f (-x)) k = fourierCoeffZ f (-k)

  unitZ_waveZ : ∀ [Zoom], ∀cart A R, ∀ {k : A}, CartInt k →
    ∫ᶻ x, waveZ k x ∂unitZ = if k = 0 then 1 else 0

  -- Lattice synthesis

  lifts_synthZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {g : A → B},
    LiftsOn g gridZ.set → GridSupportZ g → Lifts (synthZ g)

  liftsOn_synthZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {D T : Type} [Reps D T] {s : Set D} {g : D → A → B} {x : D → A},
      LiftsOn (Function.uncurry g) (s ×ˢ gridZ.set) →
      (∃ p, ∀ d ∈ s, ∀ k, CartInt k → g d k ≠ 0 → Price p k) →
      LiftsOn x s → LiftsOn (fun d => synthZ (g d) (x d)) s

  price_synthZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ [PriceSMul KC B] {g : A → B} {p q : ℝ},
      LiftsOn g gridZ.set →
      (∀ k, CartInt k → g k ≠ 0 → Price q k) →
      (∀ k, CartInt k → Price p (g k)) →
      ∀ x, Price (p + Nat.card (Cart.Index A) * min q 0) (synthZ g x)

  synthZ_translate : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {g : A → B},
    LiftsOn g gridZ.set → GridSupportZ g → ∀ {l : A}, CartInt l →
      ∀ x, synthZ (fun k => g (k + l)) x = waveZ (-l) x • synthZ g x

  synthZ_reflect : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {g : A → B},
    LiftsOn g gridZ.set → GridSupportZ g →
      ∀ x, synthZ (fun k => g (-k)) x = synthZ g (-x)

  fourierCoeffZ_synthZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {g : A → B},
    LiftsOn g gridZ.set → GridSupportZ g →
      ∀ {k}, CartInt k → fourierCoeffZ (synthZ g) k = g k

  -- Fourier series: uniqueness, arcs and calculus

  arc_iff_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : K → A → B},
    (∀ t ∈ delta, Lifts (f t)) → (∀ t ∈ delta, PeriodicZ (f t)) →
    ((∀ x, Arc (fun t => f t x)) ↔
      ∀ k, CartInt k → Arc (fun t => fourierCoeffZ (f t) k))

  fourierCoeffZ_inj : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f g : A → B},
    Lifts f → PeriodicZ f → Lifts g → PeriodicZ g →
    (∀ k, CartInt k → fourierCoeffZ f k = fourierCoeffZ g k) → f = g

  synthZ_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → PeriodicZ f → GridSupportZ (fourierCoeffZ f) →
    synthZ (fourierCoeffZ f) = f

  arc_line_iff_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → PeriodicZ f → ∀ {v : A},
      (∀ x, Arc (fun t => f (x + t • v))) ↔
        ∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → Price 0 (pairZ k v)

  hol_iff_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → PeriodicZ f → ∀ {q},
      (∀ x, Hol f (disc q x)) ↔
        ∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → Price (-q) k

  fourierCoeffZ_of_hasDifZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {f g : A → B} {v : A}, Lifts f → PeriodicZ f → Lifts g →
      (∀ x, HasDifZ f x v (g x)) →
      ∀ {k}, CartInt k →
        fourierCoeffZ g k =
          (KC.I * KC.ofK (2 * K.pi * pairZ k v)) • fourierCoeffZ f k

  hasDifZ_synthZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {g : A → B},
    LiftsOn g gridZ.set → GridSupportZ g →
    ∀ x v, HasDifZ (synthZ g) x v
      (synthZ (fun k => (KC.I * KC.ofK (2 * K.pi * pairZ k v)) • g k) x)

  -- Volume Fourier transform

  lifts_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → Lifts (fourierZ f)

  liftsOn_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {D T : Type} [Reps D T] {s : Set D} {f : D → A → B} {ξ : D → A},
      LiftsOn (Function.uncurry f) (s ×ˢ Set.univ) →
      (∃ p, ∀ d ∈ s, ∀ x, f d x ≠ 0 → Price p x) →
      LiftsOn ξ s → LiftsOn (fun d => fourierZ (f d) (ξ d)) s

  price_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ [PriceSMul KC B] {f : A → B} {p q : ℝ},
      Lifts f → (∀ x, f x ≠ 0 → Price q x) →
      (∀ x, Price p (f x)) →
      ∀ ξ, Price (p + Nat.card (Cart.Index A) * q) (fourierZ f ξ)

  fourierZ_translate : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ y ξ,
      fourierZ (fun x => f (x + y)) ξ = KC.phase (pairZ ξ y) • fourierZ f ξ

  fourierZ_dilate : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {c : K}, c ≠ 0 → ∀ ξ,
      fourierZ (fun x => f (c • x)) ξ =
        (|c| ^ Nat.card (Cart.Index A))⁻¹ • fourierZ f (c⁻¹ • ξ)

  -- Periodization

  lifts_periodizeZ : ∀ [Zoom], ∀cart A R, ∀cart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → Lifts (periodizeZ f)

  periodicZ_periodizeZ : ∀ [Zoom], ∀cart A R, ∀cart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → PeriodicZ (periodizeZ f)

  fourierCoeffZ_periodizeZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {k}, CartInt k →
      fourierCoeffZ (periodizeZ f) k =
        (fourierScale A)⁻¹ • fourierZ f ((2 * K.pi) • k)

  -- Fourier transforms: uniqueness, arcs, inversion and calculus

  arc_iff_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : K → A → B},
    (∀ t ∈ delta, Lifts (f t)) → (∀ t ∈ delta, BoundSupportZ (f t)) →
    ((∀ x, Arc (fun t => f t x)) ↔ ∀ ξ, Arc (fun t => fourierZ (f t) ξ))

  fourierZ_inj : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f g : A → B},
    Lifts f → BoundSupportZ f → Lifts g → BoundSupportZ g →
    fourierZ f = fourierZ g → f = g

  fourierInvZ_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → BoundSupportZ (fourierZ f) →
    fourierInvZ (fourierZ f) = f

  arc_line_iff_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {v : A},
      (∀ x, Arc (fun t => f (x + t • v))) ↔
        ∀ ξ, fourierZ f ξ ≠ 0 → Price 0 (pairZ ξ v)

  hol_iff_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {q},
      (∀ x, Hol f (disc q x)) ↔
        ∀ ξ, fourierZ f ξ ≠ 0 → Price (-q) ξ

  arc_line_fourierZ_iff : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {v : A},
      (∀ ξ, Arc (fun t => fourierZ f (ξ + t • v))) ↔
        ∀ x, f x ≠ 0 → Price 0 (pairZ x v)

  hol_fourierZ_iff : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f → ∀ {p},
      (∀ ξ, Hol (fourierZ f) (disc p ξ)) ↔
        ∀ x, f x ≠ 0 → Price (-p) x

  fourierZ_of_hasDifZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {f g : A → B} {v : A}, Lifts f → BoundSupportZ f → Lifts g →
      (∀ x, HasDifZ f x v (g x)) →
      ∀ ξ, fourierZ g ξ = (KC.I * KC.ofK (pairZ ξ v)) • fourierZ f ξ

  hasDifZ_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ {f : A → B},
    Lifts f → BoundSupportZ f →
    ∀ ξ v, HasDifZ (fourierZ f) ξ v
      (fourierZ (fun x => (-(KC.I * KC.ofK (pairZ x v))) • f x) ξ)

  -- Products and Parseval

  fourierCoeffZ_bilin : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ccart C T, ∀ccart D U,
    ∀ (L : B →ₗ[KC] C →ₗ[KC] D) {f : A → B} {g : A → C},
      Lifts f → PeriodicZ f → Lifts g → PeriodicZ g →
      ∀ {k}, CartInt k →
      GridSupportZ (fun l => L (fourierCoeffZ f l) (fourierCoeffZ g (k - l))) →
      fourierCoeffZ (fun x => L (f x) (g x)) k =
        ∫ᶻ l, L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)) ∂gridZ

  fourierZ_bilin : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ccart C T, ∀ccart D U,
    ∀ (L : B →ₗ[KC] C →ₗ[KC] D) {f : A → B} {g : A → C},
      Lifts f → BoundSupportZ f → Lifts g → BoundSupportZ g →
      ∀ ξ, BoundSupportZ (fun η => L (fourierZ f η) (fourierZ g (ξ - η))) →
      fourierZ (fun x => L (f x) (g x)) ξ =
        fourierScale A • ∫ᶻ η, L (fourierZ f η) (fourierZ g (ξ - η))

  parseval_fourierCoeffZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ccart C T, ∀cart D U,
    ∀ (L : B →ₗ[K] C →ₗ[K] D),
      (∀ y z, L (KC.I • y) (KC.I • z) = L y z) →
      ∀ {f : A → B} {g : A → C},
        Lifts f → PeriodicZ f → Lifts g → PeriodicZ g →
        GridSupportZ (fourierCoeffZ f) →
        ∫ᶻ x, L (f x) (g x) ∂unitZ =
          ∫ᶻ k, L (fourierCoeffZ f k) (fourierCoeffZ g k) ∂gridZ

  parseval_fourierZ : ∀ [Zoom], ∀cart A R, ∀ccart B S, ∀ccart C T, ∀cart D U,
    ∀ (L : B →ₗ[K] C →ₗ[K] D),
      (∀ y z, L (KC.I • y) (KC.I • z) = L y z) →
      ∀ {f : A → B} {g : A → C},
        Lifts f → BoundSupportZ f → Lifts g → BoundSupportZ g →
        BoundSupportZ (fourierZ f) →
        ∫ᶻ x, L (f x) (g x) = ∫ᶻ ξ, L (fourierZ f ξ) (fourierZ g ξ)

  -- Iteration over product spaces

  fourierCoeffZ_prod : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    LiftsOn f unitZ.set →
    ∀ z, fourierCoeffZ f z =
      fourierCoeffZ (fun x => fourierCoeffZ (fun y => f (x, y)) z.2) z.1

  fourierCoeffZ_prod' : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    LiftsOn f unitZ.set →
    ∀ z, fourierCoeffZ f z =
      fourierCoeffZ (fun y => fourierCoeffZ (fun x => f (x, y)) z.1) z.2

  synthZ_prod : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    LiftsOn f gridZ.set → GridSupportZ f →
    ∀ z, synthZ f z =
      synthZ (fun x => synthZ (fun y => f (x, y)) z.2) z.1

  synthZ_prod' : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    LiftsOn f gridZ.set → GridSupportZ f →
    ∀ z, synthZ f z =
      synthZ (fun y => synthZ (fun x => f (x, y)) z.1) z.2

  fourierZ_prod : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    Lifts f → BoundSupportZ f →
    ∀ z, fourierZ f z =
      fourierZ (fun x => fourierZ (fun y => f (x, y)) z.2) z.1

  fourierZ_prod' : ∀ [Zoom], ∀cart A R, ∀cart D T, ∀ccart B S, ∀ {f : A × D → B},
    Lifts f → BoundSupportZ f →
    ∀ z, fourierZ f z =
      fourierZ (fun y => fourierZ (fun x => f (x, y)) z.1) z.2

export FourierTheory (
  lifts_fourierCoeffZ
  liftsOn_fourierCoeffZ
  price_fourierCoeffZ
  fourierCoeffZ_translate
  fourierCoeffZ_reflect
  unitZ_waveZ
  lifts_synthZ
  liftsOn_synthZ
  price_synthZ
  synthZ_translate
  synthZ_reflect
  fourierCoeffZ_synthZ
  arc_iff_fourierCoeffZ
  fourierCoeffZ_inj
  arc_line_iff_fourierCoeffZ
  synthZ_fourierCoeffZ
  hol_iff_fourierCoeffZ
  fourierCoeffZ_of_hasDifZ
  hasDifZ_synthZ
  lifts_fourierZ
  liftsOn_fourierZ
  price_fourierZ
  fourierZ_translate
  fourierZ_dilate
  lifts_periodizeZ
  periodicZ_periodizeZ
  fourierCoeffZ_periodizeZ
  arc_iff_fourierZ
  fourierZ_inj
  fourierInvZ_fourierZ
  arc_line_iff_fourierZ
  hol_iff_fourierZ
  arc_line_fourierZ_iff
  hol_fourierZ_iff
  fourierZ_of_hasDifZ
  hasDifZ_fourierZ
  fourierCoeffZ_bilin
  fourierZ_bilin
  parseval_fourierCoeffZ
  parseval_fourierZ
  fourierCoeffZ_prod
  fourierCoeffZ_prod'
  synthZ_prod
  synthZ_prod'
  fourierZ_prod
  fourierZ_prod'
)

/-! ## Corollaries -/

variable [Zoom]

section

variable {A B R S : Type} [Reps A R] [Reps B S]
variable [Sub A] [Prices A] [Arcs A] [Zero B] [Arcs B]
variable {p q : ℝ} {f : A → B}

theorem PhaseBand.boundSupportZ (hf : PhaseBand p q f) : BoundSupportZ f :=
  ⟨_, hf.support⟩

theorem SoftZ.boundSupportZ (hf : SoftZ f) : BoundSupportZ f :=
  let ⟨_, h⟩ := hf
  h.boundSupportZ

end

variable [FourierTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]
variable {p q : ℝ} {f g : A → B}

/-! ### Continuum inversion and regularity -/

theorem fourierZ_reflect (hf : Lifts f) (hc : BoundSupportZ f) (ξ : A) :
    fourierZ (fun x => f (-x)) ξ = fourierZ f (-ξ) := by
  simpa using fourierZ_dilate hf hc (c := -1) (by simp) ξ

theorem fourierZ_fourierInvZ (hf : Lifts f) (hc : BoundSupportZ f)
    (h : BoundSupportZ (fourierZ f)) : fourierZ (fourierInvZ f) = f := by
  funext x
  exact (fourierZ_reflect (lifts_fourierZ hf hc) h x).trans
    (congrFun (fourierInvZ_fourierZ hf hc h) x)

theorem PhaseBand.fourierZ (hf : PhaseBand p q f) : PhaseBand q p (fourierZ f) where
  lifts := lifts_fourierZ hf.lifts hf.boundSupportZ
  support := (hol_iff_fourierZ hf.lifts hf.boundSupportZ).mp hf.hol
  hol := (hol_fourierZ_iff hf.lifts hf.boundSupportZ).mpr hf.support

theorem SoftZ.fourierZ (hf : SoftZ f) : SoftZ (fourierZ f) :=
  let ⟨_, h⟩ := hf
  h.fourierZ.softZ

theorem SoftZ.fourierInvZ_fourierZ (hf : SoftZ f) : fourierInvZ (ZoomCalc.fourierZ f) = f :=
  ZoomCalc.fourierInvZ_fourierZ hf.lifts hf.boundSupportZ hf.fourierZ.boundSupportZ

theorem SoftZ.fourierZ_fourierInvZ (hf : SoftZ f) : ZoomCalc.fourierZ (fourierInvZ f) = f :=
  ZoomCalc.fourierZ_fourierInvZ hf.lifts hf.boundSupportZ hf.fourierZ.boundSupportZ

theorem SoftZ.fourierZ_fourierZ (hf : SoftZ f) (x : A) :
    ZoomCalc.fourierZ (ZoomCalc.fourierZ f) x = f (-x) := by
  simpa only [fourierInvZ, neg_neg] using congrFun hf.fourierInvZ_fourierZ (-x)

theorem fourierZ_cube (hf : SoftZ f) :
    fourierZ (fourierZ (fourierZ f)) = fourierInvZ f :=
  funext hf.fourierZ.fourierZ_fourierZ

theorem PhaseBand.fourierInvZ (hf : PhaseBand p q f) : PhaseBand q p (fourierInvZ f) := by
  rw [← fourierZ_cube hf.softZ]
  exact hf.fourierZ.fourierZ.fourierZ

theorem SoftZ.fourierInvZ (hf : SoftZ f) : SoftZ (fourierInvZ f) :=
  let ⟨_, h⟩ := hf
  h.fourierInvZ.softZ

theorem phaseBand_iff_support :
    PhaseBand p q f ↔ Lifts f ∧ (∀ x, f x ≠ 0 → Price (-p) x) ∧
      ∀ ξ, fourierZ f ξ ≠ 0 → Price (-q) ξ :=
  ⟨fun h => ⟨h.lifts, h.support, h.fourierZ.support⟩,
    fun ⟨h, hp, hq⟩ => ⟨h, hp, (hol_iff_fourierZ h ⟨_, hp⟩).mpr hq⟩⟩

theorem softZ_iff_support :
    SoftZ f ↔ Lifts f ∧ BoundSupportZ f ∧ BoundSupportZ (fourierZ f) := by
  refine ⟨fun h => ⟨h.lifts, h.boundSupportZ, h.fourierZ.boundSupportZ⟩, ?_⟩
  rintro ⟨h, ⟨p, hp⟩, ⟨q, hq⟩⟩
  apply PhaseBand.softZ (p := -p) (q := -q)
  rw [phaseBand_iff_support, neg_neg, neg_neg]
  exact ⟨h, hp, hq⟩

/-! ### Synthesis and regularity -/

theorem gridSupportZ_fourierCoeffZ (hf : Lifts f) (hp : PeriodicZ f)
    (h : ∀ x, Hol f (disc q x)) : GridSupportZ (fourierCoeffZ f) :=
  ⟨_, (hol_iff_fourierCoeffZ hf hp).mp h⟩

theorem synthZ_fourierCoeffZ_of_hol (hf : Lifts f) (hp : PeriodicZ f)
    (h : ∀ x, Hol f (disc q x)) : synthZ (fourierCoeffZ f) = f :=
  synthZ_fourierCoeffZ hf hp (gridSupportZ_fourierCoeffZ hf hp h)

theorem hol_synthZ_iff (hg : LiftsOn g gridZ.set) (hc : GridSupportZ g) :
    (∀ x, Hol (synthZ g) (disc q x)) ↔ ∀ k, CartInt k → g k ≠ 0 → Price (-q) k := by
  rw [hol_iff_fourierCoeffZ (lifts_synthZ hg hc) (periodicZ_synthZ g)]
  exact forall_congr' fun k => forall_congr' fun hk => by rw [fourierCoeffZ_synthZ hg hc hk]

theorem hol_synthZ (hg : LiftsOn g gridZ.set)
    (h : ∀ k, CartInt k → g k ≠ 0 → Price (-q) k) :
    ∀ x, Hol (synthZ g) (disc q x) :=
  (hol_synthZ_iff hg ⟨_, h⟩).mpr h

theorem arc_synthZ_iff {g : K → A → B}
    (hg : ∀ t ∈ delta, LiftsOn (g t) gridZ.set)
    (hc : ∀ t ∈ delta, GridSupportZ (g t)) :
    (∀ x, Arc (fun t => synthZ (g t) x)) ↔
      ∀ k, CartInt k → Arc (fun t => g t k) := by
  refine (arc_iff_fourierCoeffZ
    (fun _ ht => lifts_synthZ (hg _ ht) (hc _ ht)) (fun _ _ => periodicZ_synthZ _)).trans ?_
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h : Set.EqOn (fun t => fourierCoeffZ (synthZ (g t)) k) (fun t => g t k) delta :=
    fun _ ht => fourierCoeffZ_synthZ (hg _ ht) (hc _ ht) hk
  exact ⟨(·.congr h), (·.congr h.symm)⟩

section
include R

/-- Coefficients of a constant function. -/
theorem fourierCoeffZ_const (b : B) {k : A} (hk : CartInt k) :
    fourierCoeffZ (fun _ => b) k = if k = 0 then b else 0 := by
  let L : KC →ₗ[KC] B := LinearMap.toSpanSingleton KC B b
  rw [fourierCoeffZ_apply]
  have h := map_integralZ unitZ (waveZ (-k)) (L.restrictScalars K)
  rw [unitZ_waveZ hk.neg, neg_eq_zero] at h
  refine h.symm.trans ?_
  change (if k = 0 then (1 : KC) else 0) • b = _
  split <;> simp

theorem fourierCoeffZ_waveZ_smul (b : B) {l k : A} (hl : CartInt l) (hk : CartInt k) :
    fourierCoeffZ (fun x => waveZ l x • b) k = if k = l then b else 0 := by
  simpa only [fourierCoeffZ_const b (hk.sub hl), sub_eq_zero] using
    fourierCoeffZ_modulate (fun _ => b) l k

theorem fourierCoeffZ_waveZ {l k : A} (hl : CartInt l) (hk : CartInt k) :
    fourierCoeffZ (waveZ l) k = if k = l then 1 else 0 := by
  simpa only [smul_eq_mul, mul_one] using fourierCoeffZ_waveZ_smul (1 : KC) hl hk

end

/-! ### Product formulas -/

section

variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
  [Module KC C] [IsScalarTower K KC C]
variable {D U : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D U] [AddCommGroup U] [Module ℝ U] [RepsCart D U]
  [Module KC D] [IsScalarTower K KC D]
include U
variable (L : B →ₗ[KC] C →ₗ[KC] D)

theorem fourierCoeffZ_bilin_of_support {f : A → B} {g : A → C}
    (hf : Lifts f) (hpf : PeriodicZ f) (hg : Lifts g) (hpg : PeriodicZ g)
    (h : GridSupportZ (fourierCoeffZ f)) {k : A} (hk : CartInt k) :
    fourierCoeffZ (fun x => L (f x) (g x)) k =
      ∫ᶻ l, L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)) ∂gridZ := by
  apply fourierCoeffZ_bilin L hf hpf hg hpg hk
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun l hl hn => hp _ hl fun e => hn (by simp [e])⟩

theorem fourierZ_bilin_of_support {f : A → B} {g : A → C}
    (hf : Lifts f) (hcf : BoundSupportZ f) (hg : Lifts g) (hcg : BoundSupportZ g)
    (h : BoundSupportZ (fourierZ f)) (ξ : A) :
    fourierZ (fun x => L (f x) (g x)) ξ =
      fourierScale A • ∫ᶻ η, L (fourierZ f η) (fourierZ g (ξ - η)) := by
  apply fourierZ_bilin L hf hcf hg hcg ξ
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun η hn => hp _ fun e => hn (by simp [e])⟩

/-- The spectral support is contained in the Minkowski sum,
even without bounded spectral supports. -/
theorem exists_of_fourierCoeffZ_bilin_ne {f : A → B} {g : A → C}
    (hf : Lifts f) (hpf : PeriodicZ f) (hg : Lifts g) (hpg : PeriodicZ g)
    {k : A} (hk : CartInt k) (hn : fourierCoeffZ (fun x => L (f x) (g x)) k ≠ 0) :
    ∃ l, CartInt l ∧ L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)) ≠ 0 := by
  by_contra! h
  apply hn
  rw [fourierCoeffZ_bilin L hf hpf hg hpg hk ⟨0, fun l hl hne => (hne (h l hl)).elim⟩]
  exact (integralZ_congr' h).trans (integralZ_zero _)

/-- The spectral support is contained in the Minkowski sum,
even without bounded spectral supports. -/
theorem exists_of_fourierZ_bilin_ne {f : A → B} {g : A → C}
    (hf : Lifts f) (hcf : BoundSupportZ f) (hg : Lifts g) (hcg : BoundSupportZ g)
    {ξ : A} (hn : fourierZ (fun x => L (f x) (g x)) ξ ≠ 0) :
    ∃ η, L (fourierZ f η) (fourierZ g (ξ - η)) ≠ 0 := by
  by_contra! h
  apply hn
  rw [fourierZ_bilin L hf hcf hg hcg ξ ⟨0, fun η hne => (hne (h η)).elim⟩]
  simp only [h, integralZ_zero, smul_zero]

end

/-! #### Scalar specializations -/

theorem fourierCoeffZ_mul {f g : A → KC}
    (hf : Lifts f) (hpf : PeriodicZ f) (hg : Lifts g) (hpg : PeriodicZ g)
    (h : GridSupportZ (fourierCoeffZ f)) {k : A} (hk : CartInt k) :
    fourierCoeffZ (fun x => f x * g x) k =
      ∫ᶻ l, fourierCoeffZ f l * fourierCoeffZ g (k - l) ∂gridZ :=
  fourierCoeffZ_bilin_of_support (LinearMap.mul KC KC) hf hpf hg hpg h hk

theorem fourierZ_mul {f g : A → KC}
    (hf : Lifts f) (hcf : BoundSupportZ f) (hg : Lifts g) (hcg : BoundSupportZ g)
    (h : BoundSupportZ (fourierZ f)) (ξ : A) :
    fourierZ (fun x => f x * g x) ξ =
      fourierScale A • ∫ᶻ η, fourierZ f η * fourierZ g (ξ - η) :=
  fourierZ_bilin_of_support (LinearMap.mul KC KC) hf hcf hg hcg h ξ

private def conjMulBilin : KC →ₗ[K] KC →ₗ[K] KC :=
  (LinearMap.mul K KC).comp (starLinearEquiv K (A := KC)).toLinearMap

omit [FourierTheory] in
private theorem conjMulBilin_I (y z : KC) :
    conjMulBilin (KC.I • y) (KC.I • z) = conjMulBilin y z := by
  change conj (KC.I * y) * (KC.I * z) = conj y * z
  rw [map_mul, KC.conj_I, mul_mul_mul_comm, neg_mul, KC.I_mul_I, neg_neg, one_mul]

theorem parseval_fourierCoeffZ_kc {f g : A → KC}
    (hf : Lifts f) (hpf : PeriodicZ f) (hg : Lifts g) (hpg : PeriodicZ g)
    (h : GridSupportZ (fourierCoeffZ f)) :
    ∫ᶻ x, conj (f x) * g x ∂unitZ =
      ∫ᶻ k, conj (fourierCoeffZ f k) * fourierCoeffZ g k ∂gridZ :=
  parseval_fourierCoeffZ conjMulBilin conjMulBilin_I hf hpf hg hpg h

theorem parseval_fourierZ_kc {f g : A → KC}
    (hf : Lifts f) (hcf : BoundSupportZ f) (hg : Lifts g) (hcg : BoundSupportZ g)
    (h : BoundSupportZ (fourierZ f)) :
    ∫ᶻ x, conj (f x) * g x = ∫ᶻ ξ, conj (fourierZ f ξ) * fourierZ g ξ :=
  parseval_fourierZ conjMulBilin conjMulBilin_I hf hcf hg hcg h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
