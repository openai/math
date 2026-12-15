module

public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Jets
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators

/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace Flag
variable (F : Flag)

abbrev α := F.mat 0
abbrev β := F.mat 1

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)

def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)

/-- Flag norm penalty determined by the metric `M`. -/
def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2

def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

end Flag

def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))

/-- Sensor comparison fee after Gaussian normalization. -/
def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2

/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure Input (K : Type) [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace Input

variable (s : Input K)

abbrev Rows := Fin s.m ⊕ Fin 2

def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T

def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2

def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)

def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)

end Input

/-- The spectral inequality interface. -/
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound

end OAI.NumberTheory.Beal.Spectral
