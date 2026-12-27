module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Pair
public import Mathlib.Analysis.Matrix.Normed

/-!
# Double theta gate definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

def e (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

def OT (τ z : ℂ) (p : ℤ) : ℂ :=
  e ((p + 1/2)^2 * τ/2 + (p + 1/2) * z + p/2)

/-- Odd theta. -/
def O (τ z : ℂ) : ℂ := ∑' p : ℤ, OT τ z p

def TT (τ z : ℂ) (m : ℤ) : ℂ := e (m^2 * τ/4 + m * z)

/-- Two even thetas. -/
def T (τ z : ℂ) (j : Fin 2) : ℂ :=
  ∑' n : ℤ, TT τ z (2*n + j.val)

/-- Arakelov-style normalizations. -/
def theta (τ : ℍ) (v : V) : ℂ := e (v 1 * ell τ v / 2) * O τ (ell τ v)

def R (τ : ℍ) (v : V) (j : Fin 2) : ℂ := e (v 1 * ell τ v) * T τ (ell τ v) j

/-- Double theta gate. -/
def M (τ : ℍ) (v w : V) : Mat2 :=
  of fun σ j => e (sgn σ * br v w / 2) * R τ ((2:ℝ)⁻¹ • v + sgn σ • w) j

def N (τ : ℍ) (v : V) : ℝ := (Real.sqrt ‖theta τ v‖)⁻¹

/-- Gate in convenient scalar normalization for elliptic exit. -/
def J (τ : ℍ) (z : ℂ) (w : V) : Mat2 :=
  (N τ ((ell τ).symm z) : ℂ) • M τ ((ell τ).symm z) w

def flipBit (q : ℤ) (j : Fin 2) : Fin 2 :=
  ⟨((q + j.val) % 2).toNat, by omega⟩

/-- Pauli shift. -/
def P (n : Z) : Mat2 :=
  of fun i j =>
    if i = flipBit (n 1) j then e (n 0 * (n 1 : ℂ) / 4 + n 0 * (j.val : ℂ) / 2)
    else 0

/-- Cusp rates. -/
def rates (v w : V) (j : Fin 2) : ℝ :=
  2*π * min (dz (v 1/2 + w 1 + j.val/2)) (dz (v 1/2 - w 1 + j.val/2)) ^ 2

structure Both (A : Mat2) (c : ℝ) : Prop where
  isUnit : IsUnit A
  norm_le : ‖A‖ ≤ c
  inv_le : ‖A⁻¹‖ ≤ c

/-- Separated normal form near elliptic coincidence. -/
structure Factor (τ : ℍ) (C : ℝ) where
  A : ℂ → Mat2
  B : V → Mat2
  U : V → ℂ → Mat2
  h : ℂ → ℂ
  a_bound {z} : z ≠ 0 → ‖z‖ < C⁻¹ → Both (A z) (C / ‖z‖)
  b_bound {w} : 0 < dlat ((2:ℝ) • w) → Both (B w) (C / dlat ((2:ℝ) • w))

  u_zero {w} : 0 < dlat ((2:ℝ) • w) → U w 0 = 1
  u_bound {w z} : 0 < dlat ((2:ℝ) • w) → ‖z‖ < C⁻¹ → Both (U w z) C
  u_det {w z} : 0 < dlat ((2:ℝ) • w) → ‖z‖ < C⁻¹ → (U w z).det = h z
  analytic {w z} : 0 < dlat ((2:ℝ) • w) → ‖z‖ < C⁻¹ → AnalyticAt ℂ (U w) z
  mul_eq {w z} : 0 < dlat ((2:ℝ) • w) → z ≠ 0 → ‖z‖ < C⁻¹ →
    J τ z w = A z * B w * U w z

structure Control (τ : ℍ) (C : ℝ) : Prop where
  n_bound {v} : 0 < dlat v → N τ v ≤ C / dlat v
  n_inv_bound {v} : 0 < dlat v → (N τ v)⁻¹ ≤ C / dlat v
  j_bound {z w} : 0 < dlat ((ell τ).symm z) → 0 < dlat ((2:ℝ) • w) →
    Both (J τ z w) (C / (dlat ((ell τ).symm z) ^ 2 * dlat ((2:ℝ) • w)))
  factor : Nonempty (Factor τ C)


structure Laws : Prop where
  addition (τ v w) : (M τ v w).det = -(theta τ v * theta τ ((2:ℝ) • w))
  theta_ne {τ v} : 0 < dlat v → theta τ v ≠ 0
  analytic (τ : ℍ) (v w) :
    AnalyticAt ℂ (fun z => M (UpperHalfPlane.ofComplex z) v w) (τ : ℂ)
  P_unitary (n) : P n ∈ unitary Mat2
  P_twice (n) : P (2 • n) = 1
  add_right (τ v w n) :
    M τ v (w + zcast n) = (ph (br (zcast n) w) : ℂ) • M τ v w
  add_left (τ v w n) :
    M τ (v + zcast n) w = (ph (br (zcast n) v / 4) : ℂ) •
      (diagonal (fun σ => (ph (sgn σ * br (zcast n) w) : ℂ)) * M τ v w * P n)
  N_add (τ v n) : N τ (v + zcast n) = N τ v
  modular (g : SL(2,ℤ)) :
    ∃ (c : ℍ → ℂˣ) (U : Mat2), U ∈ unitary Mat2 ∧
      ((∀ n : Z, ∃ m : Z, labelSL g • n = n + 4 • m) → U = 1) ∧
      ∀ τ v w, M (g • τ) ((↑(labelSL g) : SL(2,ℝ)) • v) ((↑(labelSL g) : SL(2,ℝ)) • w) =
        (c τ : ℂ) • (M τ v w * U)
  cusp :
    ∃ C ≥ (1 : ℝ), ∀ {τ : ℍ}, 1 ≤ τ.im → ∀ {v w}, 0 < dlat v → 0 < dlat ((2:ℝ) • w) →
      Both (M τ v w * diagonal (fun j => (Real.exp (τ.im * rates v w j) : ℂ)))
        (C / (dstar v * dstar ((2:ℝ) • w)))
  rate_bound (v w j) : |rates v w j| ≤ 8
  rate_lip (v v' w j) : |rates v w j - rates v' w j| ≤ 8 * dist v v'
  phase {τ : ℍ} {z : ℂ} : 0 < dlat ((ell τ).symm z) →
    ∃ α : ℂ → ℂ, (∀ ζ, ‖α ζ‖ = 1) ∧
      ∀ w, AnalyticAt ℂ (fun ζ => α ζ • J τ ζ w) z
  J_continuous (τ : ℍ) (w) {z} : 0 < dlat ((ell τ).symm z) →
    ContinuousAt (fun ζ => J τ ζ w) z
  compact {K : Set ℍ} : IsCompact K →
    (∀ τ ∈ K, 0.85 ≤ τ.im) → (∀ τ ∈ K, |τ.re| ≤ 1) →
      ∃ C ≥ 1, ∀ τ ∈ K, Control τ C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
