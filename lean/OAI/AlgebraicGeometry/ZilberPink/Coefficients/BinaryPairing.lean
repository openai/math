module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

/-!
# Symmetric-power pairing formula
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

open OAI.NumberTheory.Transcendence Modularity.Pat
open Matrix

open Finset

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

def mass (m : ℕ) : DP.MatDP m R := diagonal (fun i => (multiplicity i : R))

lemma mass_transpose : (mass (R := R) m)ᵀ = mass m := by simp [mass]

lemma mass_mat_apply (A : DP.Mat R) (i j : Fin (m+1)) :
    (mass (R := R) m * DP.mat m A) i j =
      ∑ p ∈ fiber i, ∑ b ∈ fiber j, ∏ k, A (p k) (b k) := by
  simp_rw [← mat_count _ _ j]
  rw [sum_congr rfl (g := fun _ => DP.mat m A i j), mass, diagonal_mul]
  · simp [multiplicity]
  · intro p hp; rw [mem_fiber.mp hp]

lemma mass_mat_transpose (A : DP.Mat R) :
    (mass m * DP.mat m A)ᵀ = mass m * DP.mat m Aᵀ := by
  ext
  rw [transpose_apply, mass_mat_apply, mass_mat_apply, sum_comm]
  rfl

lemma mass_mat_map (f : R →+* S) (A : DP.Mat R) :
    mass m * DP.mat m (A.map f) = (mass m * DP.mat m A).map f := by
  ext
  simp_rw [map_apply, mass_mat_apply, map_sum, map_prod, map_apply]

lemma transpose_mat_mass (A : DP.Mat R) :
    (DP.mat m A)ᵀ * mass m = mass m * DP.mat m Aᵀ := by
  rw [← mass_mat_transpose, transpose_mul, mass_transpose]

lemma mat_pol (P A : DP.Mat R) :
    (DP.mat m P)ᵀ * (mass m * DP.mat m A) * DP.mat m P =
      mass m * DP.mat m (Pᵀ * A * P) := by
  rw [DP.mat_mul, DP.mat_mul, ← mul_assoc (DP.mat m _)ᵀ, transpose_mat_mass]
  simp only [mul_assoc]

variable [Algebra ℚ R]

def massDen (i : Fin (m+1)) : R :=
  algebraMap ℚ R (multiplicity i : ℚ)⁻¹

lemma mass_mul_diagonal :
    mass m * diagonal (massDen (R := R)) = 1 := by
  rw [mass, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  rw [massDen, ← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀, map_one]
  exact_mod_cast (multiplicity_pos i).ne'

def massGL (m : ℕ) : GL (Fin (m+1)) R :=
  ⟨mass m, diagonal massDen, mass_mul_diagonal,
    mul_eq_one_comm.mp mass_mul_diagonal⟩

def form (m : ℕ) (P : GL (Fin 2) R) : GL (Fin (m+1)) R :=
  massGL m * gl m P

lemma form_val (P : GL (Fin 2) R) :
    (form m P).val = mass m * DP.mat m P.val := rfl

lemma form_inv_val (P : GL (Fin 2) R) :
    ((form m P)⁻¹).val = DP.mat m (P⁻¹).val * diagonal massDen := rfl

lemma form_map [Algebra ℚ S] (f : R →+* S) (P : GL (Fin 2) R) :
    form m (GeneralLinearGroup.map f P) = GeneralLinearGroup.map f (form m P) :=
  Units.ext (mass_mat_map ..)

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym
