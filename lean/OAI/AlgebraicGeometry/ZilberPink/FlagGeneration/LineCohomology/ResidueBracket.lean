module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Classes
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Residue bracket and cohomology pairing candidate
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex R d n)

/-- Laurent polynomial pairing in split coordinates. -/
def ribbon : Col n R →ₗ[LP R] Col n R →ₗ[LP R] LP R :=
  U.Q.val.toBilin'

lemma ribbon_eq (x y) : U.ribbon x y = x ⬝ᵥ U.Q.val *ᵥ y :=
  Matrix.toBilin'_apply' ..

lemma lmap_ribbon (φ : R →+* S) (x y) :
    lmap φ (U.ribbon x y) = (U.map φ).ribbon (carry (lmap φ) x) (carry (lmap φ) y) := by
  rw [ribbon_eq, ribbon_eq]
  change _ = _ ⬝ᵥ U.Q.val.map (lmap φ) *ᵥ _
  rw [← carry_mulVec]
  simp [dotProduct]

/-- Minus coefficient at -1, i.e. residue at infinity. -/
def chord : Col n R →ₗ[R] Col n R →ₗ[R] R :=
  ((U.ribbon.flip.restrictScalars R).flip.restrictScalars R).compr₂ (-cf (-1))

lemma chord_eq (x y) : U.chord x y = -cf (-1) (U.ribbon x y) := rfl

lemma map_chord (φ : R →+* S) (x y) :
    φ (U.chord x y) = (U.map φ).chord (carry (lmap φ) x) (carry (lmap φ) y) := by
  rw [chord_eq, chord_eq, ← lmap_ribbon, cf_lmap, map_neg]

variable [Algebra ℚ R] [Algebra ℚ S]

/-- Cohomology pairing computed on canonical cycles. -/
def cupForm : (Idx n d → R) →ₗ[R] (Idx n d → R) →ₗ[R] R :=
  U.chord.compl₁₂ (pack 0) U.pole -
  U.chord.compl₁₂ U.pole (pack 0 - U.D.comp U.pole)

lemma duet_eq (v w) :
    U.cupForm v w = U.chord (pack 0 v) (U.pole w) -
      U.chord (U.pole v) (pack 0 w - U.D (U.pole w)) := rfl

lemma map_duet (φ : R →+* S) (v w) :
    φ (U.cupForm v w) = (U.map φ).cupForm (carry φ v) (carry φ w) := by
  simp only [duet_eq, map_sub, map_chord, carry_pack, carry_pole, carry_D]

/-- Algebraic pairing matrix. -/
def J : Matrix (Idx n d) (Idx n d) R :=
  LinearMap.BilinForm.toMatrix' U.cupForm

lemma J_eq (i j) : U.J i j = U.cupForm (Pi.single i 1) (Pi.single j 1) :=
  LinearMap.BilinForm.toMatrix'_apply ..

lemma toBilin_J : U.J.toBilin' = U.cupForm :=
  LinearEquiv.apply_symm_apply _ _

lemma duet_eq_dot (v w) : U.cupForm v w = v ⬝ᵥ U.J *ᵥ w := by
  rw [← toBilin_J, Matrix.toBilin'_apply']

lemma map_J (φ : R →+* S) :
    U.J.map φ = (U.map φ).J := by
  have h (i : Idx n d) : carry φ (Pi.single i 1) = Pi.single i 1 := by
    funext; simp [Pi.single_apply, apply_ite φ]
  ext
  rw [map_apply, J_eq, J_eq, map_duet, h, h]
