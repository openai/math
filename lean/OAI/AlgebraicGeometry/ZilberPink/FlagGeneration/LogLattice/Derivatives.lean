module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Divisibility
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module

/-!
# Derivative of a fraction: numerator
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix

variable {A R n : Type} [CommRing A] [CommRing R]

lemma act_inj {φ : A →+* R} (i : Function.Injective φ) :
    Function.Injective (fun M : Matrix n n A => M.map φ) :=
  fun _ _ e => Matrix.ext (fun a b => i (congrFun (congrFun e a) b))

lemma act_add (φ : A →+* R) (X Y : Matrix n n A) :
    (X+Y).map φ = X.map φ + Y.map φ :=
  Matrix.ext (fun _ _ => map_add φ _ _)
lemma act_sub (φ : A →+* R) (X Y : Matrix n n A) :
    (X-Y).map φ = X.map φ - Y.map φ :=
  Matrix.ext (fun _ _ => map_sub φ _ _)

variable [Algebra ℚ A]

def rate (D : Derivation ℚ A A) (g : A) (k : ℕ) (M : Matrix n n A) :=
  g • M.map D - ((k : A) * D g) • M

lemma rate_eval (φ : A →+* R) (D : Derivation ℚ A A) {g : A} (z : φ g = 0)
    (k : ℕ) (M : Matrix n n A) :
    (rate D g k M).map φ = -((k : R) • φ (D g) • M.map φ) := by
  rw [rate,act_sub,mat_map_smul,mat_map_smul,map_mul,map_natCast,z,
    zero_smul,zero_sub,smul_smul]

lemma derive_smul (D : Derivation ℚ A A) (a : A) (M : Matrix n n A) :
    (a • M).map D = a • M.map D + (D a) • M :=
  Matrix.ext (fun i j => by
    change D (a * M i j) = a * D (M i j) + D a * M i j
    rw [D.leibniz, smul_eq_mul,smul_eq_mul,mul_comm (M i j)])

lemma rate_cancel (D : Derivation ℚ A A) (g : A) (k : ℕ) (M : Matrix n n A) :
    rate D g k (g ^ k • M) = g ^ (k+1) • M.map D := by
  cases k with
  | zero => simp [rate]
  | succ k =>
    rw [rate,derive_smul,D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
      pow_succ,pow_succ]
    module

lemma rate_map_cancel [Algebra ℚ R] {D : Derivation ℚ A A} {D' : Derivation ℚ R R}
    {φ : A →+* R} (compat : ∀ a, D' (φ a) = φ (D a)) {M : Matrix n n A}
    {N : Matrix n n R} {g : A} {k : ℕ} (e : M.map φ = φ g ^ k • N) :
    (rate D g k M).map φ = φ g ^ (k+1) • N.map D' := by
  rw [← rate_cancel, ← e,rate,rate, act_sub, mat_map_smul,
    mat_map_smul,map_mul,map_natCast,compat]
  rw [show (M.map φ).map D' = (M.map D).map φ from Matrix.ext (fun _ _ => compat _)]
