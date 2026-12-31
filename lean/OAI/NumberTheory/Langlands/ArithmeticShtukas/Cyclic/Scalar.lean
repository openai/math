module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-! Base change and evaluation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n : ℕ} {E : Type} (R : Type) [CommRing R] [Algebra ℂ R]
variable {S : Type} [CommRing S] [Algebra ℂ S]
variable {A B C : Word n E}

lemma extend_apply (f : Mat A B ℂ) (i j) : extend R f i j = algebraMap ℂ R (f i j) := rfl

lemma extend_add (f k : Mat A B ℂ) :
    extend R (f + k) = extend R f + extend R k :=
  Matrix.ext fun _ _ => map_add (algebraMap ℂ R) _ _

lemma extend_smul (c : ℂ) (f : Mat A B ℂ) :
    extend R (c • f) = c • extend R f := by
  ext i j
  simp [extend_apply, Algebra.smul_def]

lemma extend_mul (f : Mat B C ℂ) (g : Mat A B ℂ) :
    extend R (f * g) = extend R f * extend R g :=
  Matrix.map_mul

lemma extend_one : extend R (1 : Mat A A ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma extend_self (f : Mat A B ℂ) : extend ℂ f = f := rfl

variable {R}

lemma map_extend (φ : R →ₐ[ℂ] S) (f : Mat A B ℂ) :
    (extend R f).map φ = extend S f :=
  Matrix.ext fun _ _ => φ.commutes _

variable (O : Coordinate n E)

lemma Coordinate.ext_matrix {ι κ : Type} {f g : Matrix ι κ O}
    (h : ∀ x : D n E ℂ, f.map (O.eval x) = g.map (O.eval x)) : f = g :=
  Matrix.ext fun i j => O.dense fun x => Matrix.ext_iff.mpr (h x) i j

lemma Coordinate.eval_rho (x : D n E R) : (rho A O.x).map (O.eval x) = rho A x := by
  rw [map_rho]; exact congrArg (rho A) (O.eval_x x)

lemma Coordinate.eval_turn (θ : Equiv.Perm E) (x : D n E R) :
    (turn θ A B O.x).map (O.eval x) = turn θ A B x := by
  rw [map_turn]; exact congrArg (turn θ A B) (O.eval_x x)

lemma Coordinate.eval_coeff (θ : Equiv.Perm E) (x : D n E R) :
    (coeff θ A O.x).map (O.eval x) = coeff θ A x := by
  rw [map_coeff]; exact congrArg (coeff θ A) (O.eval_x x)

lemma Intertwines.extend (O : Coordinate n E) {f : Mat A B ℂ}
    (hf : Intertwines f) : Intertwines (extend R f) := by
  have e : rho B O.x * Cyclic.extend O f = Cyclic.extend O f * rho A O.x := by
    apply O.ext_matrix
    intro x
    rw [Matrix.map_mul, O.eval_rho, Matrix.map_mul, O.eval_rho, map_extend, extend_self]
    exact hf x
  intro x
  have h := congrArg (fun m => m.map (O.eval x)) e
  rwa [Matrix.map_mul, Matrix.map_mul, O.eval_rho, O.eval_rho, map_extend] at h

lemma functional_extend_mul (ℓ : R →ₗ[ℂ] ℂ) (f : Mat B C ℂ) (g : Mat A B R) :
    (extend R f * g).map ℓ = f * g.map ℓ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, extend_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma functional_mul_extend (ℓ : R →ₗ[ℂ] ℂ) (f : Mat B C R) (g : Mat A B ℂ) :
    (f * extend R g).map ℓ = f.map ℓ * g := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, extend_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
