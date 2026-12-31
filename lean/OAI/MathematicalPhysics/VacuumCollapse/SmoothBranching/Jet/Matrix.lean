module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Matrices of jets

Explicit calculation rules for the determinant, inverse and Jacobian operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

variable {ι κ σ r s t : Type*}

/-! ## Rules for D -/

@[simp] theorem D_intCast (i : ι) (n : ℤ) : D i (n : Jet ι) = 0 := by
  simpa using D_algebraMap i (n : ℝ)

@[simp] theorem D_natCast (i : ι) (n : ℕ) : D i (n : Jet ι) = 0 := by
  simpa using D_algebraMap i (n : ℝ)

@[simp] theorem D_ofNat (i : ι) (n : ℕ) [n.AtLeastTwo] :
    D i (ofNat(n) : Jet ι) = 0 :=
  D_natCast i n

theorem D_prod [DecidableEq r] (i : ι) (s : Finset r) (f : r → Jet ι) :
    D i (∏ a ∈ s, f a) = ∑ b ∈ s, ∏ a ∈ s, if a = b then D i (f a) else f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    have h a (ha : a ∈ s) : a ≠ c := by rintro rfl; exact hc ha
    rw [Finset.prod_insert hc, D_mul, ih, Finset.mul_sum, Finset.sum_insert hc]
    congr 1
    · rw [Finset.prod_insert hc, ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun _ ha => (ite_eq_right (h _ ha)).symm
    · refine Finset.sum_congr rfl fun _ hb => ?_
      rw [Finset.prod_insert hc, ite_eq_right (h _ hb).symm]

section Rectangular

variable (i : ι) (A B : Matrix r s (Jet ι))

@[simp] theorem D_matrixZero : (0 : Matrix r s (Jet ι)).map (D i) = 0 :=
  Matrix.map_zero _ (map_zero _)

@[simp] theorem D_matrixOne [DecidableEq r] : (1 : Matrix r r (Jet ι)).map (D i) = 0 :=
  Matrix.ext fun a b => by simp [Matrix.one_apply, apply_ite]

theorem D_matrixAdd : (A + B).map (D i) = A.map (D i) + B.map (D i) :=
  Matrix.map_add _ (map_add _) _ _

theorem D_matrixNeg : (-A).map (D i) = -A.map (D i) :=
  Matrix.map_neg _ (map_neg _) _

theorem D_matrixSub : (A - B).map (D i) = A.map (D i) - B.map (D i) :=
  Matrix.map_sub _ (map_sub _) _ _

theorem D_matrixSmul (f : Jet ι) :
    (f • A).map (D i) = D i f • A + f • A.map (D i) :=
  Matrix.ext fun _ _ => D_mul ..

theorem D_matrixMul [Fintype s] (C : Matrix s t (Jet ι)) :
    (A * C).map (D i) = A.map (D i) * C + A * C.map (D i) :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply, D_mul, Finset.sum_add_distrib]

theorem D_trace [Fintype r] (A : Matrix r r (Jet ι)) :
    D i A.trace = (A.map (D i)).trace :=
  map_sum ..

theorem D_matrixComm (j : ι) :
    (A.map (D j)).map (D i) = (A.map (D i)).map (D j) :=
  Matrix.ext fun _ _ => D_comm ..

end Rectangular

section Square

variable [Fintype r] [DecidableEq r] (i : ι) (A : Matrix r r (Jet ι))

/-- Jacobi's formula. -/
theorem D_det : D i A.det = (A.adjugate * A.map (D i)).trace := by
  calc D i A.det
    _ = ∑ b, (A.updateCol b fun c => D i (A c b)).det := by
      simp only [Matrix.det_apply', map_sum, D_mul, D_intCast, zero_mul, zero_add, D_prod,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun _ _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Matrix.updateCol_apply]
      by_cases h : a = b
      · subst a; rfl
      · simp only [ite_eq_right h]
    _ = _ := by
      simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
      rfl

theorem D_det_of_isUnit (h : IsUnit A.det) :
    D i A.det = A.det * (A⁻¹ * A.map (D i)).trace := by
  rw [D_det, ← smul_eq_mul A.det, ← Matrix.trace_smul, ← smul_mul_assoc, Matrix.inv_def, smul_smul,
    Ring.mul_inverse_cancel _ h, one_smul]

theorem D_matrixInv :
    A⁻¹.map (D i) = -(A⁻¹ * (A.map (D i) * A⁻¹)) := by
  by_cases h : IsUnit A.det
  · apply ((Matrix.isUnit_iff_isUnit_det A).mpr h).mul_left_cancel
    rw [mul_neg, Matrix.mul_nonsing_inv_cancel_left _ _ h]
    symm
    rw [neg_eq_iff_add_eq_zero, ← D_matrixMul, Matrix.mul_nonsing_inv _ h, D_matrixOne]
  · simp [Matrix.nonsing_inv_apply_not_isUnit A h]

/-! ## Units, evaluation and substitution -/

@[simp] theorem value_det : value A.det = (A.map value).det :=
  value.map_det A

theorem isUnit_det_iff : IsUnit A.det ↔ (A.map value).det ≠ 0 := by
  rw [isUnit_iff, value_det]

theorem isUnit_matrix_iff : IsUnit A ↔ (A.map value).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det A).trans (isUnit_det_iff A)

private theorem map_matrixInv
    {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) [IsLocalHom φ] (A : Matrix r r R) :
    A⁻¹.map φ = (A.map φ)⁻¹ := by
  by_cases h : IsUnit A.det
  · symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A h, Matrix.map_one _ (map_zero _) (map_one _)]
  · have h' : ¬IsUnit (A.map φ).det := by
      rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, isUnit_map_iff]
    rw [Matrix.nonsing_inv_apply_not_isUnit A h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      Matrix.map_zero _ (map_zero _)]

@[simp] theorem value_matrixInv : A⁻¹.map value = (A.map value)⁻¹ :=
  map_matrixInv _ _

theorem substJet_det [Fintype κ] (X : κ → Jet ι) (B : Matrix r r (Jet κ)) :
    substJet X B.det = (B.map (substJet X)).det :=
  (substJet X).map_det B

theorem substJet_matrixInv [Fintype κ] (X : κ → Jet ι) (B : Matrix r r (Jet κ)) :
    B⁻¹.map (substJet X) = (B.map (substJet X))⁻¹ :=
  map_matrixInv _ _

end Square

@[simp] theorem value_matrixSubst [Fintype κ] (X : κ → Jet ι) (B : Matrix r s (Jet κ)) :
    (B.map (substJet X)).map value = B.map value :=
  Matrix.ext fun _ _ => value_substJet ..

theorem D_matrixSubst [Fintype κ] (i : ι) (X : κ → Jet ι) (B : Matrix r s (Jet κ)) :
    (B.map (substJet X)).map (D i) = ∑ j, D i (X j) • (B.map (D j)).map (substJet X) := by
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, D_substJet, mul_comm]

/-! ## Jacobian -/

/-- Matrix of first formal partial derivatives (one row per component). -/
def jacobian (X : κ → Jet ι) : Matrix κ ι (Jet ι) :=
  Matrix.of fun j i => D i (X j)

theorem jacobian_apply (X : κ → Jet ι) (j : κ) (i : ι) :
    jacobian X j i = D i (X j) := rfl

@[simp] theorem jacobian_coord [DecidableEq ι] (x : ι → ℝ) :
    jacobian (coord x) = 1 :=
  Matrix.ext fun j i => by simp only [jacobian_apply, D_coord, Matrix.one_apply, eq_comm]

theorem jacobian_substJet [Fintype κ] (X : κ → Jet ι) (Y : σ → Jet κ) :
    jacobian (fun j => substJet X (Y j)) = (jacobian Y).map (substJet X) * jacobian X :=
  Matrix.ext fun _ _ => D_substJet ..

theorem D_jacobian_symm (X : κ → Jet ι) (j : κ) (i k : ι) :
    D i (jacobian X j k) = D k (jacobian X j i) :=
  D_comm ..

/-! ## Equality through a given order -/

theorem eqThrough_prod {f g : r → Jet ι} {s : Finset r} {n : ℕ}
    (h : ∀ a ∈ s, EqThrough n (f a) (g a)) :
    EqThrough n (∏ a ∈ s, f a) (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .refl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Componentwise `EqThrough`. -/
def EqMatrixThrough (n : ℕ) (A B : Matrix r s (Jet ι)) : Prop :=
  ∀ a b, EqThrough n (A a b) (B a b)

namespace EqMatrixThrough

variable {A A' B B' : Matrix r s (Jet ι)} {n : ℕ}

theorem refl : EqMatrixThrough n A A := fun _ _ => .refl

theorem symm (h : EqMatrixThrough n A B) : EqMatrixThrough n B A :=
  fun a b => (h a b).symm

theorem trans (h : EqMatrixThrough n A B) (h' : EqMatrixThrough n B A') :
    EqMatrixThrough n A A' :=
  fun a b => (h a b).trans (h' a b)

theorem mono {k : ℕ} (h : EqMatrixThrough n A B) (hk : k ≤ n) :
    EqMatrixThrough k A B :=
  fun a b => (h a b).mono hk

theorem lower (h : EqMatrixThrough (n + 1) A B) :
    EqMatrixThrough n A B :=
  h.mono (Nat.le_succ n)

theorem value_eq (h : EqMatrixThrough n A B) :
    A.map value = B.map value :=
  Matrix.ext fun a b => (h a b).value_eq

theorem D (h : EqMatrixThrough (n + 1) A B) (i : ι) :
    EqMatrixThrough n (A.map (D i)) (B.map (D i)) :=
  fun a b => (h a b).D i

theorem add (h : EqMatrixThrough n A A') (g : EqMatrixThrough n B B') :
    EqMatrixThrough n (A + B) (A' + B') :=
  fun a b => (h a b).add (g a b)

theorem neg (h : EqMatrixThrough n A A') :
    EqMatrixThrough n (-A) (-A') :=
  fun a b => (h a b).neg

theorem sub (h : EqMatrixThrough n A A') (g : EqMatrixThrough n B B') :
    EqMatrixThrough n (A - B) (A' - B') :=
  fun a b => (h a b).sub (g a b)

theorem smul {f f' : Jet ι} (hf : EqThrough n f f') (h : EqMatrixThrough n A A') :
    EqMatrixThrough n (f • A) (f' • A') :=
  fun a b => hf.mul (h a b)

theorem transpose (h : EqMatrixThrough n A B) : EqMatrixThrough n Aᵀ Bᵀ :=
  fun a b => h b a

theorem mul [Fintype s] {C C' : Matrix s t (Jet ι)}
    (h : EqMatrixThrough n A A') (g : EqMatrixThrough n C C') :
    EqMatrixThrough n (A * C) (A' * C') :=
  fun a c => eqThrough_sum fun b _ => (h a b).mul (g b c)

theorem jacobian {X Y : κ → Jet ι}
    (h : ∀ j, EqThrough (n + 1) (X j) (Y j)) :
    EqMatrixThrough n (jacobian X) (jacobian Y) :=
  fun j i => (h j).D i

theorem substJet [Fintype κ] {A B : Matrix r s (Jet κ)} {X Y : κ → Jet ι}
    (h : EqMatrixThrough n A B) (g : ∀ j, EqThrough n (X j) (Y j)) :
    EqMatrixThrough n (A.map (substJet X)) (B.map (substJet Y)) :=
  fun a b => (h a b).substJet g

variable {P Q : Matrix r r (Jet ι)} [Fintype r]

theorem trace (h : EqMatrixThrough n P Q) : EqThrough n P.trace Q.trace :=
  eqThrough_sum fun a _ => h a a

variable [DecidableEq r]

theorem det (h : EqMatrixThrough n P Q) : EqThrough n P.det Q.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact eqThrough_sum fun _ _ => .mul .refl (eqThrough_prod fun _ _ => h _ _)

theorem adjugate (h : EqMatrixThrough n P Q) : EqMatrixThrough n P.adjugate Q.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  apply det
  intro a b
  rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
  split
  · exact .refl
  · exact h a b

theorem inv (h : EqMatrixThrough n P Q) : EqMatrixThrough n P⁻¹ Q⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def]
  exact .smul h.det.inverse h.adjugate

end EqMatrixThrough

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet
