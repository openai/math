module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant of a cyclic shift

We compute the characteristic polynomial of a cyclic shift with
arbitrary endomorphism across the last step. Used for Frobenius on
inertia invariants of induced representations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cyclic


variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

lemma det_one_sub_comp [FiniteDimensional k V] [FiniteDimensional k W]
    (f : W →ₗ[k] V) (g : V →ₗ[k] W) :
    (1 - f ∘ₗ g).det = (1 - g ∘ₗ f).det := by
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_sub, map_sub,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c, Matrix.det_one_sub_mul_comm]

/-- Shift on n+1 slots, with return map A. -/
def shift (n : ℕ) (A : Module.End k V) : Module.End k (Fin (n+1) → V) :=
  LinearMap.pi (Fin.lastCases (A ∘ₗ LinearMap.proj 0) (fun i => LinearMap.proj i.succ))

variable (n : ℕ) (A : Module.End k V)

@[simp]
theorem shift_castSucc (x : Fin (n+1) → V) (i : Fin n) :
    shift n A x i.castSucc = x i.succ := by simp [shift]

@[simp]
theorem shift_last (x : Fin (n+1) → V) :
    shift n A x (Fin.last n) = A (x 0) := by simp [shift]

private lemma nilpotent_shift_zero : IsNilpotent (shift n (0 : Module.End k V)) := by
  have h (x : Fin (n+1) → V) (m : ℕ) (i : Fin (n+1)) (hi : n < i.val + m) :
      (shift n (0 : Module.End k V)^m) x i = 0 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      cases i using Fin.lastCases with
      | last => simp
      | cast i => rw [shift_castSucc, ih _ (by simp at hi ⊢; omega)]
  exact ⟨n+1, LinearMap.ext fun x => funext fun i => h x _ i (by omega)⟩

variable [FiniteDimensional k V]

/-- Characteristic polynomial of shift is obtained from return map
characteristic polynomial by substituting X^(n+1). -/
theorem charpoly_shift [Infinite k] :
    (shift n A).charpoly = A.charpoly.expand k (n+1) := by
  rw [Polynomial.expand_eq_comp_X_pow]
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0) |>.mono ?_)
  rintro z ⟨_, hz⟩
  change z ≠ 0 at hz
  change _ = _
  let row : (Fin (n+1) → V) →ₗ[k] V := LinearMap.proj 0
  let col : V →ₗ[k] (Fin (n+1) → V) := LinearMap.pi
    (fun i => (z^i.val * (z^(n+1))⁻¹) • A)
  have e : algebraMap k _ z - shift n A =
      (algebraMap k _ z - shift n 0) * (1 - col ∘ₗ row) := by
    rw [mul_sub, mul_one, sub_mul (algebraMap k _ z)]
    refine LinearMap.ext fun x => funext fun i => ?_
    cases i using Fin.lastCases <;>
      simp [col, row, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_assoc,
        pow_succ', hz]
  have f : z^(n+1) • (1 - row ∘ₗ col) = algebraMap k _ (z^(n+1)) - A := by
    ext
    simp [col, row, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hz]
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, LinearMap.eval_charpoly,
    LinearMap.eval_charpoly, e, ← f, LinearMap.det_smul, map_mul, det_one_sub_comp,
    ← LinearMap.eval_charpoly, (LinearMap.isNilpotent_iff_charpoly _).mp (nilpotent_shift_zero n),
    Polynomial.eval_pow, Polynomial.eval_X, Module.finrank_pi_fintype]
  simp [pow_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cyclic
