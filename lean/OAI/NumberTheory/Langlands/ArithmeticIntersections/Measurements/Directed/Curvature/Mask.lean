module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Bin
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-! # Masked gates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

variable {ι J : Type}

@[simp] lemma permMatrix_apply (f : J → J) (x y : J) [DecidableEq J] :
    permMatrix f y x = if y = f x then 1 else 0 := by simp [permMatrix]

lemma permMatrix_comp [Fintype J] (f g : J → J) :
    permMatrix (f ∘ g) = permMatrix f * permMatrix g := by
  classical
  ext
  simp [Matrix.mul_apply]

lemma powers_permMatrix (g : Gate ι) [Finite J] :
    powers (J := J) (permMatrix g) = permMatrix (copies g) := by
  classical
  let := Fintype.ofFinite J
  ext y x
  simp [powers, finprod_eq_prod_of_fintype, Fintype.prod_boole, funext_iff, copies,
    @forall_comm J ι]

variable {d : ι → Type}

lemma involution_iff [Fintype (∀ i, d i)] [DecidableEq (∀ i, d i)] {g : RatGate d} :
    involution g ↔ g * g = 1 := by
  rw [← Matrix.ext_iff]
  simp [involution, Matrix.mul_apply, Matrix.one_apply,
    finsum_eq_sum_of_fintype]
  congr!

lemma involution_permMatrix [Finite ι] {g : Gate ι} (hg : Function.Involutive g) :
    involution (permMatrix g) := by
  classical
  let := Fintype.ofFinite ι
  rw [involution_iff, ← permMatrix_comp]
  ext
  simp [hg _, Matrix.one_apply]

lemma involution.exists_ne_zero [∀ i, Nonempty (d i)] {g : RatGate d}
    (hg : involution g) : ∃ y x, g y x ≠ 0 := by
  by_contra! h
  let x : ∀ i, d i := Classical.arbitrary _
  simpa [h] using hg x x

variable (g : RatGate d)

open Classical in
def switch (M : Finset J) (j : J) : RatGate d :=
  if j ∈ M then g else 1

def masked (M : Finset J) : CellMat d J :=
  Matrix.of fun y x => ∏ᶠ j, switch g M j (fun i => y i j) (fun i => x i j)

variable [Fintype J]

lemma masked_empty [DecidableEq (Reg d J)] :
    masked g (∅ : Finset J) = 1 := by
  classical
  ext y x
  simp [masked, switch, Matrix.one_apply, finprod_eq_prod_of_fintype,
    Fintype.prod_boole, funext_iff, @forall_comm J ι]

lemma masked_univ :
    masked g (Finset.univ : Finset J) = powers g := by
  simp [masked, switch, powers]

open scoped symmDiff in
lemma masked_symmDiff [Fintype (∀ i, d i)] [Fintype (Reg d J)] [DecidableEq J]
    (hg : involution g) (M N : Finset J) :
    masked g (M ∆ N) = masked g M * masked g N := by
  classical
  have h (j : J) : switch g (M ∆ N) j = switch g M j * switch g N j := by
    by_cases hm : j ∈ M <;> by_cases hn : j ∈ N <;>
      simp [switch, Finset.mem_symmDiff, hm, hn, involution_iff.mp hg]
  ext y x
  simp only [masked, Matrix.of_apply, finprod_eq_prod_of_fintype, h, Matrix.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib]
  apply Fintype.sum_equiv ((Equiv.piComm fun (i : ι) (_ : J) => d i).symm)
  intro z
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
