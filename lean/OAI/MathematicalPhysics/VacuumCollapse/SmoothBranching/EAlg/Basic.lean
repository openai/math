module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
public import Mathlib.Data.Sym.Card

/-!
# Packed symmetric tensors

We frequently identify four-by-four symmetric matrices with arrays of length ten.
We use such coordinates also for their dot-product duals; the latter identification costs
a factor of two on the off-diagonal. There is no metric or density dependence in this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Ix := Fin 4
abbrev SymIx := Fin 10

abbrev Vec (R : Type) := Ix → R
abbrev Ten (R : Type) := SymIx → R

/-- Arbitrary enumeration; the choice doesn't matter. -/
opaque symEquiv : Sym2 Ix ≃ SymIx :=
  Fintype.equivFinOfCardEq (by rw [Sym2.card, Fintype.card_fin]; rfl)

def ix (i j : Ix) : SymIx := symEquiv s(i,j)

variable {R : Type}

theorem ix_swap (i j : Ix) : ix i j = ix j i := congrArg symEquiv Sym2.eq_swap

theorem ix_eq {i j a b : Ix} : ix i j = ix a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) :=
  symEquiv.injective.eq_iff.trans Sym2.eq_iff

theorem apply_ix_swap (h : Ten R) (i j : Ix) : h (ix i j) = h (ix j i) :=
  congrArg h (ix_swap i j)

theorem ix_induction {P : SymIx → Prop} (p : SymIx) (h : ∀ i j, P (ix i j)) : P p := by
  obtain ⟨q, rfl⟩ := symEquiv.surjective p
  induction q using Sym2.inductionOn with | _ i j => exact h i j

theorem ten_ext {h k : Ten R} (he : ∀ i j, h (ix i j) = k (ix i j)) : h = k := by
  funext p
  induction p using ix_induction with | _ i j => exact he i j

def pack (f : Ix → Ix → R) (hs : ∀ i j, f i j = f j i) : Ten R :=
  fun p => Sym2.lift ⟨f, hs⟩ (symEquiv.symm p)

theorem pack_ix {f : Ix → Ix → R} (hs : ∀ i j, f i j = f j i) (i j : Ix) :
    pack f hs (ix i j) = f i j := by
  unfold pack ix
  rw [Equiv.symm_apply_apply]
  rfl

/-! ## Real coordinates -/

local notation "M" => Mat 4 4

def mat : Ten ℝ →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => of fun i j => h (ix i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem mat_apply (h : Ten ℝ) (i j : Ix) :
    mat h i j = h (ix i j) := rfl

theorem isSymm_mat (h : Ten ℝ) : (mat h).IsSymm :=
  Matrix.ext fun i j => apply_ix_swap h j i

def ten : M →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => pack (fun i j => symmMat A i j) fun i j => (isSymm_symmMat A).apply j i
      map_add' := by
        intro A B
        apply ten_ext
        intro i j
        rw [Pi.add_apply, pack_ix, pack_ix, pack_ix, map_add]
        rfl
      map_smul' := by
        intro c A
        apply ten_ext
        intro i j
        rw [Pi.smul_apply, pack_ix, pack_ix, map_smul]
        rfl }

theorem ten_ix (A : M) (i j : Ix) :
    ten A (ix i j) = 2⁻¹ * (A i j + A j i) :=
  pack_ix (f := fun a b => symmMat A a b) _ i j

theorem mat_ten (A : M) : mat (ten A) = symmMat A := Matrix.ext (ten_ix A)

theorem mat_ten_of_isSymm {A : M} (h : A.IsSymm) : mat (ten A) = A :=
  (mat_ten A).trans (symmMat_of_isSymm h)

theorem mat_injective : Function.Injective mat :=
  fun _ _ e => ten_ext (Matrix.ext_iff.mpr e)

theorem ten_mat (h : Ten ℝ) : ten (mat h) = h :=
  mat_injective (mat_ten_of_isSymm (isSymm_mat h))

/-- Dual coordinates: symmetric matrix, halving off-diagonal entries. -/
def dualMat : Ten ℝ →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => of fun i j => (if i = j then 1 else 2⁻¹) * h (ix i j)
      map_add' := fun _ _ => Matrix.ext fun _ _ => mul_add ..
      map_smul' := fun _ _ => Matrix.ext fun _ _ => mul_left_comm .. }

theorem dualMat_apply (h : Ten ℝ) (i j : Ix) :
    dualMat h i j = (if i = j then 1 else 2⁻¹) * h (ix i j) := rfl

theorem isSymm_dualMat (h : Ten ℝ) : (dualMat h).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [transpose_apply, dualMat_apply, dualMat_apply, ix_swap]
  simp only [eq_comm (a := j)]

theorem dualMat_injective : Function.Injective dualMat := by
  intro h k e
  apply ten_ext
  intro i j
  have he := Matrix.ext_iff.mpr e i j
  rw [dualMat_apply, dualMat_apply] at he
  apply mul_left_cancel₀ _ he
  split
  · exact one_ne_zero
  · exact inv_ne_zero two_ne_zero

/-- Coordinates by duality to `mat`. -/
def dualTen : M →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A p => ∑ i, ∑ j, if ix i j = p then A i j else 0
      map_add' := by
        intro A B
        funext p
        simp only [Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        split
        · rfl
        · exact (zero_add _).symm
      map_smul' := by
        intro c A
        funext p
        simp only [Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum, smul_ite, smul_zero,
          RingHom.id_apply] }

theorem dualTen_apply (A : M) (p : SymIx) :
    dualTen A p = ∑ i, ∑ j, if ix i j = p then A i j else 0 := rfl

theorem dualTen_dot (A : M) (h : Ten ℝ) :
    dualTen A ⬝ᵥ h = ∑ i, ∑ j, A i j * h (ix i j) := by
  simp only [dotProduct, dualTen_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem dualTen_ix (A : M) (i j : Ix) :
    dualTen A (ix i j) = if i = j then A i j else A i j + A j i := by
  rw [dualTen_apply]
  split
  next e =>
    subst j
    have e (a b : Ix) : ix a b = ix i i ↔ b = i ∧ a = i := by
      rw [ix_eq, or_self, and_comm]
    simp [e, ite_and]
  next e =>
    have he (a b : Ix) :
        (if ix a b = ix i j then A a b else 0) =
        (if b = j then (if a = i then A a b else 0) else 0) +
        (if b = i then (if a = j then A a b else 0) else 0) := by
      by_cases h : b = j
      · subst b
        simp [ix_eq, Ne.symm e]
      · by_cases h' : b = i
        · subst b
          simp [ix_eq, e]
        simp [ix_eq, h, h']
    simp [he, Finset.sum_add_distrib]

theorem dualMat_dualTen (A : M) : dualMat (dualTen A) = symmMat A := by
  apply Matrix.ext
  intro i j
  rw [dualMat_apply, dualTen_ix]
  change _ = 2⁻¹ * (A i j + A j i)
  split
  next e =>
    subst j
    rw [← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero]
  · rfl

theorem dualMat_dualTen_of_isSymm {A : M} (h : A.IsSymm) : dualMat (dualTen A) = A :=
  (dualMat_dualTen A).trans (symmMat_of_isSymm h)

theorem dualTen_dualMat (h : Ten ℝ) : dualTen (dualMat h) = h :=
  dualMat_injective (dualMat_dualTen_of_isSymm (isSymm_dualMat h))

theorem dot_eq_sum (h k : Ten ℝ) :
    h ⬝ᵥ k = ∑ i, ∑ j, dualMat h i j * k (ix i j) := by
  rw [← dualTen_dot, dualTen_dualMat]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg
