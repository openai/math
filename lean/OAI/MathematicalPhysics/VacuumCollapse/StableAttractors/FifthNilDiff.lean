module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Nil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff
public import Mathlib.Algebra.DualNumber

/-!
# Differential and duality on the squarefree algebra
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section
section

open Finset DualNumber

variable {ι σ R : Type} [CommRing R]

namespace Diff

private def addD (D : Diff ι R) (i : ι) : R →+ R where
  toFun := D i
  map_zero' := by simpa using (D.add i 0 0).symm
  map_add' := D.add i

/-- Coefficientwise differentiation of squarefree list sums. -/
def nil (D : Diff ι R) : Diff ι (Nil σ R) where
  D i x := ⟨fun s => D i (x.coeff s)⟩
  add i a b := by ext s; exact D.add i _ _
  mul i a b := by
    classical
    ext s
    simp only [Nil.coeff_add, Nil.coeff_mul]
    rw [show D i = D.addD i from rfl, map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => D.mul i _ _
  swap i j a := by ext s; exact D.swap i j _

@[simp] lemma nil_coeff (D : Diff ι R) (i : ι) (x : Nil σ R) (s : Finset σ) :
    (D.nil i x).coeff s = D i (x.coeff s) := rfl

end Diff

namespace Nil

/-! ## Dual number swaps -/

set_option backward.isDefEq.respectTransparency.types false in
/-- Commute list variables and a single dual number. -/
def swapDual : Nil σ (DualNumber R) ≃+* DualNumber (Nil σ R) where
  toFun x := ⟨⟨fun s => (x.coeff s).fst⟩, ⟨fun s => (x.coeff s).snd⟩⟩
  invFun x := ⟨fun s => ⟨x.fst.coeff s, x.snd.coeff s⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    classical
    ext <;> simp [coeff_mul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
      sum_add_distrib]

@[simp] lemma swapDual_fst (x : Nil σ R[ε]) (s : Finset σ) :
    (swapDual x).fst.coeff s = (x.coeff s).fst := rfl

@[simp] lemma swapDual_snd (x : Nil σ R[ε]) (s : Finset σ) :
    (swapDual x).snd.coeff s = (x.coeff s).snd := rfl

@[simp] lemma swapDual_symm (x : DualNumber (Nil σ R)) (s : Finset σ) :
    (swapDual.symm x).coeff s = ⟨x.fst.coeff s, x.snd.coeff s⟩ := rfl

open scoped Classical

private lemma insertNone_def (s : Finset σ) :
    insertNone s = insert none (s.map .some) := by ext x; cases x <;> simp

set_option backward.isDefEq.respectTransparency.types false in
/-- Separate the `none` slot as a dual number. -/
def optionDual : Nil (Option σ) R ≃+* Nil σ R[ε] where
  toFun x := ⟨fun s => ⟨x.coeff (s.map .some), x.coeff (insertNone s)⟩⟩
  invFun y := ⟨fun t => if none ∈ t then (y.coeff (eraseNone t)).snd
    else (y.coeff (eraseNone t)).fst⟩
  left_inv _ := by
    ext s
    by_cases h : none ∈ s
    · simp [h, insertNone_eraseNone]
    · simp [h, map_some_eraseNone]
  right_inv _ := by ext <;> simp
  map_add' _ _ := rfl
  map_mul' x y := by
    ext s
    · simp [coeff_mul, TrivSqZeroExt.fst_sum, sum_powerset_map, map_sdiff]
    · simp [coeff_mul, TrivSqZeroExt.snd_sum, sum_add_distrib, insertNone_def,
        sum_powerset_insert, sum_powerset_map, sdiff_insert, insert_sdiff_of_notMem, ← map_sdiff]

@[simp] lemma optionDual_fst (x : Nil (Option σ) R) (s : Finset σ) :
    ((optionDual x).coeff s).fst = x.coeff (s.map .some) := rfl

@[simp] lemma optionDual_snd (x : Nil (Option σ) R) (s : Finset σ) :
    ((optionDual x).coeff s).snd = x.coeff (insertNone s) := rfl

@[simp] lemma optionDual_symm_some (x : Nil σ R[ε]) (s : Finset σ) :
    (optionDual.symm x).coeff (s.map .some) = (x.coeff s).fst := by
  rw [← optionDual_fst, RingEquiv.apply_symm_apply]

@[simp] lemma optionDual_symm_none (x : Nil σ R[ε]) (s : Finset σ) :
    (optionDual.symm x).coeff (insertNone s) = (x.coeff s).snd := by
  rw [← optionDual_snd, RingEquiv.apply_symm_apply]

end Nil
end

/-!
## Optional dual-number shortcuts

All the operations are definitionally unchanged; steer instance synthesis
to go straight to the commutative ring data. This avoids some large instance
searches through the bimodule diamonds, which can otherwise add substantial
overhead in code using dual numbers, particularly as a coefficient ring
for `Nil`.

Open this scope only when working with `DualNumber` over commutative rings
with the canonical operations.
-/

namespace Reckon.DualCache

variable {R : Type} [CommRing R]

@[reducible]
scoped instance (priority := high) : CommRing (DualNumber R) := inferInstance
@[reducible]
scoped instance (priority := high) [Algebra ℚ R] : Algebra ℚ (DualNumber R) := inferInstance
@[reducible]
scoped instance (priority := high) : Mul (DualNumber R) := inferInstance

end Reckon.DualCache

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
