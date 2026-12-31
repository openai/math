module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cord
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Cord from split matrix
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale

set_option autoImplicit false

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {B : Type} [Ring B] {J L : Type}

open scoped Kronecker in
theorem map_kronecker (φ : B →+* F.Op F ∅ 0) (M : Matrix J L B)
    (Δ : Type) [DecidableEq Δ] :
    ((1 : Matrix Δ Δ B) ⊗ₖ M).map φ = ml Δ (M.map φ) := by
  ext i j : 1
  simp [Matrix.one_apply, apply_ite φ, ite_mul]

theorem firm_split [Fintype J] [Fintype L] [DecidableEq L]
    (φ : B →+* F.Op F ∅ 0) {M : Matrix J L B}
    (split : ∃ N : Matrix L J B, N * M = 1) :
    Firm (M.map φ) := by
  obtain ⟨N,split⟩ := split
  have comp : mcompPay (N.map φ) (M.map φ) (add_zero _).le = mid F ∅ L := by
    ext i j : 1
    calc
      _ = φ ((N * M) i j) := by
        simp only [mcompPay, mpay_apply, mcomp_apply, Matrix.map_apply, pay_sum, Matrix.mul_apply,
          map_sum, map_mul, Op.mul_eq]
      _ = _ := by
        rw [split, mid_apply, Matrix.one_apply, apply_ite φ, map_one, map_zero]
        rfl
  intro s d i
  refine LeftInverse.injective (g := through (N.map φ)) ?_
  intro x
  unfold through
  rw [← LinearMap.comp_apply, ← mh_mcomp, ← mcut_mcomp]
  suffices through (mcompPay (N.map φ) (M.map φ) (add_zero _).le) x = x by
    rw [through, mcut, mcompPay, mrestrict_mpay, mh_mpay] at this
    exact this
  rw [comp, through, mcut, mrestrict_mid]
  funext j
  have e : F.up s (le_refl d) = (F.slot s d).id := by
    ext z
    exact F.up_self _ _ z
  rw [mh_mid, e, DC.id_H]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
