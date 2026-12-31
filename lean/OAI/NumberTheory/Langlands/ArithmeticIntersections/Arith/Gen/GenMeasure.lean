module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generic length from generic data

Adapted from Arith.Measured.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen

open CategoryTheory.Langlands

variable (R : Gen) {P Q : R.G}

@[simp] theorem rank_zero : R.rank 0 = 0 := by
  simpa using (R.rank_exact (isoshort (IsoA.refl 0))).symm

theorem rank_iso (e : IsoA P Q) : R.rank P = R.rank Q := by
  simpa using (R.rank_exact (isoshort e)).symm

theorem rank_eq_zero : R.rank P = 0 ↔ IsZeroA P :=
  ⟨fun h => by_contra fun hn => (R.rank_pos hn).ne' h, fun h =>
    (R.rank_iso h.isoZero).trans R.rank_zero⟩

theorem rank_nonneg (P : R.G) : 0 ≤ R.rank P :=
  (em _) |>.elim (fun h => (R.rank_eq_zero.mpr h).ge) (fun h => (R.rank_pos h).le)


instance : Measured R.G where
  len := ⟨R.rank, R.rank_zero, fun h => R.rank_exact h, R.rank_nonneg⟩
  faithful _ := R.rank_eq_zero.mp

instance : TensorMeasured R.G where
  tLeft_exact := R.exact_leftG
  tRight_exact X := (R.exact_leftG X).of_iso ⟨tBraid X, fun _ => tBraid_nat ..⟩
  len_tObj := R.rank_tensor
  len_tUnit' := R.rank_unit

theorem rank_eq_len : R.rank = len R.G := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen
