module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generic length and degree basics

Use `len R.G` (rather than `R.rank`) from here on if convenient; this is
definitionally equal, but not at instances transparency — use
`R.rank_eq_len` to rewrite.

No simp conversion `len` ↔ `rank`; simp lemmas supported on both sides.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable (R : Arith) {X Y Z : R.C} {P Q : R.G}

theorem isoshort {C : Ac} [Abel C] {A B : C} (e : IsoA A B) :
    ShortExactA e.hom (0 : Mor B 0) where
  monic := e.hom_monic
  exact y := ⟨fun _ => e.hom_epic y, fun _ => by simp⟩
  epic _ := ⟨0, Subsingleton.elim ..⟩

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

@[simp] theorem deg_zero : R.deg 0 = 0 := by
  simpa using (R.deg_exact (isoshort (IsoA.refl 0))).symm

theorem deg_iso (e : IsoA X Y) : R.deg X = R.deg Y := by
  simpa using (R.deg_exact (isoshort e)).symm

theorem deg_eq_zero_of (h : IsZeroA X) : R.deg X = 0 :=
  (R.deg_iso h.isoZero).trans R.deg_zero

@[simp] theorem deg_bip (X Y : R.C) : R.deg (bip X Y) = R.deg X + R.deg Y :=
  R.deg_exact (bip.short_inl X Y)

@[simp] theorem rank_bip (P Q : R.G) : R.rank (bip P Q) = R.rank P + R.rank Q :=
  R.rank_exact (bip.short_inl P Q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
