module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.ScalarRing
public import Mathlib.Algebra.Field.IsField
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Integral scalar field of an arithmetic category

This is a field of characteristic zero irrespective of additional
coherence assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

/-- Integral scalars. -/
def k (R : Arith) : Type := Mor (tUnit R.C) (tUnit R.C)

variable (R : Arith)

theorem aid_unit_ne_zero : aid (tUnit R.C) ≠ 0 := by
  intro h
  apply not_isZeroA_tUnit (C := R.G)
  rw [IsZeroA, ← R.ηT.mapUnit_aid, h, TFun.mapUnit_zero]

/-- The unit is rationally simple; in particular any nonzero integral
map to a bundle is monic. -/
theorem monic_of_unit {X : R.C} [IsBundle X] {f : Mor (tUnit R.C) X}
    (hf : f ≠ 0) : f.Monic := by
  have hm : (R.η.map f).Monic := by
    let e := R.ηT.unit
    have hm : (e.hom ≫ₐ R.η.map f).Monic := Mor.monic_of_tUnit (by
      intro h
      apply hf
      apply IsBundle.detect
      exact e.hom_epic.cancel.mp (by rw [h, Mor.seq_zero]))
    simpa using e.inv_monic.seq hm
  apply f.exact_ker.monic_iff.mpr
  apply IsBundle.detect
  exact hm.cancel.mp (by rw [← AF.map_seq, Mor.ker_incl_seq, AF.map_zero, Mor.zero_seq])

theorem isIso_of_monic_endo {X : R.C} {f : Mor X X} (h : f.Monic) : f.IsIso := by
  have e : ShortExactA f f.range.proj := ⟨h, f.exact_range, f.range.proj_epic⟩
  have z : IsZeroA f.range.quot := by
    by_contra hn
    have hr : IsZeroA (R.η f.range.quot) := by
      rw [← R.rank_eq_zero]
      simpa using (R.rank_exact (R.exact e)).symm
    apply (R.deg_pos' _ hr hn).ne'
    simpa using (R.deg_exact e).symm
  exact h.isIso (f.exact_range.epic_iff.mpr (z.eq_to _))

theorem isField_unit : IsField (Mor (tUnit R.C) (tUnit R.C)) where
  exists_pair_ne := ⟨_, _, R.aid_unit_ne_zero⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun ha =>
    let ⟨_, _, h⟩ := R.isIso_of_monic_endo (R.monic_of_unit ha)
    ⟨_, h⟩

instance : Field R.k := R.isField_unit.toField

/-- View a scalar as an endomorphism. -/
def kEnd : R.k ≃+* Mor (tUnit R.C) (tUnit R.C) := .refl _


instance : CharZero R.k := by
  have step {m n : ℕ} (h : (m : R.k) = n) (hlt : m < n) : False := by
    have hu : IsUnit ((n-m : ℕ) : R.k) :=
      (Mor.isUnit_iff _).mpr (QLinear.isIso_nsmul_aid (tUnit R.C) (n-m) (Nat.sub_pos_of_lt hlt))
    exact hu.ne_zero (by rw [Nat.cast_sub hlt.le, h, sub_self])
  exact ⟨fun _ _ h => le_antisymm (not_lt.mp (step h.symm)) (not_lt.mp (step h))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
