module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithKoszul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Koszul sequence on a tape
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (ht : t.Valid)
  {p q : Nat.Primes} {w u v z : ℝ}

include ht

theorem range_radT_sup (hp : p ∈ t.uses) (hq : q ∈ t.uses) (ne : p ≠ q)
    (hu : u ≤ z) (hv : v ≤ z) (h : z ≤ u + v) :
    (t.radT p u z).range ⊔ (t.radT q v z).range = ⊤ := by
  have l : 0 ≤ z - v := sub_nonneg.mpr hv
  have s := (ht.twoPrime hp hq ne l (show 0 ≤ v by linarith) (sub_add_cancel z v)).epic.range
  rw [bip.range_desc, ← ht.radT_trans hp l (by linarith) hu] at s
  exact top_unique (s.symm.trans_le (sup_le_sup_right (Mor.range_seq_le ..) _))

theorem radT_koszul (hp : p ∈ t.uses) (hq : q ∈ t.uses) (ne : p ≠ q)
    (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) (e : u - w = z - v) :
    ShortExactA (bip.lift (t.radT p w u) (t.radT q w v))
      (bip.desc (t.radT q u z) (-t.radT p v z)) := by
  have hz : 0 ≤ z := by linarith
  apply R.koszul_of_euler
  · obtain ⟨i,h⟩ := ht.radT_split hp hw hu
    exact .of_seq (by rw [h]; exact (Mor.IsIso.aid _).monic)
  · exact ht.range_radT_sup hq hp ne.symm (by linarith) (by linarith) (by linarith)
  · exact ht.radT_comm hp hq hw hu hv e
  · have r {x} (hx : 0 ≤ x) : R.rk (t.T x).obj = t.mult * x :=
      (R.rank_iso (t.T x).iso).trans (ht.rank hx)
    rw [r (hw.trans hu), r (hw.trans hv), r hw, r hz, ← mul_add, ← mul_add,
      show u + v = w + z by linarith]
  · have d {x} (hx : 0 ≤ x) : R.deg (t.T x).obj = 0 := (ht.neutral hx).deg
    rw [d (hw.trans hu), d (hw.trans hv), d hw, d hz]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
