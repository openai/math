module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.ArrayIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportArray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure

/-!
# Tape validity and fullness under array amplification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Packet
open scoped Ac

namespace TapeMap.ArrayIso

variable {R : Arith} (k : Mat)

theorem rank (A : R.Bundle) :
    (A.array k).rank = Fintype.card (Idx k) * A.rank := by
  have h := A.arrayRank.top_mat k
  change (len R.G).sb (⊤ : (A.array k).Cut) =
    Fintype.card (Idx k) • (len R.G).sb (⊤ : A.Cut) at h
  rw [Length.sb_top, Length.sb_top, nsmul_eq_mul] at h
  exact h

variable (R)

theorem unit_rank : (R.unit.array k).rank = Fintype.card (Idx k) := by
  have h : R.unit.rank = 1 := R.rank_unit
  rw [rank, h, mul_one]

theorem pos [Nonempty (Idx k)] : 0 < (R.unit.array k).rank := by
  rw [unit_rank]
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem neutral : (R.unit.array k).Neutral :=
  R.neutral_unit.array k

variable {R} (A B : R.Bundle)

theorem carries (f : Mor A.obj B.obj) :
    (R.unit.array k).tensorLeft.c.Carries (ampIso k A) (ampIso k B)
      f (A.objArrayHom B f k) := by
  erw [Bundle.objArrayHom, Mat.liftStrict_eq_lift]
  exact carries_amp A.objArrays B.objArrays k f

theorem loc (v : R.Place) (a b : ℝ)
    (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)) :
    (R.unit.array k).tensorLeft.c.Carries
      ((Reduct.amplify (R.unit.array k) v).cmp a b (ampIso k A))
      ((Reduct.amplify (R.unit.array k) v).cmp a b (ampIso k B))
      f (v.arrayHom a b A B f k) := by
  erw [Place.arrayHom, Mat.liftStrict_eq_lift, cmp_ampIso, cmp_ampIso]
  exact carries_amp (v.redArrays a b A) (v.redArrays a b B) k f

end TapeMap.ArrayIso

open TapeMap TapeMap.ArrayIso

variable {R : Arith} {P : PrimePlaces R} {L} {t : Tape P L}
variable (k : Mat) [Nonempty (Idx k)]

def TapeMap.Change.array (t : Tape P L) :
    Change (R.unit.array k).tensorLeft (R.unit.array k).rank t (t.array k) where
  scales := Bundle.dilates_tensorLeft _ (neutral R k) (pos R k)
  uses := rfl
  mult := by rw [unit_rank, Tape.array_mult]
  i _ := ampIso k _
  j _ _ := ampIso k _
  ev := carries k _ _ _
  res := carries k _ _ _
  radT := carries k _ _ _
  radS := carries k _ _ _
  red _ := Reduct.amplify _ _
  cross := by intros; exact loc k _ _ _ _ _ _

theorem Tape.Valid.array (ht : t.Valid) : (t.array k).Valid := by
  refine ⟨((Change.array k t).laws_iff ?_).mpr ht.toLaws, ht.places⟩
  intro B hB
  exact (hB.array k).of_iso (ampIso k B)

theorem Tape.Full.array (ht : t.Full) : (t.array k).Full :=
  (Change.array k t).full_iff.mpr ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections
