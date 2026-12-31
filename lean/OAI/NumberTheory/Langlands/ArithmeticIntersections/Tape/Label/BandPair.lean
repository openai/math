module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Pair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-! Full tiles (the whole band) and grade, in either direction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}

namespace Tile

def all (I : FBand L) : Tile G L where
  band := I
  cell := strip I.lo I.hi
  fits := le_rfl

variable (I : FBand L)

lemma all_forward (s : Stride p) (u : G) :
    (all I).forward s u = all (I.shift s.time) := by
  unfold forward all
  congr 1
  change (strip I.lo I.hi).right (s.step u) = _
  rw [right_strip,s.step_time]
  rfl

lemma load_all : (all I : Tile G L).load p = logPrime p * I.moment := by
  simp only [load,all,strip_layer]
  let B : Box L := ⟨I,1,zero_lt_one⟩
  change logPrime p * (B.profile (G := G)).moment = _
  rw [Box.moment_profile]
  simp [Box.moment,B]

end Tile

def Stride.fromInt (p : Nat.Primes) {j : ℤ} (pos : 0 < j) : Stride p :=
  ⟨j.toNat,by omega⟩

lemma Stride.fromInt_time (p : Nat.Primes) {j : ℤ} (pos : 0 < j) :
    (Stride.fromInt p pos).time = j * logPrime p := by
  simp only [time,fromInt]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Tile G L} {a b d : ℝ}
variable [HaveTapeDepth] {I J : FBand L} {j : ℤ}

lemma band_overlap (pos : 0 < j) (shift : J = I.shift (j * logPrime p))
    (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (long : (a+b) * logPrime p * I.upper ≤ d) :
    rk ((r.band I).rect a d ⊓ (r.band J).rect b d) =
      t.mult * (a*b * logPrime p * I.moment) := by
  have enough : (Tile.all I : Tile G L).H p * (a+b) ≤ d :=
    le_trans (by change logPrime p * I.upper * _ ≤ _; exact le_of_eq (by ring)) long
  have o := (r.pair (Tile.all I) (Stride.fromInt p pos) a0 b0 enough).1
  rw [Tile.all_forward,Stride.fromInt_time,← shift,Tile.load_all] at o
  exact o.trans (by ring)

omit [EvalRank] [HaveTapeDepth] in
private lemma ordered (I : FBand L) (pos : 0 < j) :
    I.upper ≤ (I.shift (j * logPrime p)).upper :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast pos.le) pp.le))

lemma band_intersection (ne : j ≠ 0) (shift : J = I.shift (j * logPrime p))
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) :
    (r.band I).rect a d ⊓ (r.band J).rect b d ≤
      (r.band I).tri (logPrime p * min I.upper J.upper) (a+b) := by
  rcases lt_or_gt_of_ne ne with neg | pos
  · have pos := neg_pos.mpr neg
    have shift' : I = J.shift ((-j : ℤ) * (logPrime p : ℝ)) := by
      rw [shift,Int.cast_neg,neg_mul,← FBand.shift_add,add_neg_cancel,FBand.shift_zero]
    rw [min_eq_right (shift' ▸ ordered J pos),inf_comm,add_comm a]
    have k := r.pair_right (Tile.all J) (Stride.fromInt p pos) b0 a0 d0
    rw [Tile.all_forward,Stride.fromInt_time,← shift'] at k
    exact k
  rw [min_eq_left (shift ▸ ordered I pos)]
  have k := r.pair_left (Tile.all I) (Stride.fromInt p pos) a0 b0 d0
  rw [Tile.all_forward,Stride.fromInt_time,← shift] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
