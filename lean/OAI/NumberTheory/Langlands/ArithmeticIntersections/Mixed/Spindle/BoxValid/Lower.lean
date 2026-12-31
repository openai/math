module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Kernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.TailHelpers
import Mathlib.Tactic.Linarith

/-!
# Lower depth from spindle increment
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace BoxValid

variable (h : s.BoxValid P r) (hp : P.Valid)
include h hp

private theorem zero (hw : B.mass < w) (hu : 0 ≤ u) (le : u ≤ w)
    (ht : B.age * logPrime p < w-u) {a b} (ab : a ≤ b)
    (d : b-a ≤ (w-u-B.age * logPrime p) * B.band.lower) :
    (P.reduce p a b).map (s.inTail B w ≫ₐ s.radT p u w) = 0 := by
  have := hp.spec (p := p) trivial
  rw [AF.map_seq, ← Mor.range_le_ker_iff, ← Mor.pull_bot, ← Mor.push_le_iff,
    range_sp (h.sat hw) hp, h.in_range hw, ← sp_bot hp p a b (s.X u)]
  refine le_trans (Mor.push_mono _ (h.increment ht (sub_le_self _ hu) ab d)) ?_
  rw [← radT_ker h.shaft p hu le]
  apply Specialization.Good.push_sp_le'
  rw [Mor.push_le_iff, Mor.pull_bot]

theorem lower (p) (hu : B.mass < u) (le : u ≤ w) :
    (P.place p).VanishesTo (s.step B p u w) (B.lowerDepth p (w-u)) := by
  intro a b ab d
  unfold Box.lowerDepth at d
  rcases lt_or_ge (B.age * logPrime p) (w-u) with ht | ht
  · rw [max_eq_left (sub_nonneg.mpr ht.le)] at d
    rw [← ((h.sat hu).reduce_monic (P.place p) a b).cancel, Mor.zero_seq, ← AF.map_seq,
      h.step_in p hu le]
    exact h.zero hp (hu.trans_le le) (width hu) le ht ab d
  · rw [max_eq_right (sub_nonpos.mpr ht), zero_mul] at d
    exact ((P.place p).reduce_isZero (sub_nonpos.mp d) _).eq_from _

theorem away_monic (hne : q ≠ p) (hu : B.mass < u) (le : u ≤ w)
    (ht : B.age * logPrime p < u) {a b} (ab : a ≤ b) :
    ((P.reduce p a b).map (s.step B q u w)).Monic := by
  apply monic_long _ _ (mul_pos (sub_pos.mpr ht) B.band.lower_pos) _ ab
  intro a b hab hd
  have hw := hu.trans_le le
  have hv := sub_nonneg.mpr le
  have e : w-(w-u) = u := sub_sub_cancel _ _
  have z := h.zero hp hw hv (sub_le_self _ (width hu))
    (show B.age * logPrime p < w-(w-u) from e.symm ▸ ht) hab (by rwa [e])
  have i := radT_twoPrime h.shaft hne (width hu) hv (add_sub_cancel ..)
  have m := ((h.sat hw).reduce_monic (P.place p) a b).seq
    (((P.reduce p a b).map_isIso i).monic)
  rw [← AF.map_seq, bip.lift, Mor.seq_add, ← Mor.seq_assoc, ← h.step_in q hu le,
    ← Mor.seq_assoc (s.inTail B w), AF.map_add, AF.map_seq _ _ bip.inr, z, Mor.zero_seq,
    add_zero, Mor.seq_assoc, AF.map_seq] at m
  exact Mor.Monic.of_seq m

end BoxValid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
