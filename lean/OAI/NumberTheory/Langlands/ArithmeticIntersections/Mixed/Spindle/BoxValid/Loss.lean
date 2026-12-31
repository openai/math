module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.BoxValid.Deep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Kernel
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# Barrier amplification gives sharpness
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace BoxValid

variable (h : s.BoxValid P r) (hp : P.Valid)
include h hp

private theorem many (p) (hu : B.mass < u) (le : u ≤ w)
    (ht : B.age * logPrime p < u) {b} (hb : 0 ≤ b) (n : ℕ) :
    (P.place p).kerDeg 0 b (s.step B p u (u+n*(w-u))) ≤
      n * (P.place p).kerDeg 0 b (s.step B p u w) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul, add_zero, h.step_id p hu]
    exact le_of_eq ((ker_zero ..).mpr (by rw [AF.map_aid]; exact (Mor.IsIso.aid _).monic))
  | succ n ih =>
    rw [Nat.cast_succ]
    have huv : u ≤ u+n*(w-u) := le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr le))
    have hv : u+n*(w-u) ≤ u+(n+1)*(w-u) := by linarith only [le]
    have hw : w ≤ u+(n+1)*(w-u) := by linarith only [huv]
    rw [← h.step_tr p hu huv hv]
    conv_rhs => rw [add_mul, one_mul]
    obtain ⟨i,hi⟩ := away p
    have sq := h.step_sq (prime i) p hu huv le
      (w := u + (n+1)*(w-u)) (by ring)
    have inc := ker_square _ sq
      (h.away_monic hp hi (hu.trans_le le) hw (ht.trans_le le) hb)
    exact (ker_step ..).trans ((add_le_add inc ih).trans_eq (add_comm ..))

theorem step_sharp (p) (hu : B.mass < u) (le : u ≤ w) (ht : B.age * logPrime p < u) :
    (P.place p).Sharp (s.step B p u w) where
  generic := h.step_gen p hu le
  approx ε he := by
    obtain ⟨d,hd⟩ := h.tail_degree B
    obtain ⟨n,hn⟩ := exists_nat_gt (r * B.moment * (B.age * logPrime p) / ε)
    rw [div_lt_iff₀ he] at hn
    obtain ⟨b,hb,low⟩ := h.deep hp p hu (show u ≤ u+n*(w-u) from
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr le)))
    refine ⟨_, _, hb, ?_⟩
    rw [hd _ hu, hd _ (hu.trans_le le)]
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hn, low.trans (h.many hp p hu le ht hb n)]

theorem tailSharp : s.TailSharp P where
  sharp B p := ((eventually_gt_atTop B.mass).and
    (eventually_gt_atTop (B.age * logPrime p))).mono fun _ hu _ le =>
      h.step_sharp hp p hu.1 le hu.2
  lower B p := (eventually_gt_atTop B.mass).mono fun _ hu _ le => h.lower hp p hu le

end BoxValid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
