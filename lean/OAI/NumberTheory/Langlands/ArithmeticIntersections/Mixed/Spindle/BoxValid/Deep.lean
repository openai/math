module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.BoxValid.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Kernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Barrier
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Ring

/-!
# Kernel lower bound
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Real

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace BoxValid

variable (h : s.BoxValid P r) (hp : P.Valid)
include h hp

theorem deep (p) (hu : B.mass < u) (le : u ≤ w) : ∃ b ≥ 0,
    r * B.moment * (w-u-B.age * logPrime p) ≤
      (P.place p).kerDeg 0 b (s.step B p u w) := by
  let t := max (w-u-B.age * logPrime p) 0
  have ht : 0 ≤ t := le_max_right ..
  let v := P.place p
  have hv : v.weight = 1 := hp.weight trivial
  let d (x) := t * exp x
  have hd (x) : 0 ≤ d x := mul_nonneg ht (exp_pos _).le
  have hw := hu.trans_le le
  refine ⟨d B.band.hi, hd _, le_trans (mul_le_mul_of_nonneg_left
    (le_max_left _ 0) (mul_pos h.pos B.moment_pos).le) ?_⟩
  have eq : r * B.moment * t = (r * B.age * t) * (exp B.band.hi - exp B.band.lo) := by
    unfold Box.moment FBand.moment FBand.lower FBand.upper
    ring
  rw [eq]
  refine barrier (f := fun x => v.kerDeg 0 (d x) (s.step B p u w))
    (mul_nonneg (mul_pos h.pos B.pos).le ht) B.band.lt.le ?_ ?_
  · rw [Place.kerDeg, h.lower hp p hu le (hd _) (by rw [sub_zero]; exact le_rfl),
      Mor.ker_zero, R.deg_top, v.deg_reduce, Arith.width, sub_zero, max_eq_left (hd _),
      hv, h.rk hw, Box.mass, FBand.len]
    unfold d; exact le_of_eq (by ring)
  · intro x y hx hxy hy
    have dd : d x ≤ d y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy) ht
    rcases hy.eq_or_lt with rfl | hy
    · rw [sub_self, zero_mul, mul_zero]
      exact inc_nonneg v _ (hd x) dd
    let C := B.withBand ⟨y, B.band.hi, hy,
      (sub_le_sub le_rfl (hx.trans hxy)).trans B.band.short⟩
    have hc : C ≤ B := ⟨⟨hx.trans hxy, le_rfl⟩, le_rfl⟩
    refine le_trans ?_ (inc_vanishing v _ (h.up_sat hc hw) (hd x) dd ?_)
    · rw [hv, h.rk (fit hc hw)]
      change _ ≤ 1 * (t * exp y - t * exp x) * (r * (B.age * (B.band.hi - y)))
      exact le_of_eq (by ring)
    · rw [h.up_step p hc hu le, AF.map_seq,
        h.lower hp p (fit hc hu) le (hd y) (by rw [sub_zero]; exact le_rfl), Mor.zero_seq]

end BoxValid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
