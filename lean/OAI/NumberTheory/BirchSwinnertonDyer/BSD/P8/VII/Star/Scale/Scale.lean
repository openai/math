module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Disk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
namespace Scale
open Disk
open scoped Real

def turn : ℕ → Disk
  | 0 => point 0 u
  | n+1 => (turn n).rad

def pow (d : Disk) : ℕ → ℕ → Disk
  | 0, _ => unit
  | n+1, j =>
    let r := pow d n (j/2)
    if j%2 = 0 then r*r else r*r*d

def half := point ((u:ℤ)/2) 0

def scale (k : ℕ) := (unit - (pow (turn 6) 8 k).re) * half

theorem pow_spec {d : Disk} {z : ℂ} (e : d.encl z) {n k : ℕ} (h : k < 2^n) :
    (pow d n k).encl (z^k) := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simp at h; omega
    rw [this, pow, pow_zero]
    exact Disk.one
  | succ n ih =>
    rw [pow_succ] at h
    have p := ih (Nat.div_lt_of_lt_mul (by rwa [mul_comm]) : k/2 < 2^n)
    rw [pow]
    split
    · convert p.mul p using 1; rw [← pow_add]; congr 1; omega
    convert (p.mul p).mul e using 1
    rw [← pow_add, ← pow_succ]
    congr 1; omega

theorem turn_spec (n : ℕ) :
    (turn n).encl (Complex.exp ((π/2/2^n:ℝ) * Complex.I)) := by
  induction n with
  | zero =>
    intro _
    simp [Complex.exp_pi_div_two_mul_I, turn, point, val]
    apply Complex.ext <;> simp
  | succ n ih =>
    rw [turn]
    refine ih.rad_of ?_ ?_
    · rw [← Complex.exp_add, pow_succ]
      congr 1
      push_cast
      field_simp
      ring
    · rw [Complex.exp_ofReal_mul_I_re]
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
      · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

def t (k : ℕ) : ℝ := k*(π/256)

theorem scale_spec {k : ℕ} (h : k < 256) :
    (scale k).encl ((Real.sin (t k)^2:ℝ) : ℂ) := by
  have f := (pow_spec (turn_spec 6) (n := 8) h).re
  rw [← Complex.exp_nat_mul, show (k:ℂ)*_ = ((2*t k:ℝ):ℂ)*Complex.I by
    unfold t; push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_two_mul,
    show Real.cos (t k)^2 = 1-Real.sin (t k)^2 by linarith [Real.sin_sq_add_cos_sq (t k)]] at f
  have b : half.encl (1/2) := by
    intro _
    rw [show _ * _ = half.val by apply Complex.ext <;> norm_num [half,point,val,u],
      sub_self, norm_zero]; positivity
  unfold scale
  convert (Disk.one.sub f).mul b using 1
  push_cast; ring

end Scale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
