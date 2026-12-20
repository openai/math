module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Prelude

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Drift.Movie
open ScaleSeq Igneous Disk Curve
set_option synthInstance.maxSize 4096
variable {V : Disk scl} {T : Type} [AddCommGroup T]
variable (q : Movie V T) (k : ℕˢ) (hk : k < kTop)
include hk

abbrev cue (k) := slot (k+1) + kTop
theorem cue_add : cue k + repeats = slot k := by
  unfold cue slot stride; rw [add_assoc]; cash

omit hk in
theorem mod_repeats : scl.Mod repeats := by trop [bounds]

theorem e_post (r) : q.e (slot k) r ≤ q.e (cue k) r := by
  rw [← cue_add _ hk]
  simpa only [add_zero] using Legal.descend (f := fun j => q.e (cue k + j) r)
    (by legal) mod_repeats (fun j h => by
      rw [← add_assoc]; exact (q.epilogue k hk _ h).e_nonincrease _)

theorem cleaner_post {i} (h : i ≤ repeats) :
    q.step (slot k) k ≤ q.step (cue k + i) k := by
  rw [← cue_add _ hk]
  refine slides h mod_repeats (fun j => q.step (cue k + j) k) (by legal) ?_
  intro j _ hj; rw [← add_assoc,q.step_eq _ _ hk.le,q.step_eq _ _ hk.le]
  exact (q.epilogue k hk j hj).cleaner

private theorem coins (j : ℕˢ) (hj : j < repeats) (w : scl.R) :
    let a := cue k + j
    q.e a k - q.e (a+1) k ≥
      w * q.nudge a (a+1) + 2*R⁻¹*(q.step (slot k) k - (1+4*R⁻¹)*w^2/16) := by
  intro a
  have p := q.epilogue k hk j hj
  have m := p.drop
  rw [← q.step_eq _ _ hk.le] at m
  change _ ≤ q.e a k - q.e (a+1) k at m
  rw [nudge,p.movement]
  let v := (q.frame a).miss (q.tap k)
  have h : w * v ≤ 2*(1-2*R⁻¹)*v^2 + (1+4*R⁻¹)*w^2/8 := by
    -- Add the nonnegative combinations of (4v-w)^2
    -- and (v-w/2)^2 (latter paying 4R⁻¹ weight).
    have g : 0 ≤ (1-4*R⁻¹)*(4*v-w)^2 := mul_nonneg (by cash) (sq_nonneg _)
    have f : 0 ≤ R⁻¹ * (v-w/2)^2 := mul_nonneg (by cash) (sq_nonneg _)
    linear_combination g/8 + 4*f
  cash only [m,h,q.cleaner_post k hk hj.le]

theorem collect (w : scl.R) (p : 0 ≤ w) :
    w * q.nudge (cue k) (slot k) +
      2*R^9*(q.step (slot k) k - (1+4*R⁻¹)*w^2/16) ≤
      q.e (cue k) k - q.e (slot k) k := by
  let price := q.step (slot k) k - (1+4*R⁻¹)*w^2/16
  let i := cue k
  have h := pay mod_repeats
    (fun j => q.e (i+j) k + w*q.nudge i (i+j)) (by legal) (2*R⁻¹*price)
    (fun j hj => by
      rw [← add_assoc]
      have u := q.coins k hk j hj w
      change q.e (i+j) k - q.e (i+j+1) k ≥
        w*q.nudge (i+j) (i+j+1) + 2*R⁻¹*price at u
      cash -zeta only [u,p,q.nudge_triangle i (i+j) (i+j+1)])
  rw [add_zero,nudge_self,show i + repeats = slot k from cue_add _ hk,
    repeats_res, ← mul_assoc,show R^10 * (2 * R⁻¹) = 2*R^9 by cash (expand:=12)] at h
  cash only [h]

theorem refine {s : scl.R} (sp : 0 ≤ s)
    (budget : q.bag (slot (k+1)) (k+1) ≤ s^2) :
    16 * q.bag (slot k) k ≤ (1+100*R⁻¹)*s^2 := by
  let a := slot (k+1)
  let b := cue k
  let c := slot k
  have fine : q.energy b 0 ≤ q.e a (k+1)/4*shrinkBy k^2 := by
    have f := q.fine k hk
    change _ ≤ q.e a (k+1)*_ at f
    rw [← shrink_step k hk.le]
    convert f using 1; ring

  let d := q.e a (k+1) / 4 - q.e c k
  have g : q.gap c k ≤ d := by
    have f : q.energy c 0 ≤ q.energy b 0 :=
      mul_le_mul_of_nonneg_right (q.e_post k hk 0) (sq_nonneg _)
    have h := f.trans fine
    rw [q.gap_eq c k] at h
    unfold d
    exact le_sub_left_of_add_le ((mul_le_mul_iff_left₀ (pow_pos (shrink_pos _) 2)).mp h)
  have r : q.e b k - q.e c k ≤ d :=
    sub_le_sub_right ((mul_le_mul_iff_left₀ (pow_pos (shrink_pos _) 2)).mp
      ((q.energy_anti b (by cash : 0 ≤ k) hk.le).trans fine)) _

  have sl : d ≤ s * q.nudge b c + 2 * R^7 * s^2 := by
    have sl := q.slope a c _ (show k+1 ≤ kTop by cash) sp
      ((q.bag_step ..).trans budget)
    have cmp : 0 ≤ q.e c k - q.e c (k+1) / 4 := q.step_nn c k hk.le
    have u : s * q.nudge a c ≤ s * q.nudge b c + s^2 * R^7 := by
      cash only [sp,q.nudge_triangle a b c,q.small_prelude k hk s sp budget]
    have e : 1/2 ≤ R^7 := by rtrop [bounds]
    linear_combination sl /4 + cmp + u + s^2 * e

  have accel : 16*q.step c k ≤ (1+100*R⁻¹)*s^2 := by
    have cst : 16*R^7 ≤ 96 * R⁻¹ * R^9 := by rtrop [bounds]
    apply le_of_mul_le_mul_left _ (by cash : 0 < R^9)
    linear_combination 8 * sl + 8 * ((q.collect k hk s sp).trans r) + s^2 * cst
  have load : d ≤ R^11*s^2 := by
    have cst : 4*R^7 + R^9*(1+4*R⁻¹)/2 ≤ R^11 := by rtrop [bounds]
    have : 0 < R := by cash
    linear_combination 2 * sl + ((q.collect k hk (2*s) (by cash)).trans r) +
      s^2 * cst + 2 * R^9 * (q.step_nn c k hk.le)
  rw [Movie.bag]
  cash (expand:=16) only [accel,g.trans load]

end Drift.Movie
end OAI.NumberTheory.RankCircuits.Ramp
