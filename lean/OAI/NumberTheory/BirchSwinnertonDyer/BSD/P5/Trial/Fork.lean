module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Inner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Outer recursion and forks

A fork handles an outer step up to a recursive call. One part of the
goal it handles directly, the other it reduces (including cutoff drop)
by a short-data map, with a compatible long-data map. Both parts can
have errors.

* `Desk.HasFork`
* `Desk.Stock.splice`: how to apply a fork given the solution one step on
* `Desk.Stock`: inputs to a run of the outer algorithm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open Preadditive

namespace Desk
variable {C : Type*} [Category* C] [Preadditive C] [Price C] {K : Kit C}

/-- Ingredients to fork at `s` (at width `s.a`), with inner weight `m`,
spending up to `w` work for the direct part. -/
def HasFork (D : Desk K) (P : Motor) (s : Step) (b : K.Bg) (p t z : ℝ)
    (m : ℕ) (w η : ℝ) : Prop :=
  ∃ t', z ≤ t' ∧
    ∃ S : K.L D.x p t ⟶ K.L D.x (p - P.h s) (t - P.h s),
    ∃ S' : K.L D.x p t' ⟶ K.L D.x (p - P.h s) z,
      D.Ticket S 1 ∧
      K.crop D.x p t' p t ≫ S =
        S' ≫ K.crop D.x (p - P.h s) z (p - P.h s) (t - P.h s) ∧
      K.Error D.N S' (K.V D.x b s.a p t') (K.V D.x b s.next (p - P.h s) z) η ∧
      D.Can (K.crop D.x p t' p t) (K.V D.x b s.a p t')
        ((m * P.d s.k) • K.crop D.x p t' (p - P.h s) z - m • S')
        (K.V D.x b s.a (p - P.h s) z) w η

/-- Parameters for the bridge regime. `B` ratio for pulse,
`lo` and `hi` range of outer cutoffs, `L` bounds step counts plus 1,
`m` is inner weight, `η` bounds each part of fork error. -/
structure Bounds where
  B : ℝ
  lo : ℝ
  hi : ℝ
  L : ℝ
  m : ℕ
  η : ℝ
  length : 1 ≤ L
  nonneg : 0 ≤ η

/-- Fork request conditions. -/
structure Request (D : Desk K) (P : Motor) (J : Bounds)
    (s : Step) (b : K.Bg) (p t z : ℝ) : Prop where
  lo : J.lo ≤ s.a
  hi : s.a ≤ J.hi
  width : K.mass b - p = s.a
  beta : K.mass b + P.β * s.a ≤ t
  shift : K.mass b + s.a ≤ t - P.h s
  le : t ≤ z
  fits : P.Fits (D.v / 4) s
  bg : K.size b ≤ exp (D.v / 4)
  left : |p| ≤ exp (D.v / 4)
  right : |z| ≤ exp (D.v / 4)

/-- Stocked to run the outer loop. -/
structure Stock (D : Desk K) (P : Motor) (J : Bounds) : Prop extends D.Basics J.B where
  weight : J.m ≤ exp (J.L * D.v)
  fork {s b p t z} : D.Request P J s b p t z →
    D.HasFork P s b p t z J.m (20 * J.L) J.η

variable {D : Desk K} {P : Motor} {J : Bounds}
  {s : Step} {b : K.Bg} {p t z p₀ c : ℝ}

namespace Stock
variable (h : D.Stock P J)
include h

/-- Deliver the weighted goal to a containing band (and higher cutoff),
given a solution for the next state. `e` will typically be the product
of all future `d`'s. -/
theorem splice
    (req : D.Request P J s b p t z)
    (left : p₀ ≤ p - P.h s) (hp₀ : |p₀| ≤ exp D.v) (hc : s.a ≤ c)
    {e : ℕ} (he : e ≤ exp (J.L * D.v))
    {w ε : ℝ}
    (next : D.Can
      (K.crop D.x (p - P.h s) z (p - P.h s) (t - P.h s))
      (K.V D.x b s.next (p - P.h s) z)
      ((J.m * e) • K.crop D.x (p - P.h s) z p₀ z) (K.V D.x b c p₀ z) w ε) :
    D.Can (K.crop D.x p z p t) (K.V D.x b s.a p z)
      ((J.m * (e * P.d s.k)) • K.crop D.x p z p₀ z) (K.V D.x b c p₀ z)
      (max w (21 * J.L) + 2) (ε + 2 * J.η) := by
  obtain ⟨t', hz', S, S', cost, square, err, direct⟩ := h.fork req
  have ha := req.fits.pos
  have hshift := P.h_pos ha
  have hp : p ≤ K.mass b := by linarith only [req.width, ha]
  have hq : p - P.h s ≤ K.mass b := by linarith only [hp, hshift]
  have hz : K.mass b ≤ z := by linarith only [req.shift, req.le, ha, hshift]
  have qz := hq.trans hz
  have z_ok := req.right.trans (exp_le_exp.mpr (show D.v / 4 ≤ D.v by linarith only [D.large]))
  have q_ok := both_bound hp₀ z_ok left qz

  -- The fork parts land in the shifted band. Pad and scale.
  have pad := (D.laws.tail_sends D.x ha left hq qz).mono_right
    (D.laws.cutoff D.x ha hc (left.trans hq) (left.trans qz))
  have part := (direct.post (h.crop q_ok z_ok hp₀ z_ok) pad).nsmul
    (zero_le_one.trans J.length) he
  have both := part.add (next.pre_error cost square err)

  -- They add to the desired goal on the longer input.
  refine Can.of_longer ?_ (D.laws.shorten D.x ha hp hz' (hp.trans hz))
  rw [K.shorten_shorten D.x req.le]
  refine (both.congr_goal ?_).mono ?_ ?_
  · let T := K.crop D.x (p - P.h s) z p₀ z
    have pad_eq : K.crop D.x p t' (p - P.h s) z ≫ T =
        K.crop D.x p t' p z ≫ K.crop D.x p z p₀ z := by
      trans K.crop D.x p t' p₀ z
      · exact (K.band D.x).crop_comp fun _ hx =>
          ⟨(sub_le_self _ hshift.le).trans hx.1.1, hx.2.2⟩
      · exact ((K.band D.x).crop_comp fun _ hx => ⟨hx.1.1, hx.2.2⟩).symm
    rw [sub_comp, nsmul_comp, nsmul_comp, comp_nsmul, comp_nsmul, pad_eq, smul_sub,
      ← mul_smul, ← mul_smul, mul_left_comm e J.m, mul_comm e J.m, sub_add_cancel]
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [le_max_right w (21 * J.L)])
      (by linarith only [le_max_left w (21 * J.L)])
  · linarith

end Stock
end Desk

variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

theorem Kit.Zone.mono {v v' B a p z : ℝ} {b : K.Bg}
    (h : K.Zone v B b a p z) (hv : v ≤ v') :
    K.Zone v' B b a p z :=
  { h with toFits := h.toFits.mono hv }

namespace Desk

theorem quarter (D : Desk K) : D.v / 4 ≤ D.v := by linarith [D.large]

/-- Reserves for the remaining steps of the outer recursion.
`c` and `p₀` are cutoff and band start for the final output.
The reserve `left` through all remaining shifts lets us accumulate there.
-/
structure Reserves (D : Desk K) (P : Motor) (J : Bounds) (r : Route) (n : ℕ)
    (b : K.Bg) (p t z c p₀ : ℝ) : Prop where
  fits : r.Fits P (D.v / 4) J.B n
  lo : J.lo ≤ r.a n
  hi : r.a 0 ≤ J.hi
  count : n + 1 ≤ J.L
  zone : K.Zone (D.v / 4) J.B b (r.a 0) p z
  enough : K.mass b + P.β * r.a 0 + r.totalH P n ≤ t
  tz : t ≤ z
  start : p₀ ≤ p
  cutoff : r.a 0 ≤ c
  left : p₀ ≤ K.mass b - r.a 0 - r.totalH P n
  start_ok : |p₀| ≤ exp (D.v / 4)

variable {D : Desk K} {P : Motor} {J : Bounds}
  {b : K.Bg} {p t z p₀ c : ℝ} {r : Route} {n : ℕ}

local notation "Ready" => D.Reserves P J r n b p t z c p₀
local notation "Here" => D.Reserves P J r (n + 1) b p t z c p₀
local notation "q" => K.mass b - r.a 0
local notation "h₀" => P.h (r.step 0)

namespace Reserves

theorem beta (d : Ready) : K.mass b + P.β * r.a 0 ≤ t :=
  (le_add_of_nonneg_right (r.totalH_nonneg ..)).trans d.enough

theorem qt (d : Ready) : q ≤ t :=
  d.zone.qm.trans
    ((le_add_of_nonneg_right (mul_pos P.β_pos (r.apos 0)).le).trans d.beta)

theorem cost (d : Ready) : r.weightH P n ≤ exp (J.L * D.v) :=
  (d.fits.mono D.quarter).weightH.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [d.count])
      (zero_le_one.trans D.large)))

theorem reach (d : Here) : p₀ ≤ q - h₀ := by
  have h := d.left
  rw [r.totalH_succ] at h
  linarith only [h, r.tail.totalH_nonneg P n]

theorem ask (d : Here) : D.Request P J (r.step 0) b q t z where
  lo := d.lo.trans (r.le_start _)
  hi := d.hi
  width := sub_sub_cancel _ _
  beta := d.beta
  shift := by
    have h := d.enough
    rw [r.totalH_succ] at h
    change K.mass b + r.a 0 ≤ _
    linarith only [h, r.tail.totalH_nonneg P n,
      le_mul_of_one_le_left (r.apos 0).le P.one_le_β]
  le := d.tz
  fits := d.fits.step 0 (by omega)
  bg := d.zone.bg
  left := d.zone.split
  right := d.zone.right

theorem tail (d : Here) :
    D.Reserves P J r.tail n b (q - h₀) (t - h₀) z c p₀ := by
  have hnext : r.tail.a 0 ≤ r.a 0 := r.le_start 1
  have hh := (P.h_pos (r.pos 0)).le
  have width : K.mass b - (q - h₀) = r.a 0 + h₀ := by ring
  refine ⟨d.fits.tail, d.lo, hnext.trans d.hi, ?_, ?_, ?_,
    (sub_le_self _ hh).trans d.tz, d.reach, hnext.trans d.cutoff, ?_, d.start_ok⟩
  · have h := d.count
    rw [Nat.cast_succ] at h
    linarith only [h]
  · refine
      { cutoff := d.fits.tail.start
        inv := d.fits.tail.first
        bg := d.zone.bg
        left := both_bound d.start_ok d.zone.right d.reach
          ((sub_le_self _ hh).trans d.zone.qz)
        right := d.zone.right
        pos := r.apos 1
        lo := (r.twice 0).trans ((le_add_of_nonneg_right hh).trans width.ge)
        hi := width.le.trans d.fits.width_outer
        long := by linarith only [hnext, d.zone.long] }
  · have h := d.enough
    rw [r.totalH_succ] at h
    linarith only [h, mul_le_mul_of_nonneg_left hnext P.β_pos.le]
  · have h := d.left
    rw [r.totalH_succ] at h
    linarith only [h, hh, hnext]

end Reserves

namespace Stock
variable [Price C] (h : D.Stock P J)
include h

local notation "w" => J.m * r.weightH P n
local notation "V₀" => K.V D.x b c p₀ z

theorem weight_bound (d : Ready) : (w : ℕ) ≤ exp ((2 * J.L) * D.v) := by
  rw [Nat.cast_mul, two_mul, add_mul, exp_add]
  exact mul_le_mul h.weight d.cost (by positivity) (exp_pos _).le

private theorem work (d : Ready) :
    D.Ticket ((w) • K.crop D.x p z p₀ z) (1 + 2 * J.L) := by
  have k := d.zone.mono D.quarter
  exact (h.crop k.left k.right (d.start_ok.trans (exp_le_exp.mpr D.quarter)) k.right).nsmul
    (by linarith only [J.length]) (h.weight_bound d)

omit h [Price C] in
private theorem send (d : Ready) :
    K.Sends ((w) • K.crop D.x p z p₀ z) (K.V D.x b (r.a 0) p z) V₀ :=
  ((D.laws.tail_sends D.x d.zone.pos d.start d.zone.pm d.zone.pz).mono_right
    (D.laws.cutoff D.x d.zone.pos d.cutoff
      (d.start.trans d.zone.pm) (d.start.trans d.zone.pz))).nsmul _

/-- The outer recursion. There is one pair of fork errors per step,
in addition to terminal error and pulses. The weight in the goal
clears just **one** inner weight besides all remaining outer weights:
the fork branches add in parallel. -/
theorem run (d : Ready) :
    D.Can (K.crop D.x p z p t) (K.V D.x b (r.a 0) p z)
      ((w) • K.crop D.x p z p₀ z) V₀
      (24 * J.L + 16 * (n + 1))
      (2 * K.r * r.a n + (n + 1) * (2 * exp (-D.v)) + n * (2 * J.η)) := by
  induction n generalizing p t r with
  | zero =>
    have zone := d.zone.mono D.quarter
    rw [Nat.cast_zero]
    refine (h.toBasics.reduce zone d.qt d.tz (h.work d) (send d)
      (Basics.terminal_tail zone)).mono ?_ (by linarith)
    rw [max_eq_left] <;> linarith only [J.length]
  | succ n ih =>
    have next := ih d.tail
    rw [← r.next_tail] at next
    have split := h.splice d.ask d.reach (d.start_ok.trans (exp_le_exp.mpr D.quarter))
      d.cutoff d.tail.cost next
    refine (h.toBasics.reduce (d.zone.mono D.quarter) d.qt d.tz
      (h.work d) (send d) (split.congr_goal ?_)).mono ?_ ?_
    · rw [comp_nsmul, K.tail_tail D.x d.zone.pq, r.weightH_succ]
    · rw [max_eq_left (show 21 * J.L ≤ 24 * J.L + 16 * (n + 1) by
          linarith [J.length]),
        max_eq_right, Nat.cast_succ] <;> linarith [J.length]
    · rw [show r.tail.a n = r.a (n + 1) from rfl, Nat.cast_succ]
      linarith

/-- Outer trial, padded to a multiple of the weight.
The prefix flag is restored **exactly**. -/
theorem trial (d : D.Reserves P J r n b p t z (r.a 0) p)
    (wt : ℕ) (hw : 0 < wt) (hdiv : w ∣ wt) (hbound : wt ≤ exp ((4 * J.L) * D.v))
    (ε : ℝ) (he : 3 * K.r * r.a n + (n + 1) * (3 * exp (-D.v)) + n * (2 * J.η) ≤ ε) :
    ∃ f : K.L D.x p z ⟶ K.L D.x p z,
      D.Ticket f (100 * J.L) ∧
      f ≫ K.crop D.x p z p (K.mass b) = wt • K.crop D.x p z p (K.mass b) ∧
      K.crop D.x t z p z ≫ f = 0 ∧
      K.Error D.N f ⊤ (K.V D.x b (r.a 0) p z) ε ∧
      K.Error D.N (f - wt • 𝟙 _) (K.V D.x b (r.a 0) p z) ⊥ ε := by
  have k := d.zone.mono D.quarter
  have hmt : K.mass b ≤ t :=
    (le_add_of_nonneg_right (mul_pos P.β_pos k.pos).le).trans d.beta
  have t_ok := k.bound (k.pm.trans hmt) d.tz
  have wtOK : wt ≤ exp ((24 * J.L + 16 * (n + 1) + 4 * J.L) * D.v) :=
    hbound.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [J.length]) (zero_le_one.trans D.large)))
  obtain ⟨e, heq⟩ := hdiv
  have small : (e : ℝ) ≤ wt := by
    exact_mod_cast Nat.le_of_dvd hw (show e ∣ wt by rw [heq]; exact dvd_mul_left _ _)
  have run := (h.run d).nsmul (by linarith [J.length]) (small.trans hbound)
  have id : K.crop D.x p z p z = 𝟙 _ := (K.band D.x).crop_id ..
  rw [id, ← mul_smul, mul_comm e, ← heq] at run
  have split : K.crop D.x p z p t ≫ K.crop D.x p t p (K.mass b) =
      K.crop D.x p z p (K.mass b) := K.shorten_shorten D.x hmt
  have ext := h.toBasics.full (d.fits.mono D.quarter) k
  rw [← split] at ext
  obtain ⟨G, fee, flag, contains, repro⟩ := run.correct ext
    (h.crop k.left k.right k.left t_ok) (h.crop k.left t_ok k.left k.center) wtOK
  rw [split] at flag
  refine ⟨_, fee.mono ?_, flag, ?_, contains.mono ?_, repro.mono ?_⟩
  · linarith only [J.length, d.count]
  · have zero : K.crop D.x t z p z ≫ K.crop D.x p z p t = 0 :=
      (K.band D.x).crop_comp_zero (Set.eq_empty_iff_forall_notMem.mpr
        (fun _ hx => (not_lt_of_ge hx.1.1.1) hx.2.2))
    rw [← Category.assoc, zero, Limits.zero_comp]
  · linarith only [he]
  · have t₀ : 0 ≤ K.r * r.a n := mul_nonneg D.laws.r_nonneg (r.apos n).le
    have t₁ : 0 ≤ (n + 1) * exp (-D.v) := by positivity
    linarith only [t₀,t₁,he]

end Stock
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
