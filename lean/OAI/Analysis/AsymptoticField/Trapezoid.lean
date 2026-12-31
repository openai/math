module

public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.StepCount
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol

/-!
# Exact trapezoidal quadrature

For a nearly internal function with bounded support, sample on a lattice
finer (in sharp norm) than its uniform analyticity scale. The trapezoidal
sum is then exact.

Indeed, the sum as a function of a small lattice offset is periodic
(and we only need offsets by ordinary naturals here). It's also analytic
on a disc containing a period. So it's constant, and integrating over a
period gives the sought identity.

* `Trapezoid.offset` is a version for periodic boundary conditions.
* `trapezoid_scaled` is convenient given uniform jet bounds.
* `StepCount.trapezoid` works directly with Tate assumptions, for
  support of norm smaller than the grid radius.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set
open scoped FastCol

variable [Scale] {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {a b d : 𝓡} {w : ℝ} {f : 𝓡 → Y}

namespace Trapezoid

/-- Trapezoidal samples as a function of the offset of the grid. -/
def grid (z d m n : 𝓡) (f : 𝓡 → Y) (s : 𝓡) :=
  isum m (n - 1) (fun i => f (z + i * d + s))

variable {z m n : 𝓡} {r : 𝓡}

/-- Integrating over one period recovers the target integral. -/
theorem mean (hm : m ∈ cInt) (hn : n ∈ cInt) (hle : m ≤ n) (hf : NearlyInternal f) :
    intervalIntegral 0 d (grid z d m n f) = intervalIntegral (z + m * d) (z + n * d) f := by
  have h x y := hf.mono (subset_univ (uIcc x y))
  unfold grid
  rw [intervalIntegral_isum (by fun_prop),
    isum_half_open_of_primitive hm hn hle
      (g := fun k => intervalIntegral (z + m * d) (z + k * d) f), intervalIntegral_same,
    sub_zero]
  · exact NearlyInternalOn.ci (by fun_prop) (.const _) (by fun_prop)
  · intro k _
    rw [intervalIntegral_comp_add_left (h ..), add_zero,
      add_mul, one_mul, ← add_assoc, sub_eq_iff_eq_add']
    exact (intervalIntegral_add_adjacent (h ..) (h ..)).symm

private theorem shift (hm : m ∈ cInt) (hn : n ∈ cInt) (hle : m ≤ n) (hf : NearlyInternal f) (s : 𝓡) :
    grid z d m n f (s + d) - grid z d m n f s = f (z + n * d + s) - f (z + m * d + s) := by
  unfold grid
  rw [← isum_sub (by fun_prop) (by fun_prop)]
  refine isum_half_open_of_primitive hm hn hle
    (g := fun i => f (z + i * d + s)) (by fun_prop) ?_
  intro k _
  rw [add_mul, one_mul, ← add_assoc, add_right_comm _ d s, add_assoc]

include Y₀ in
/-- Extrapolation from a one-sided lattice inside an analytic disc. -/
private theorem extrapolate (h : Disc (fun x => f (x * r)))
    (hw : ‖d‖ < ‖r‖) (hd : d ≠ 0)
    {y : Y} (hk : ∀ k : ℕ, f (d * k) = y) {x} (hx : ‖x‖ ≤ ‖d‖) : f x = y := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hr := (norm_nonneg d).trans_lt hw
  have hg : IsTate (fun t => f (d * t)) := by
    simpa only [mul_right_comm _ _ r, div_mul_cancel₀ _ (norm_pos_iff.mp hr)] using
      h (d / r) (by rw [norm_div]; exact (div_lt_one hr).mpr hw)
  rw [← mul_div_cancel₀ x hd, ← sub_eq_zero, ← norm_le_zero_iff]
  exact (hg.sub (.const _)).norm_le unitNodes_natCast (by simp [hk])
    (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hd)).mpr hx)

/-- Half-open trapezoidal rule for matching boundary values, e.g. periodic data.
`u` is an optional shift which can be anywhere in the unit disc in cell units. -/
theorem offset (hm : m ∈ cInt) (hn : n ∈ cInt) (hle : m ≤ n)
    (hd : d ≠ 0) (hw : ‖d‖ < ‖r‖) (hf : NearlyInternal f)
    (endpoint : ∀ s, ‖s‖ ≤ ‖d‖ → f (z + m * d + s) = f (z + n * d + s))
    (hb : ∀ i ∈ irange m (n - 1), Disc (fun t => f (z + i * d + t * r)))
    {u} (hu : ‖u‖ ≤ ‖d‖) :
    d • isum m (n - 1) (fun i => f (z + i * d + u)) =
      intervalIntegral (z + m * d) (z + n * d) f := by
  let g := grid z d m n f
  have values (k : ℕ) : g (d * k) = g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have small : ‖d * k‖ ≤ ‖d‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (unitNodes_natCast.norm_le k)
      rw [Nat.cast_succ, mul_add, mul_one, ← ih, ← sub_eq_zero,
        shift hm hn hle hf, endpoint _ small, sub_self]
  have all {s} (hs : ‖s‖ ≤ ‖d‖) : g s = g 0 :=
    extrapolate (Disc.isum hb (by intros; fun_prop)) hw hd values hs
  -- Integrate on one period.
  suffices e : intervalIntegral 0 d g = intervalIntegral 0 d (fun _ => g u) by
    rw [mean hm hn hle hf, intervalIntegral_const, sub_zero] at e
    exact e.symm
  refine intervalIntegral_congr fun s hs => ?_
  exact (all (dc_norm_step hs)).trans (all hu).symm

/-- In particular we can integrate over a period using any shifted grid. -/
theorem periodic (hn : n ∈ cInt) (hn0 : 0 ≤ n) {P} (hP : n * d = P)
    (hd : d ≠ 0) (hw : ‖d‖ < ‖r‖) (hf : NearlyInternal f) (hp : Function.Periodic f P)
    (hb : ∀ x, Disc (fun t => f (x + t * r))) (z : 𝓡) :
    d • isum 0 (n - 1) (fun i => f (i * d + z)) = intervalIntegral 0 P f := by
  have h := offset (z := z) (u := 0) (zero_mem _) hn hn0 hd hw hf
  simp only [zero_mul, add_zero, hP, intervalIntegral_period hf hp] at h
  simp only [add_comm _ z]
  exact h (fun s _ => by rw [add_right_comm _ P, hp]) (fun _ _ => hb _) (by simp)

/-- Half-open sum for kernels vanishing off the open interval. -/
private theorem core (hm : m ∈ cInt) (hn : n ∈ cInt) (hle : m ≤ n)
    (hd : 0 < d) (hw : ‖d‖ < ‖r‖)
    (hf : NearlyInternal f) (hc : ∀ x, x ∉ Ioo (z + m * d) (z + n * d) → f x = 0)
    (hb : ∀ x, Disc (fun t => f (x + t * r))) :
    d • isum m (n - 1) (fun i => f (z + i * d)) = intervalIntegral (z + m * d) (z + n * d) f := by
  suffices e : ∀ s, ‖s‖ ≤ ‖d‖ → f (z + m * d + s) = f (z + n * d + s) by
    simpa using offset hm hn hle hd.ne' hw hf e (fun i _ => hb _) (u := 0) (by simp)
  -- At both endpoints the function vanishes on a d-disc.
  intro s hs
  trans 0
  · refine extrapolate (f := fun v => f (z + m * d + v)) (hb _)
      (by rwa [norm_neg]) (neg_ne_zero.mpr hd.ne') ?_ (by rwa [norm_neg])
    intro k
    exact hc _ fun hh => hh.1.not_ge (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (by positivity)))
  · refine (extrapolate (f := fun v => f (z + n * d + v)) (hb _) hw hd.ne' ?_ hs).symm
    intro k
    exact hc _ fun hh => hh.2.not_ge (le_add_of_nonneg_right (by positivity))

end Trapezoid

/-- Exact trapezoidal rule with grid spacing smaller (in valuation)
than the uniform jet width. -/
theorem trapezoid_scaled {w A : ℝ} (hab : a ≤ b) (hd : 0 < d) (hw : ‖d‖ < w)
    (hf : Regular f) (hc : ∀ x, x ∉ Icc (a * d) (b * d) → f x = 0)
    (hjet : ∀ x, JetBound {v | ‖v‖ ≤ w} f x A) :
    d • isum a b (fun x => f (x * d)) = intervalIntegral (a * d) (b * d) f := by
  obtain ⟨r, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((norm_nonneg d).trans_lt hw)
  -- Enlarge to the first integer grid indices strictly beyond the bounds;
  -- the extra left sample vanishes.
  have hm := sub_mem (cceil_mem a) (one_mem _)
  have hn := add_mem (cfloor_mem b) (one_mem _)
  have l := sub_lt_iff_lt_add.mpr (cceil_lt_add_one a)
  have h := lt_cfloor_add_one b
  have lo := mul_lt_mul_of_pos_right l hd
  have hi := mul_lt_mul_of_pos_right h hd
  have hb x : Disc (fun t => f (x + t * r)) :=
    (BDisc.of_cjet_line isOpen_univ hf (fun x _ => hjet x) (le_refl ‖r‖) (fun _ _ => trivial)).disc
  have e := Trapezoid.core (z := 0) hm hn (l.le.trans (hab.trans h.le)) hd hw hf.ni
  simp only [zero_add, add_sub_cancel_right] at e
  specialize e (fun x hx => hc x fun h => hx ⟨lo.trans_le h.1, h.2.trans_lt hi⟩) hb
  rwa [isum_head hm ((le_cfloor hm).mpr (l.le.trans hab)) (hf.ni.after (by fun_prop)),
    sub_add_cancel, isum_round, hc _ (fun h => lo.not_ge h.1), zero_add,
    intervalIntegral_on_support lo.le hi.le hf.ni hc] at e

namespace StepCount

variable (m : StepCount)

/-- Spacing to cover [-R, R]. -/
def pitch (R : 𝓡) := 2 * R / m.n

theorem norm_pitch (R : 𝓡) : ‖m.pitch R‖ = ‖R‖ / ‖m.n‖ := by
  rw [pitch, norm_div, norm_mul, norm_ofNat_col, one_mul]

/-- Left endpoints for trapezoidal rule on [-R, R]. -/
def node (R i : 𝓡) := -R + i * m.pitch R

theorem ni_node (R : 𝓡) : NearlyInternal (m.node R) := by unfold node NearlyInternal; fun_prop

theorem norm_node (R : 𝓡) {i} (hi : i ∈ m.idx) : ‖m.node R i‖ ≤ ‖R‖ := by
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_neg R).le ?_)
  rw [norm_mul, m.norm_pitch, ← mul_div_assoc, div_le_iff₀' (norm_pos_iff.mpr m.pos.ne')]
  exact mul_le_mul_of_nonneg_right (norm_mono hi.2.1 (m.lt hi).le) (norm_nonneg _)

/-- Tate on discs slightly larger than the pitch suffices, with support controlled. -/
theorem trapezoid {R : 𝓡} (hR : 0 < R) (hw : ‖m.pitch R‖ < w)
    (hf : NearlyInternal f) (hc : ∀ x, f x ≠ 0 → ‖x‖ < ‖R‖)
    (ht : ∀ x d, ‖d‖ < w → IsTate (fun t => f (x + t * d))) :
    m.pitch R • m.sum (fun i => f (m.node R i)) = intervalIntegral (-R) R f := by
  obtain ⟨r, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((norm_nonneg _).trans_lt hw)
  have supp x (hx : f x ≠ 0) : x ∈ Ioo (-R) R :=
    abs_lt.mp (lt_of_not_ge fun h => (hc _ hx).not_ge (norm_le_norm_of_abs_le_abs
      ((abs_of_pos hR).trans_le h)))
  have endpt : -R + m.n * m.pitch R = R := by
    rw [pitch, mul_div_cancel₀ _ m.pos.ne', two_mul, neg_add_cancel_left]
  have pos := div_pos (mul_pos zero_lt_two hR) m.pos
  have e := Trapezoid.core (z := -R) (zero_mem _) m.int m.pos.le
    (show 0 < m.pitch R from pos) hw hf
  rw [endpt, zero_mul, add_zero] at e
  refine e (fun x hx => not_ne_iff.mp fun he => hx (supp x he)) fun x c h => ?_
  simp only [mul_comm c, mul_assoc]
  exact ht _ _ (by
    rw [norm_mul]; exact mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt hw) h)

end StepCount
end AsymptoticField

end

end OAI.Analysis
