module

import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

/-- If the bin time changes appreciably, then the length of the momentum move
controls positive `ell` at the destination. -/
lemma Grid.control_fast {src dst : g.Bin} {P Q : Plane}
    (hs : P ∈ g.fan.cover src) (hd : P + Q ∈ g.fan.cover dst)
    (h : p.a ≤ g.time dst - g.time src) (he : 0 < c.ell (P + Q)) :
    p.a / 2 * c.ell (P + Q) ≤ p.M ^ 4 * ‖Q‖ := by
  have ha := (rates p).2.2.1
  by_cases hp : 0 < c.ell P
  · let t := g.time src + δ p
    have hSrc : c.lag t P ≤ 0 :=
      sub_nonpos.mpr ((g.stamp hp hs).2.resolve_left
        (by linarith only [h, ha, g.time_bounds dst]))
    have hDst : 0 ≤ c.lag (g.time dst) (P + Q) :=
      sub_nonneg.mpr ((g.stamp he hd).1.resolve_left
        (by linarith only [h, ha, g.time_bounds src]))
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    calc
      _ ≤ (g.time dst - t) * c.ell (P + Q) :=
        mul_le_mul_of_nonneg_right (by dsimp [t]; linarith only [h, rates p]) he.le
      _ ≤ c.lag t (P + Q) := by
        rw [c.lag_sep t (g.time dst)]
        linarith only [hDst]
      _ ≤ c.lag t Q := by rw [c.lag_add]; linarith only [hSrc]
      _ ≤ _ := le_of_abs_le (c.abs_lag_le ht _)
  · calc
      _ ≤ c.ell (P + Q) := mul_le_of_le_one_left he.le (by linarith only [rates p])
      _ ≤ c.ell Q := by rw [c.ell_add]; linarith only [hp]
      _ ≤ p.M ^ 3 * ‖Q‖ := le_of_abs_le (c.abs_ell_le Q)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [M_large p]) (by decide)) (norm_nonneg _)

/-- Peel propagation profile. -/
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0

variable {u : Plane → ℝ}

private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ ≤ _ := by scl -generic unfold [Params.Z] only [p.lower, norm_nonneg P]
  · scl -generic unfold [Params.Z] only [p.lower, norm_nonneg P]

/-- If `u` is the support function of the letter body, we can pay for
everything controlled by the length of a move using the free knowledge body
whose support is the max on the right. -/
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ ≤ _ := by
        scl -generic unfold [Params.V, Params.a, Params.k] only [p.lower, h.1]
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    scl -generic unfold [Params.Z, Params.a, Params.k] only [p.lower]

theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
