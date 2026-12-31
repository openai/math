module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Station placement conditions

`Spot.Placed` is a condition on placement data for a step with menu
m and price f (that is, F = mon(-f)). It's on an annulus, already
marked with the limiting pitch.

* The junction is at absolute pitch `pJ`, with depth comparable
  to F^{-w}. We give an arithmetic test there, using grid `j`.
* Emission has an entire depth window around g^{-0.275}, where
  g = F^γ. We give the corresponding tests everywhere on that
  window, using grid `e`.

See `Gap` for how to get the various harmonic gap bounds from these.
We also use the junction test `JOK` by itself (prior to marking the
annulus).

This part doesn't require knowing the detailed clocks or lists of
harmonics ahead of time. In particular the grid tests cover fast shifts
of low rational height in our computational units. The reading
conventions for `Spot` are in `Regular`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast]

abbrev D₀ (m : Menu) : ℝ := (m.v 230.45 : ℝ)
abbrev β (m : Menu) : ℝ := (m.v 230.65 : ℝ)⁻¹
abbrev w (m : Menu) : ℝ := (m.v 230.75 : ℝ)⁻¹
abbrev ν (m : Menu) : ℝ := (m.v 230.9 : ℝ)⁻¹
abbrev γ (m : Menu) : ℝ := (m.v 232.4 : ℝ)⁻¹

variable [Zoom]

/-- Junction test. Detune from grid by a fraction of n^{-D₀}. -/
structure JOK (z : Spot K) (b : Spine K) (m : Menu) (f : ℝ) : Prop where
  interior : |z.pJ - b.p₀| < b.quiet / 2
  gap : z.j.Gap (b.τ z.pJ) (b.Ω z.pJ) (f * ν m)
  lo : mon (f * (β m * D₀ m)) / 4 ≤ z.j.dx (b.Φ z.pJ)
  hi : z.j.dx (b.Φ z.pJ) ≤ 3 * mon (f * (β m * D₀ m)) / 4

/-- Emission test at pitch p. -/
structure EOK (z : Spot K) (b : Spine K) (m : Menu) (f : ℝ) (p : K) : Prop where
  interior : |p - b.p₀| < b.quiet / 2
  gap : z.e.Gap (b.τ p) (b.Ω p) (f * γ m * 0.0005)
  lo : mon (f * γ m * 0.2751) ≤ |z.e.dx (b.Φ p)|
  hi : |z.e.dx (b.Φ p)| ≤ mon (f * γ m * 0.2749)

/-- Junction and emission tests, and junction depth. -/
structure Placed (z : Spot K) (b : Ann K) (m : Menu) (f : ℝ) : Prop where
  j : z.JOK b.toSpine m f
  x_lo : mon (f * w m) / 2 ≤ b.x z.pJ
  x_hi : b.x z.pJ ≤ 2 * mon (f * w m)
  e {p} : mon (f * γ m * 0.27505) ≤ b.x p → b.x p ≤ mon (f * γ m * 0.27495) →
    z.EOK b.toSpine m f p

variable {z : Spot K} {b : Spine K} {m : Menu} {f : ℝ}

theorem JOK.quiet (h : z.JOK b m f) : b.Quiet z.pJ := by
  unfold Spine.Quiet
  linarith only [h.interior, abs_nonneg (z.pJ - b.p₀)]

theorem EOK.quiet {p : K} (h : z.EOK b m f p) : b.Quiet p := by
  unfold Spine.Quiet
  linarith only [h.interior, abs_nonneg (p - b.p₀)]

theorem JOK.detune (h : z.JOK b m f) :
    ExactPrice (f * (β m * D₀ m)) (z.j.dx (b.Φ z.pJ)) := by
  let v := f * (β m * D₀ m)
  have e : ExactPrice 0 (4 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (by norm_num : (4:ℝ) ≠ 0)
  have pos : 0 ≤ mon v / 4 := (div_pos (mon_pos v) (by norm_num)).le
  constructor
  · exact (Price.mon v).of_le (pos.trans h.lo) (h.hi.trans (by
      change 3 * mon v / 4 ≤ mon v
      linarith only [mon_pos v]))
  · have low : Low v (mon v / 4) := by
      simpa only [sub_zero] using (ExactPrice.mon v).low.div e.price e.ne_zero
    exact low.of_abs_le ((abs_of_nonneg pos).le.trans (h.lo.trans (le_abs_self _)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot
