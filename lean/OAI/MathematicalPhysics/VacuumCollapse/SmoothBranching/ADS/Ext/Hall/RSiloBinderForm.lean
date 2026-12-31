module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# Compact arena in the zoom

Qualitative conditions and erosion width.

The width `w` here is a *cost*: the sensitivity of the (unmargined)
scores can lose `w` valuation units. In applications it suffices to
spend a small fraction of even the previous generation's log-frequency
scale. We'll only need Lipschitz comparisons paying this cost. When
we are testing at the fine margins of a generation, the retraction of
the inner boundary (`front`) has a substantially finer width; there
we can spend the whole log-frequency scale for the arena cost.

See `R.Silo.Hall` for vocabulary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Zoom]

/-- A compact arena with erosion cost `w`. -/
structure Sound (a : Hall K) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  s_pos : 0 < a.s
  s_low : Low w a.s
  eta_pos : 0 < a.eta
  eta_exact : ExactPrice 0 a.eta
  eta_tiny : a.eta ≤ 1e-9
  lifts_level : Lifts a.level
  lifts_off : Lifts a.off
  disk : a.lane ≠ .main → ∀ z, 0 < a.level z → 2 < radius z ∧ radius z < 4
  level_time (t z) : a.level (AxK.shiftT t z) = a.level z
  level_rot (t z) : a.level (AxK.rot t z) = a.level z
  off_time (t z) : a.off (AxK.shiftT t z) = a.off z
  off_rot (t z) : a.off (AxK.rot t z) = a.off z
  level_lip {p : ℝ} (hp : w < p) {z z' : Fin 4 → K} :
    Price p (z' - z) → Price (p - w) (a.level z' - a.level z)
  off_lip {p : ℝ} (hp : w < p) {z z' : Fin 4 → K} :
    Price p (z' - z) → Price (p - w) (a.off z' - a.off z)

theorem Sound.mono {a : Hall K} {w u : ℝ} (h : a.Sound w) (hu : w ≤ u) : a.Sound u :=
  { h with
    nonneg := h.nonneg.trans hu
    s_low := h.s_low.mono hu
    level_lip := fun hp _ _ e => (h.level_lip (hu.trans_lt hp) e).mono (sub_le_sub_left hu _)
    off_lip := fun hp _ _ e => (h.off_lip (hu.trans_lt hp) e).mono (sub_le_sub_left hu _) }

/-- A generation can set its margins. -/
structure Margin (a : Hall K) (X : K) (x : ℝ) : Prop extends Sound a x where
  x_pos : 0 < x
  X_pos : 0 < X
  X_exact : ExactPrice (-x) X

/-- Reading the compact arena fields in the zoom. -/
structure Link (a : Hall K) (r : Hy (Hall ℝ)) : Prop where
  lane : Ev (r.lane = a.lane)
  d : Reads a.d r.d
  h : Reads a.h r.h
  s : Reads a.s r.s
  m : Reads a.m r.m
  ann : a.ann.Link r.ann
  off : ModelsOn a.off r.off Set.univ
  eta : Reads a.eta r.eta
  mz : Reads a.mz r.mz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall
