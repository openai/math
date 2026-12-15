module

public import OAI.NumberTheory.Beal.Sensor.NoiseProfile

/-!
# Signal profiles

-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Profile MeasureTheory

/-- Input levels and slope costs for the signal slots. -/
structure Port (N : ℕ) where
  level : Fin N → ℝ
  slope : Fin N → ℝ

namespace Port

variable {N : ℕ} (p : Port N) (c : Curve N)

def line (j : Fin N) (r : ℝ) : ℝ := p.level j + p.slope j / r

open Classical in
/-- Part of the cap profile dedicated to this slot. Either the whole
cap (for upper bounds), or restricted to frequencies where we have to
listen to no other slot (for lower bounds). -/
def channel (lower : Bool) (j : Fin N) (r : ℝ) : ℝ :=
  if lower → ∀ k ≠ j, c.cap r ≤ p.line k r then c.cap r else 0

/-- Depth at the input. -/
def depth (lower : Bool) (j : Fin N) : ℝ → ℝ :=
  listen (p.level j) (p.slope j) (p.channel c lower j)

structure Valid : Prop where
  level (j : Fin N) : 0 ≤ p.level j
  slope (j : Fin N) : 0 ≤ p.slope j

variable (lower : Bool) (j : Fin N) {r : ℝ}

theorem channel_eq_cap (h : ∀ k ≠ j, c.cap r ≤ p.line k r) :
    p.channel c lower j r = c.cap r :=
  ite_eq_left (fun _ => h)

theorem channel_upper : p.channel c false j = c.cap := by
  ext r; simp [channel]

theorem depth_nonneg : 0 ≤ p.depth c lower j r := listen_nonneg

theorem measurable_line : Measurable (p.line j) :=
  measurable_const.add (measurable_const.div measurable_id')

theorem measurable_channel : Measurable (p.channel c lower j) := by
  refine Measurable.ite ?_ c.measurable_cap measurable_const
  simp_rw [Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun k => .iInter fun _ =>
    measurableSet_le c.measurable_cap (p.measurable_line k)

variable {c}

theorem channel_le (hc : c.Valid) (hr : 0 < r) :
    p.channel c lower j r ≤ c.cap r := by
  unfold channel; split; exact le_rfl; exact hc.radial_cap.le hr

theorem radial_channel (hc : c.Valid) : Radial 0 (p.channel c lower j) :=
  hc.radial_cap.of_le (p.measurable_channel c lower j)
    (by intro r hr; unfold channel; split; exact hc.radial_cap.le hr; exact le_rfl)
    (fun _ => p.channel_le lower j hc)

theorem depth_le (hc : c.Valid) (hr : 0 < r) :
    p.depth c lower j r ≤ max 0 (c.cap r - p.line j r) :=
  listen_mono (p.channel_le lower j hc hr)

theorem depth_zero (hc : c.Valid) (hr : 0 < r) (h : c.cap r ≤ p.line j r) :
    p.depth c lower j r = 0 :=
  listen_eq_zero.mpr ((p.channel_le lower j hc hr).trans h)

variable {p}

theorem Valid.radial_depth (hp : p.Valid) (hc : c.Valid) :
    Radial 0 (p.depth c lower j) :=
  radial_listen (hp.level j) (hp.slope j) (p.radial_channel lower j hc)

theorem Valid.line_nonneg (hp : p.Valid) (hr : 0 < r) :
    0 ≤ p.line j r :=
  add_nonneg (hp.level j) (div_nonneg (hp.slope j) hr.le)

theorem Valid.listen_other (hp : p.Valid) {k : Fin N} (hne : k ≠ j) (hr : 0 < r) :
    listen (p.level k) (p.slope k) (p.channel c true j) r = 0 := by
  apply listen_eq_zero.mpr
  unfold channel
  split
  · rename_i h; exact h rfl k hne
  · exact hp.line_nonneg k hr

end Port

end OAI.NumberTheory.Beal.Sensor
