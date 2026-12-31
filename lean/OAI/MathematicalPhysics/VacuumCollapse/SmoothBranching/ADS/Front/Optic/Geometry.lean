module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Core

/-!
# Early front geometry

Contract (cf. ADS). Controls deterioration during the
early window, gives the second-order launch comparison, and derives
pointwise tests of the transported symbols against the launch data.

`Geometry` is the contract. See `Outlook` for its estimates. Times
throughout are **line times**. Chords are taken with `rad`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years
open scoped Matrix

variable [Request] [Design]

/-- Probe frequencies for pointwise symbol comparisons on incoming waves. -/
def Probe [Moment] (hard : Bool) (k : ℝ) : Prop :=
  weLow hard / 8 ≤ k ∧ k ≤ 8 * weHigh hard

theorem Probe.pos [Moment] {hard : Bool} {k : ℝ} (h : Probe hard k) : 0 < k :=
  lt_of_lt_of_le (div_pos (weLow_pos hard) (by norm_num)) h.1

variable [Scene] [Pace] [WGeo.Yard]

structure Outlook [UIdx] : Prop where
  aim_unit (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) : rad (aim t x p) = 1
  energy_pos (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) : 0 < energy t x p
  /-- The tubes are disjoint. -/
  unique {t : ℝ} {x : S3} {p : V 3} {a b : Bool}
    (ha : inTube a t x p) (hb : inTube b t x p) : a = b

  /-- Energy derivative along rays (also outside the tube). -/
  ray_energy (t₀ : ℝ) (w : WGeo.Ray.Point) (hw : w.2 ≠ 0) :
    let e := fun t => rad (WGeo.Ray.flow WGeo.Yard.dome .pos t₀ t w).2
    ContDiff ℝ 1 e ∧ ∀ t, |deriv e t| ≤ e t

  -- Estimates from tubal launch
  tube_energy {a : Bool} {t : ℝ} (ht : Day t) {x : S3} {p : V 3}
    (hx : inTube a t x p) :
    rho * energy t x p ≤ rad p ∧ rad p ≤ 4 * Real.exp (-(sigma * t)) * energy t x p
  tube_pos {a : Bool} {t : ℝ} (ht : Day t) {x : S3} {p : V 3}
    (hx : inTube a t x p) :
    rad (x.1 - (off a (aim t x p) t).1.1) ≤ nu * rad (z a t x p)
  tube_mom {a : Bool} {t : ℝ} (ht : Day t) {x : S3} {p : V 3}
    (hx : inTube a t x p) :
    rad (p - energy t x p • (off a (aim t x p) t).2) ≤
      energy t x p * nu * rad (z a t x p)

  -- Estimates on labeled rays
  off_energy (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : Day t) :
    rho ≤ rad (off a n t).2 ∧ rad (off a n t).2 ≤ 4 * Real.exp (-(sigma * t))
  mark_energy (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : Day t) :
    rho ≤ rad (mark a n t).2 ∧ rad (mark a n t).2 ≤ 4 * Real.exp (-(sigma * t))
  off_mark (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : Day t) :
    rad ((off a n t).1.1 - (mark a n t).1.1) ≤ nu * A ∧
    rad ((off a n t).2 - (mark a n t).2) ≤ nu * A
  off_xyz (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : Day t) :
    rad (S3.xyz (off a n t).1) ≤ nu * A + 4 * |Real.sin t|
  off_pos (a : Bool) {n n' : V 3} (hn : rad n = 1) (hn' : rad n' = 1)
    {t : ℝ} (ht : Day t) :
    rad ((off a n t).1.1 - (off a n' t).1.1) ≤ nu * (A + |Real.sin t|) * rad (n - n')
  off_mom (a : Bool) {n n' : V 3} (hn : rad n = 1) (hn' : rad n' = 1)
    {t : ℝ} (ht : Day t) :
    rad ((off a n t).2 - (off a n' t).2) ≤ nu * rad (n - n')
  off_mirror (a : Bool) {n : V 3} (hn : rad n = 1) (t : ℝ) :
    let w := off a n t
    off (!a) (-n) t = (S3.mirror w.1, (-S3.rotate w.1⁻¹) *ᵥ w.2)

  -- Incoming
  off_launch (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : |t| ≤ 0.15) :
    rad ((off a n t).1.1 - (sheet a n t).1) ≤ nu * A ∧
    rad ((off a n t).2 - n) ≤ nu * A
  energy_launch {t : ℝ} (ht : |t| ≤ 0.15) (x : S3) {p : V 3} (hp : p ≠ 0) :
    0.9 * rad p ≤ energy t x p ∧ energy t x p ≤ 1.1 * rad p
  /-- Second-order match when testing radially on the sheet. -/
  z_launch (a : Bool) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : |t| ≤ 0.15) (x : S3) :
    let δ := rad (x.1 - (sheet a n t).1)
    rad (z a t x n) ≤ nu * (A ^ 2 + δ) ∧
    radius a t x n ≤ nu * (A + δ) ∧
    rad ((seed t x n).2 - n) ≤ nu * (A + δ) ∧
    rad (aim t x n - n) ≤ nu * (A + δ)

  -- Resulting radial tests of symbols at probe frequencies
  J_launch (a : Bool) {n : V 3} (hn : rad n = 1)
    {hard : Bool} {k : ℝ} (hk : Probe hard k) {t : ℝ} (ht : |t| ≤ 0.15)
    {f : Bool → V 3 → ℝ} {B : ℝ} (h : ∀ a v, |f a v| ≤ B)
    (hf : ∀ a v w, |f a v - f a w| ≤ B * ‖v - w‖) (x : S3) :
    |J hard f t x (k • n) - f a n| ≤ nu ^ 3 * B * (A + rad (x.1 - (sheet a n t).1))
  J_probe (f : Bool → V 3 → ℝ) {hard : Bool} {k l : ℝ} (hk : Probe hard k)
    (hl : Probe hard l) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : |t| ≤ 0.15) (x : S3) :
    J hard f t x (k • n) = J hard f t x (l • n)
  Z_launch (a b : Bool) (i : Fin 4) {n : V 3} (hn : rad n = 1)
    {hard : Bool} {k : ℝ} (hk : Probe hard k) {t : ℝ} (ht : |t| ≤ 0.15) (x : S3) :
    |Z hard b i t x (k • n)| ≤ nu ^ 2 * k * (A ^ 2 + rad (x.1 - (sheet a n t).1))
  Z_probe (a : Bool) (i : Fin 4) {hard : Bool} {k l : ℝ} (hk : Probe hard k)
    (hl : Probe hard l) {n : V 3} (hn : rad n = 1) {t : ℝ} (ht : |t| ≤ 0.15) (x : S3) :
    Z hard a i t x (k • n) / k = Z hard a i t x (l • n) / l

class Geometry : Prop where
  bounds : Ev Outlook

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
