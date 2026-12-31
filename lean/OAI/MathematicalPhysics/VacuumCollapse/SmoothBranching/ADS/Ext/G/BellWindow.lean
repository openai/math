module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint

/-!
# Through the windows

Properties of clock windows used in the iterations.
`Bell.WindowTheory.rules` gives these assuming only `b.Good`.
The step and pitch here are of different scales. Windows are spaced by
the step (order 1); their widths are measured in units of pitch (small).
For each chord index `j` we have center `b.center j`.
One can restrict to indices in the grid `b.ringZ` for periodic windows.

Endpoint convention differs between `Near` (closed interval) and
`Opal` (also include a small halo; useful for clopen support conditions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

open ZoomCalc

namespace Ticks

variable [Zoom] (b : Ticks K)

/-- An aperture widened by its halo. -/
def Opal (j d q : K) : Prop :=
  ∃ δ, High 0 δ ∧ b.Near j (d + δ) q

/-- Standard choice of chord grid (here given as set).
Defeq to `(Catalyst.chords b.beats).set`. -/
def ringZ : Set K := (gridBoxZ 0 (b.beats-1)).set

structure Windows : Prop where
  period_pos : 0 < b.period
  beats_int : IntK b.beats
  step_mem : b.step ∈ Set.Icc 3 4
  step_beats : b.step * b.beats = b.period
  center_period (j i) : b.center (j+i*b.beats) = b.center j + i*b.period
  ring {j} : j ∈ b.ringZ ↔ IntK j ∧ j ∈ Set.Icc 0 (b.beats-1)
  wrap {j} : IntK j → ∃ j' ∈ b.ringZ, ∃ i, IntK i ∧ j = j' + i*b.beats

  -- Pointwise
  near_mono {d d' j q} : d ≤ d' → b.Near j d q → b.Near j d' q
  near_period (j d q) {i} : IntK i →
    (b.Near j d (q+i*b.period) ↔ b.Near j d q)
  near_beats (j d q) {i} : IntK i →
    (b.Near (j+i*b.beats) d q ↔ b.Near j d q)
  close {j d e q} : IntK j → b.Near j d q → d ≤ 1.5 - e / 2 → b.Close e q
  close_iff (e q) : b.Close e q ↔ ∃ j ∈ b.ringZ, b.Near j (1.5 - e / 2) q

  opal {j d q} : b.Near j d q → b.Opal j d q
  opal_stable (j d) {q q'} : High 0 ((q'-q) / b.pitch) →
    (b.Opal j d q' ↔ b.Opal j d q)
  opal_period (j d q) {i} : IntK i →
    (b.Opal j d (q+i*b.period) ↔ b.Opal j d q)
  opal_near {j d d' q} : d + 0.001 ≤ d' → b.Opal j d q → b.Near j d' q
  opal_mono {d d' j q} : d ≤ d' → b.Opal j d q → b.Opal j d' q
  opal_unique {j j' d q} : d ≤ 10 →
    j ∈ b.ringZ → j' ∈ b.ringZ → b.Opal j d q → b.Opal j' d q → j = j'

  -- The global phase u
  u_price : Price 0 b.u
  u_lifts : Lifts b.u
  u_hol (q) : Hol b.u (disc 0 q)
  u_step (q) {i} : IntK i → b.u (q+i*b.step) = b.u q
  u_period (q) {i} : IntK i → b.u (q+i*b.period) = b.u q
  u_eq {q j} : IntK j → |q - b.center j| ≤ 1/4 → b.u q = q - b.center j
  u_affine {q e} : -10 ≤ e → b.Close e q →
    ∀ x ∈ disc 0 q, b.u x = b.u q + (x-q)

  -- Windows (temporals)
  window_mem (j q) : b.window j q ∈ Set.Icc 0 1
  window_lifts : Lifts (Function.uncurry b.window)
  window_hol (j q) {p} : Low p b.pitch → Hol (b.window j) (disc p q)
  window_period (j q) {i} : IntK i → b.window j (q+i*b.period) = b.window j q
  window_in {j q} : b.Near j (1/4) q → b.window j q = 1
  window_out {j q} : b.window j q ≠ 0 → b.Near j (2/5) q
  window_center (j) {t : K} : |t| ≤ 100 →
    b.window j (b.center j + b.pitch*t) = smallBump t

end Ticks

namespace Bell

class WindowTheory : Prop where
  rules [Zoom] {b : Ticks K} : b.Good → b.Windows

end Bell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
