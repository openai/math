module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup

/-!
# Drafts for the slow host

Epoch-specific operations for ESlow–EUncut. Use station rates, period,
interior law (so in the regime of interest there's no scale feedback).
See `Cfg` about coordinates and the frame.

Think: raw draft → trim → aligned draft → acceleration.
The d-operators differentiate composites starting at a raw draft, so
e.g. `dacc` **includes** differentiation through trimming.
The "part" operations carry along a witness `B` for the regular part in
the splitting of `rem` (and/or `host`); see `Split`, `Spool`, `Forward`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER
variable [Epoch]

/-- Configuration and slow message (one profile, used on repeat).
No alignment requirement. -/
abbrev Draft := Cfg cfg × Source.Profile

namespace Draft

variable (x : Draft)

abbrev conf := x.1
abbrev msg := x.2
abbrev frame := x.conf.frame
abbrev rem := x.conf.rem
abbrev chart := x.conf.chart
abbrev back := x.conf.back

abbrev Aligned := x.conf.Aligned rates
abbrev Periodic := x.conf.Periodic Δ

/-- Retract (pose unchanged). -/
def trim : Draft := (x.conf.trim rates, x.msg)

/-- Componentwise derivative. -/
def dtrim (v : Draft) : Draft := (x.conf.dtrim rates v.conf, v.msg)

@[simp] theorem chart_trim : x.trim.chart = x.chart :=
  Cfg.chart_trim ..

@[simp] theorem back_trim : x.trim.back = x.back :=
  Cfg.back_trim ..

@[simp] theorem msg_trim : x.trim.msg = x.msg := rfl

@[simp] theorem msg_dtrim (v : Draft) : (x.dtrim v).msg = v.msg := rfl

variable [Cur]

/-- Slots: frame and computed voices. -/
def slots := x.conf.slots rates (station.law .inner).base

/-- Host, i.e. remainder + cusp. No implicit trimming. -/
def host := x.conf.host rates (station.law .inner).base Δ (fun _ ↦ x.msg)

/-- Host in Eulerian coordinates (whereas `Cfg.lab` uses just the remainder). -/
def lab := x.host ∘ x.back

/-- Acceleration map: apply the full reduced operator and compose into
aligned coordinates. No implicit trimming. -/
def acc := (station.law .inner).F x.lab ∘ x.chart

/-- Regular witness after trimming a raw input with witness B. -/
def trimPart (B : TenF) : TenF :=
  B + (x.conf.correction rates).rem

/-- Local acceleration for regular witness B. For a raw `x` with witness `B`,
use `x.trim.accPart (x.trimPart B)` to accompany `x.trim.acc`. -/
def accPart (B : TenF) : TenF :=
  (station.law .inner).base.F (B ∘ x.back) ∘ x.chart

/-- Eulerian host variation on a raw line **through trim**. -/
def dlab (v : Draft) : TenF :=
  fun y ↦ deriv (fun s : ℝ ↦ (trim (x + s • v)).lab y) 0

/-- Acceleration variation on a raw line **through trim**. -/
def dacc (v : Draft) : TenF :=
  fun y ↦ deriv (fun s : ℝ ↦ (trim (x + s • v)).acc y) 0

end Draft

/-- The draft at the station. Subtract the cusp from the stationary field,
using the stationary slots rather than solving for new voices here.
For the recovery of the stationary field as `still.lab`, see `StillFacts`. -/
def still : ℋ Draft :=
  let z := station.frame
  let G := station.g .inner ∘ Source.chart (fun t ↦ (z t).1)
  let msg := station.profile
  let cusp (y : X 4) :=
    Source.cusp (G (X.cons (y 0) focus)) (station.slots (y 0)) rates Δ
      (fun _ ↦ msg) (y 0) (X.tail y)
  ((z, G - cusp), msg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
