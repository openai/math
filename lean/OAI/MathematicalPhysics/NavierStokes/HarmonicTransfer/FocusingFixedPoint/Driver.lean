module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement


open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

section

/-!
## Amplitude weights during focusing

We orient estimates in the following units:

* `μ` for the wall displacement.
* `trackUnit` for lane errors such as velocity differences times
  the local time. This allows a loss `swell^2` over `μ`,
  only at early times and away from the two main populations;
  there, fast material enjoys a very large concentration gain.
* Additionally, density carries a transported weight `stripe`
  (with a slightly generous reserve term). Its effective weight
  after integrating out the speed variable is at most `load`.

All scalar comparisons are valuation/tropical ones.
We use a strict gain factor T^(-0.001) in the fixed point argument.
The bounds below include some convenience rules for automating
the error budgets.

-/

open AxisymmetricTransport (banked)
open Real (exp)
open Trop (Trigger)

section General

abbrev gain := exp (-0.001)
abbrev duration (t : 𝓡) := chart.S t

theorem duration_rule (t : 𝓡) : Trop.Trigger (duration t) (‖emissionTimescale‖ ≤ duration t) :=
  le_max_right ..

attribute [scoped trop_rule] duration_rule

theorem τ_rule (t) : chart.τ t = ‖B‖ / duration t := rfl

attribute [scoped trop_rule] τ_rule

theorem ζ_rule (x) :
    Trop.Trigger (chart.ζ x) (0 < chart.ζ x ∧ chart.ζ x ≤ chart.τ x.1) := by
  have h : duration x.1 ≤ chart.Z x := le_max_left ..
  change 0 < ‖B‖ / chart.Z x ∧ ‖B‖ / chart.Z x ≤ chart.τ x.1
  constructor <;> trop [h]

attribute [scoped trop_rule] ζ_rule

theorem duration_le {t} (ht : t ∈ win.tile.dom) :
    duration t ≤ ‖Dawn‖ := (chart_S ht).trans_le (norm_time_le ht)

theorem duration_bounds {t} (ht : t ∈ win.tile.dom) :
    duration t = ‖t‖ ∧ duration t ≤ ‖Dawn‖ :=
  ⟨chart_S ht, duration_le ht⟩

end General

abbrev foldTime := exp (0.5 * Ex.L0)

/-- Unit for the wall solve at each time scale. -/
def target (s : ℝ) :=
  if foldTime ≤ s then scalePowerNorm (-0.00004) / ‖P‖ ^ 10
  else scalePowerNorm (-0.00004)

abbrev μ (t : 𝓡) := target (duration t)

/-- A rough velocity allowance: no fast factor in the lanes carrying
main populations. -/
def spanSpeed (b : Block) (i : Strip) : ℝ :=
  if banked b i then 1 else ‖P‖

/-- Extra allowance at early times (time large in absolute value). -/
def swell (b : Block) (i : Strip) (t : 𝓡) :=
  if foldTime ≤ duration t then spanSpeed b i else 1

abbrev trackUnit (b : Block) (i : Strip) (t : 𝓡) :=
  μ t * swell b i t ^ 2

def stripe (b : Block) (i : Strip) (x : TZ) (q : 𝓡) :=
  max (baseWeight b i x q) (launchWeight b i x q * scalePowerNorm 0.0002)

/-- Effective weight for a complete speed integral. -/
def load (b : Block) (i : Strip) (t : 𝓡) :=
  if banked b i then thin
  else max (scalePowerNorm (-0.0001))
    (‖S‖ / ‖P‖ ^ 2 * min 1 (‖s1‖ / duration t))

theorem target_rule (s) :
    Trop.Trigger (target s)
      (scalePowerNorm (-0.00005) ≤ target s ∧ target s ≤ scalePowerNorm (-0.00004)) := by
  unfold Trop.Trigger target
  split <;> constructor <;> trop []

theorem spanSpeed_rule (b i) :
    Trop.Trigger (spanSpeed b i) (1 ≤ spanSpeed b i ∧ spanSpeed b i ≤ ‖P‖) := by
  unfold Trop.Trigger spanSpeed
  split <;> constructor <;> trop []

attribute [scoped trop_rule] target_rule spanSpeed_rule

variable {b : Block} {i : Strip} {t t' : 𝓡}

theorem span_banked (h : banked b i) : spanSpeed b i = 1 := ite_eq_left h
theorem span_high (h : ¬banked b i) : spanSpeed b i = ‖P‖ := ite_eq_right h

theorem swell_big (h : Absent t) : swell b i t = spanSpeed b i :=
  ite_eq_left (show foldTime ≤ duration t from le_max_of_le_left h)

/-- The swell can always be paid with a small part of the time scale. -/
theorem swell_rule (b i t) :
    Trop.Trigger (swell b i t)
      (1 ≤ swell b i t ∧ swell b i t ≤ spanSpeed b i ∧
        swell b i t ^ 10 ≤ duration t / ‖emissionTimescale‖) := by
  unfold Trop.Trigger swell
  split <;> refine ⟨?_, ?_, ?_⟩ <;> trop

attribute [scoped trop_rule] swell_rule

theorem target_antitone : Antitone target := by
  intro s s' h
  by_cases k : foldTime ≤ s
  · rw [target, target, ite_eq_left (k.trans h), ite_eq_left k]
  rw [show target s = scalePowerNorm (-0.00004) from ite_eq_right k]
  exact (target_rule s').2

theorem trackUnit_anti (h : duration t ≤ duration t') :
    trackUnit b i t' ≤ trackUnit b i t := by
  by_cases k : foldTime ≤ duration t
  · unfold trackUnit μ target swell
    simp only [ite_eq_left (k.trans h), ite_eq_left k, le_refl]
  by_cases l : foldTime ≤ duration t'
  · unfold trackUnit μ target swell
    simp only [ite_eq_left l, ite_eq_right k]
    trop []
  unfold trackUnit μ target swell
  simp only [ite_eq_right l, ite_eq_right k, le_refl]

theorem base_rule (b i x q) :
    Trop.Trigger (baseWeight b i x q)
      (0 ≤ baseWeight b i x q ∧ baseWeight b i x q ≤ stripe b i x q) := by
  refine ⟨?_, le_max_left ..⟩
  unfold baseWeight
  split_ifs <;> trop []

theorem launch_rule (b i x q) :
    Trop.Trigger (launchWeight b i x q)
      (scalePowerNorm (-500) ≤ launchWeight b i x q ∧
        launchWeight b i x q ≤ scalePowerNorm (-0.0003) ∧
        launchWeight b i x q * scalePowerNorm 0.0002 ≤ stripe b i x q) := by
  refine ⟨?_, ?_, le_max_right ..⟩ <;> unfold launchWeight <;> split <;> trop []

attribute [scoped trop_rule] base_rule launch_rule

theorem stripe_rule (b i x q) :
    Trop.Trigger (stripe b i x q)
      (scalePowerNorm (-500) ≤ stripe b i x q ∧ stripe b i x q ≤ exp (-0.275)) := by
  constructor
  · trop [(launch_rule b i x q).2.2]
  unfold stripe baseWeight
  split_ifs <;> trop []

/-- Enough after averaging with one power of speed. The only term
costing two requires extra analysis. -/
theorem load_rule (b i t) :
    Trop.Trigger (load b i t)
      (scalePowerNorm (-0.0001) ≤ load b i t ∧
        load b i t * spanSpeed b i * swell b i t ^ 8 ≤ thin) := by
  unfold Trop.Trigger load
  split
  · rename_i h
    constructor <;> trop [span_banked h]
  constructor
  · exact le_max_left ..
  unfold swell
  split <;> trop

attribute [scoped trop_rule] stripe_rule load_rule

theorem load_high (h : ¬banked b i) (t : 𝓡) :
    load b i t * swell b i t ^ 8 ≤ ‖S‖ / ‖P‖ ^ 2 := by
  rw [load, ite_eq_right h]
  unfold swell
  split <;> trop

/-- At large times even the extra power of speed presents no problem. -/
theorem load_early (h : ¬banked b i) (ht : exp (0.01 * Ex.P) ≤ duration t) :
    load b i t * ‖P‖ ^ 2 ≤ exp (-0.004 * Ex.P) := by
  rw [load, ite_eq_right h]
  trop [ht]

/-!
## Concentration budgets

Majorant-integral estimates on q for downstream use in the Memory calculus.

* `stripe_budget`: for compact populations use peak widths for base weight;
  for fast ones the band `‖z - t * (P * q)‖ ≤ ‖P‖ * ‖s1‖`.
  For the reserve part of `stripe` no concentration needed.
* `launch_budget`: this time also use arrival band for compact population,
  getting inverse-duration gain throughout (paying width ‖L0‖²).
-/

abbrev SpeedBudget := Budget qBand.lo qBand.hi

theorem flatBudget (w : ℝ) (hw : 0 ≤ w) : SpeedBudget (fun _ => w) w :=
  (Budget.const _ _ hw).mono (mul_le_of_le_one_left hw qBand.norm_len)

private def bump (c : 𝓡) (r a : ℝ) (q : 𝓡) :=
  if ‖q - c‖ ≤ r then a else 0

private theorem bump_budget (c : 𝓡) (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    SpeedBudget (bump c r a) (a * r) := by
  apply Budget.decay c r hr (by positivity)
  intro q _
  unfold bump
  split <;> trop

private def band (x : TZ) (v : 𝓡) (r a : ℝ) (q : 𝓡) :=
  if ‖x.2 - x.1 * (v * q)‖ ≤ r then a else 0

variable {x : TZ}

private theorem band_budget (hx : x ∈ win.slab.dom) (v : 𝓡) (hv : 0 < ‖v‖)
    (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    SpeedBudget (band x v r a) (a * min 1 (r / (duration x.1 * ‖v‖))) := by
  rcases le_total 1 (r / (duration x.1 * ‖v‖)) with h | h
  · rw [min_eq_left h, mul_one]
    refine (flatBudget a ha).of_le fun q _ => ?_
    unfold band
    split
    · exact le_rfl
    · exact ha
  rw [min_eq_right h]
  have ht := duration_bounds hx.1
  have htv : x.1 * v ≠ 0 := norm_pos_iff.mp (by trop [ht, hv])
  let c := x.2 / (x.1 * v)
  apply Budget.decay c (r / (duration x.1 * ‖v‖)) (by trop [hr, hv]) (by trop [hr, hv, ha])
  intro q _
  have hk : (x.1 * v) * (q - c) = -(x.2 - x.1 * (v * q)) := by
    rw [mul_sub, show (x.1 * v) * c = x.2 from mul_div_cancel₀ _ htv]
    rw [mul_assoc, neg_sub]
  have he := congrArg (‖·‖) hk
  unfold band
  split <;> trop

private theorem compact_budget (x : TZ) (hb : banked b i) :
    SpeedBudget (baseWeight b i x) (load b i x.1) := by
  rw [load, ite_eq_left hb]
  have f (c) := (bump_budget c (exp (-0.139)) (exp (-0.275))
    (by positivity) (by positivity))
  refine (((f 1).max (f 2)).mono (by trop [])).of_le fun q _ => ?_
  unfold baseWeight
  split
  · rename_i h
    rcases h.2.1 with hq | hq
    · exact le_max_of_le_left (by rw [bump, ite_eq_left hq])
    · exact le_max_of_le_right (by rw [bump, ite_eq_left hq])
  rw [ite_eq_right (fun h => AxisymmetricTransport.not_padded hb h.1)]
  apply le_max_of_le_left
  unfold bump
  split <;> positivity

private theorem fast_budget (hx : x ∈ win.slab.dom) (hb : ¬banked b i) :
    SpeedBudget (baseWeight b i x) (load b i x.1) := by
  have h := band_budget hx P (by trop []) (‖P‖ * ‖s1‖) (‖S‖ / ‖P‖ ^ 2)
    (by trop []) (by trop [])
  rw [load, ite_eq_right hb]
  refine (h.mono (le_max_of_le_right (by trop []))).of_le fun q _ => ?_
  rw [baseWeight, ite_eq_right (fun h => hb h.1)]
  split
  · rename_i h
    rw [band, ite_eq_left h.2]
  · unfold band
    split <;> positivity

theorem stripe_budget (b i) (hx : x ∈ win.slab.dom) :
    SpeedBudget (stripe b i x) (load b i x.1) := by
  have ha : SpeedBudget (baseWeight b i x) (load b i x.1) := by
    by_cases h : banked b i
    · exact compact_budget x h
    · exact fast_budget hx h
  have hd := flatBudget (load b i x.1) (by trop [])
  exact ((ha.max hd).mono (max_self _).le).of_le fun q _ =>
    max_le_max le_rfl (by trop [])

theorem launch_budget (b i) (hx : x ∈ win.slab.dom) :
    SpeedBudget (launchWeight b i x) (scalePowerNorm (-0.00029) / duration x.1) := by
  have h (v) (hv : 0 < ‖v‖) :=
    band_budget hx v hv (‖L0‖ ^ 2) (scalePowerNorm (-0.0003)) (by trop []) (by trop [])
  have k := (flatBudget (scalePowerNorm (-500)) (by positivity)).max
    ((h 1 (by trop [])).max (h P (by trop [])))
  refine (k.mono (by trop [duration_le hx.1])).of_le fun q _ => ?_
  unfold launchWeight
  split
  · rename_i hp
    apply le_max_of_le_right
    rcases hp with ha | ha
    · exact le_max_of_le_left (by rw [band, one_mul, ite_eq_left ha.2])
    · exact le_max_of_le_right (by rw [band, ite_eq_left ha.2])
  exact le_max_left ..

end

/-! ## Drive and the fixed point box -/

set_option backward.isDefEq.respectTransparency false in
inductive Push
  | u
  | l
  | wx
  | wa
  | fluxZ
  | fluxA
deriving Fintype

/-- A wall and lane forcing bundle. -/
abbrev Drive := Sea × (Push → Bulk)

fast_stage Drive

section

variable [Layout] [LayoutBounds]

abbrev velCost (a : ℝ) (b : Block) (i : Strip) (t : 𝓡) :=
  a * swell b i t ^ 2 * Real.exp 0.010 / duration t

abbrev velDue (b : Block) (i : Strip) (t : 𝓡) :=
  velCost (μ t) b i t

abbrev threadDue (b : Block) (i : Strip) (t : 𝓡) :=
  trackUnit b i t * Real.exp 0.030

abbrev fluxCost (a : ℝ) (b : Block) (i : Strip) (x : TZ) (q : 𝓡) :=
  a * swell b i x.1 ^ 2 * Real.exp 0.020 * stripe b i x q

abbrev fluxDue (b : Block) (i : Strip) (x : TZ) :=
  fluxCost (μ x.1) b i x

/-- Allowance for the increment *after* one time integration. -/
def due (b : Block) (i : Strip) (x : TZYQ) : Push → ℝ
  | .u | .l => velDue b i x.1.1.1
  | .wx | .wa => threadDue b i x.1.1.1
  | .fluxZ | .fluxA => fluxDue b i x.1.1 x.2

namespace Drive

variable (d : Drive)

structure Paid (a : ℝ) : Prop where
  wall {x} : x ∈ win.slab.dom →
    Pays (chart.box x) d.1 (a * (μ x.1 / duration x.1 ^ 2))
  lane (j b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (d.2 j b i) (a * (due b i x j / duration x.1.1.1))

/-- Drive box (cost multiplier a). -/
structure Fits (a : ℝ) : Prop extends d.Paid a where
  real : star d = d
  wall_zero : Packet.Sync seam d.1 (0 : Sea)
  lane_zero (j b i) : Packet.Sync seam (d.2 j b i) (0 : Lanelet)

end Drive

end

/-- Lift from wall to a lane. -/
def inject : Sea →L[𝓒] Lanelet := liftQ.comp liftY

def mask := inject cut
def maskDot := inject (dt cut)

theorem vert_inject : Vert inject := vert_liftQ.comp vert_liftY

theorem dz_mask : dz mask = 0 := by
  rw [mask, ← vert_inject.dz, dz_cut, ContinuousLinearMap.map_zero]

/-! ## Trial solution -/

variable [Layout] [LayoutBounds]

section
variable (b : Block) (i : Strip)

abbrev atlas := Itin.cyl b i

/-- Packet for design speed p (cf. `AxisymmetricTransport.rest`). -/
abbrev rest : Lanelet := (atlas b i).proto

abbrev free : Lanelet →L[𝓒] Lanelet := (atlas b i).free

/-- Retarded integration with velocity p (used on sources vanishing on seam). -/
abbrev roll : Lanelet →L[𝓒] Lanelet := win.rollQ (atlas b i)

theorem free_eq (f) : free b i f = dt f + rest b i * dz f :=
  Atlas.free_eq ..

theorem free_add (f u : Lanelet) :
    free b i f + (u - rest b i) * dz f = dt f + u * dz f := by
  simp only [free_eq, sub_mul, add_assoc, add_sub_cancel]

/-- Continuation of incoming error driven by cut times its free derivative. -/
def launch (f : Lanelet) :=
  mask * f - roll b i (maskDot * f)
end

def Drive.ride (d : Drive) (j : Push) : Bulk :=
  fun b i => roll b i (d.2 j b i)

namespace Wind

variable [Nominal] [Green] (w : Wind) (d : Drive)

def startSeed : Seed :=
  fun j b i => launch b i (w.β j b i)

def testSeed : Seed :=
  Seed.mk
    (fun b i => w.ground b i +
      (w.startSeed .m b i - dz (d.ride .fluxZ b i) - da (d.ride .fluxA b i)))
    (nominal.u + (w.startSeed .u + d.ride .u))
    (w.startSeed .l + d.ride .l)
    (w.startSeed .wx + d.ride .wx)
    (1 + (w.startSeed .wa + d.ride .wa))

/-- Trial profile with new anchor. -/
def preview : ProfileData :=
  (w.front, green d.1, w.testSeed d)

end Wind

/-! ## Forcings -/

namespace ProfileData

variable [Vacuum] (p : ProfileData) (b : Block) (i : Strip)

/-- Advection correction to the free derivative. -/
def adv (u : Lanelet) :=
  (p.u b i - rest b i) * dz u + p.v b i * da u

omit [Vacuum] in
theorem free_plus (f) :
    free b i f + p.adv b i f = p.D b i f := by
  simp only [adv, D, ← add_assoc, free_add]

/-- Pressure gradient in layer coordinates (likewise pa). -/
def pz :=
  inject (gz (p.pressure .inner)) + dz (mount p.g b i)

def pa :=
  inject (da (p.pressure .inner)) + da (mount p.g b i)

/-- RHS so that the equation would read free u = kickU,
and similarly with the other components. -/
def kickU :=
  p.forceZ b i - (p.adv b i (p.u b i) + p.pz b i + p.net b i * dz (p.Y b i))

def kickL :=
  p.forceA b i - (p.adv b i (p.l b i) + p.pa b i + p.net b i * da (p.Y b i))

def kickX :=
  p.along b i (p.u b i) - p.adv b i (p.wx b i)

def kickA :=
  p.along b i (p.v b i) - p.adv b i (p.wa b i)

end ProfileData

def Drive.masked (d : Drive) : Drive :=
  (cut * d.1, fun j b i => mask * d.2 j b i)

variable [Nominal]

namespace Wind

variable [Vacuum] [Green] (w : Wind)

def drift (p : ProfileData) (b : Block) (i : Strip) :=
  p.m b i * (p.u b i - rest b i) - w.ground b i * (nominal.u b i - rest b i)

/-- Forces to drive the correction to nominal, before imposing the
incoming condition. -/
def fire (p : ProfileData) : Drive :=
  (elastic p.X - p.gap, fun
    | .u => fun b i => p.kickU b i - free b i (nominal.u b i)
    | .l => p.kickL
    | .wx => p.kickX
    | .wa => p.kickA
    | .fluxZ => w.drift p
    | .fluxA => fun b i => p.m b i * p.v b i)

/-- Fixed point equation: d = update d.

This subtraction keeps the forcing zero on the seam. It propagates
equation defects only up to the cutoff. -/
def update (d : Drive) :=
  w.fire (w.preview d) - (w.fire w.old).masked

end Wind

/-! ## Trial bounds

The main estimates apply both to `old` data and all previews from
inputs in the box. Here is the common set of input bounds.
-/

/-- Bond of estimates covering old and preview. -/
structure Bond (w : Wind) (p : ProfileData) where
  /-- Anchored mass term, either β itself or its launch. -/
  start : Bulk
  fluxZ : Bulk
  fluxA : Bulk
  good : w.Good
  anchor : p.anchor.Good
  real : star p = p
  mass (b i) : p.m b i = w.ground b i +
    (start b i - dz (fluxZ b i) - da (fluxA b i))
  wall {x} : x ∈ win.slab.dom → WallPaid target p.X x
  paid_start (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (start b i) (launchWeight b i x.1.1 x.2)
  /-- Option of a smaller allowance (for current estimates on `old`). -/
  fund : 𝓡 → ℝ
  room (t) : scalePowerNorm (-0.00024) ≤ fund t ∧ fund t ≤ μ t
  paid_fluxZ (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (fluxZ b i) (fluxCost (fund x.1.1.1) b i x.1.1 x.2)
  paid_fluxA (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (fluxA b i) (fluxCost (fund x.1.1.1) b i x.1.1 x.2)
  du (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (p.u b i - nominal.u b i) (velCost (fund x.1.1.1) b i x.1.1.1)
  l (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (p.l b i) (velDue b i x.1.1.1)
  wx (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (p.wx b i) (threadDue b i x.1.1.1)
  dwa (b i) {x} : x ∈ win.slab.qSlab.dom →
    Pays (memBox b i x) (p.wa b i - 1) (threadDue b i x.1.1.1)

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
