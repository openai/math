module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A peak for the aperture

For the full compact period the fastest mode and the slower time
and longitude modes are subject to one joint arithmetic condition.
Here we choose the limiting inclination, at which the estimate can
be imposed at all lattice indices of interest *at once*.
See ADS. The divisor bound uses only modes charging at
least one of the angles. In particular there is no minimum assumption
on the inverse period in the **choice** argument.

Through `orient` we reserve the property perpetually, so we can use the
bounds in a main year even late.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage

section
variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Harbor.Legacy]

section
variable [UIdx]

/-- In chamber units. -/
def spin (c t : ℝ) : ℝ :=
  -deriv (fun q => Harbor.Legacy.lens.freq (t,q)) c

def fast (c t : ℝ) : ℝ :=
  Harbor.Legacy.lens.freq (t,c) + c * spin c t

/-- Angular frequency in direction `(u,v)`, full-period mean. -/
def pitch (c u v : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Harbor.period, (u * fast c t + v * spin c t)) / Harbor.period

/-- A single inclination with the arithmetic bounds. -/
structure Selected (c : ℝ) : Prop where
  near : |c - 0.24| ≤ d ^ (s 292 : ℝ)
  avoids : ∀ u v w : ℤ, u ≠ 0 ∨ v ≠ 0 →
    (m / ((1+|(u:ℝ)|)*(1+|(v:ℝ)|)*(1+|(w:ℝ)|))) ^ 4 ≤
      |pitch c u v + (2 * Real.pi / Harbor.period) * w|

open Classical in
/-- Our limiting inclination. -/
def peak : ℝ :=
  if h : ∃ c, Selected c then h.choose else 0.24

structure Jewels : Prop where
  selected : Selected peak
  twist : Harbor.Legacy.RealTwist

theorem peak_near : |peak - 0.24| ≤ d ^ (s 292 : ℝ) := by
  unfold peak
  split
  · rename_i h
    exact h.choose_spec.near
  · simpa using Real.rpow_nonneg d_pos.le (s 292 : ℝ)

end

/-- Reading a peak at the current port. -/
structure Choir [Zoom] (p : Harbor.Port) (x : K) : Prop where
  read : Reads x (p.atWorld peak)
  jewels : Ev (p.atWorld Jewels)

omit [Bell] [AlmanacTables] [Harbor.Legacy] in
private theorem scale_near [UIdx] : |d ^ (s 292 : ℝ)| ≤ |(1:ℝ)| := by
  rw [abs_one, abs_of_nonneg (Real.rpow_nonneg d_pos.le _)]
  exact Real.rpow_le_one d_pos.le d_lt_one.le (Nat.cast_nonneg _)

section
variable [Zoom]

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Harbor.Legacy] [Zoom] in
private theorem everywhere (p : Harbor.Port) (P : Hy Prop) (h : ∀ [UIdx], P) :
    Ev (p.atWorld P) :=
  .of_forall (show _ from @h p.world)

def apex (p : Harbor.Port) : K := K.of (p.atWorld peak)

theorem apex_reads (p : Harbor.Port) : Reads (apex p) (p.atWorld peak) := by
  have h := everywhere p (|peak| ≤ |(2:ℝ)|) (by
    intro _
    have h := abs_le.mp peak_near
    have d := (abs_le.mp scale_near).2
    rw [abs_one] at d
    norm_num
    rw [abs_le]
    constructor
    · linarith only [h.1, d]
    · linarith only [h.2, d])
  exact ((Moderate.const 2).of_bound (.of_abs_le h)).reads

theorem apex_near (p : Harbor.Port) : |apex p - 0.24| ≤ p.pow (s 292) := by
  have h : Reads (0.24:K) 0.24 := by
    have e : K.real 0.24 = 0.24 := by norm_num [map_ofNat]
    exact e ▸ Reads.real _
  have r : Reads (p.pow (s 292)) (p.atWorld (d ^ (s 292 : ℝ))) :=
    ((Moderate.const 1).of_bound (.of_abs_le (everywhere p (|d ^ (s 292 : ℝ)| ≤ |(1:ℝ)|) scale_near))).reads
  exact ((apex_reads p).sub h).abs.le r (everywhere p (|peak - 0.24| ≤ d^(s 292 : ℝ)) peak_near)

end

class PeakTheory : Prop where
  jewels : Ev Jewels

theorem at_standard [PeakTheory] : Choir Harbor.standard (apex Harbor.standard) :=
  ⟨apex_reads _, PeakTheory.jewels⟩

end

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Harbor.Legacy]

/-- Real conditions for any world, not depending on environment or mark. -/
def orient (p : Input) : Prop :=
  letI := p.world
  Jewels

stage_ok orient

variable [Script]

open Desk in
theorem at_scenario [orient.Read] [Zoom] [Desk] [Compact] [Scenario] :
    Choir Harbor.scenario (apex Harbor.scenario) :=
  ⟨apex_reads _, Scenario.good.mono fun h => orient.Read.get _ h⟩

variable [Play] [PeakTheory]

theorem main [MainEnv] : orient.Main :=
  ⟨PeakTheory.jewels.mono fun h _ _ => h⟩

theorem disk [DiskEnv] : orient.Disk :=
  ⟨fun _ => PeakTheory.jewels.mono fun h _ _ => h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.RSky.Crystal.main SmoothBranching.ADS.Ext.RSky.Crystal.disk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal
