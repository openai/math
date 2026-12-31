module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PolarDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule


open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard

open AsymptoticField Set
open scoped FastCol

section
variable [Scale] [p : Params]

/-- Full life with start postponed until after ramp. -/
def life : Set 𝓡 := Icc (-1) Slot.last

/-- Our time when the child begins its life. -/
def switchTime : 𝓡 := Slot.phi (-1)

/-- Velocity field, curried to match the Trail API. -/
abbrev Wind := 𝓡 → AsymptoticVector3 → AsymptoticVector3

abbrev rfLog : ℝ := p.S 1180

/-- Inscribed-ball radius in aperture units (here a power rather than a log power). -/
abbrev rf : 𝓡 := cpowN (-rfLog)

abbrev dRad : 𝓡 := ns (p.S 232)

def arena : Set AsymptoticVector3 := {x | area (Rc⁻¹ • x) ≤ 1 / 2 - kd⁻¹ ^ 2 / 500 ∧
  ‖(Rc⁻¹ • x) 2‖ ≤ ‖J‖ ^ 3}

abbrev large (i : ℚ) : ℝ := Real.exp (p.B i)
abbrev micro (i : ℚ) : ℝ := Real.exp (-p.B i)
abbrev logCost (i : ℚ) : ℝ := Real.exp (p.S i)

/-- Stay within a strict sub-cabin. -/
abbrev smallRad : ℝ := Real.exp (Ex.Rc - p.S 1059)

/-! ## Timing and chamber radii -/

/-- The minus-chamber guard span. -/
def sStart : 𝓡 := 0.020
def sEnd : 𝓡 := 0.055
def sSpan : Set 𝓡 := Icc sStart sEnd

/-- Main-chamber landing. -/
def dStart : 𝓡 := 0.130
def dSpan : Set 𝓡 := Icc dStart Slot.last

/-- Return pocket. -/
def eSpan : Set 𝓡 := Icc TwoRegionControl.tBack Slot.last

abbrev sRad : 𝓡 := TwoRegionControl.rSide * TwoRegionControl.width (-100)

/-- After coarse parking: a modest workspace sufficient to observe
the combined effect of all the packing operations. -/
abbrev workRad : ℝ := scalePowerNorm (Ex.ap - 0.6 * Ex.side)

end

/-! ## Shared data for exterior estimates -/

/-- Reference slot velocity. -/
class Keel [Scale] where
  v : Wind

/-- Positions allowed in the pocket at the end of plus. -/
class Patch [Scale] where
  allowed : AsymptoticVector3 → Prop

/-- Film-hit predicate used from acceleration onward. -/
class Film [Scale] where
  atTime : 𝓡 → Set AsymptoticVector3

/-- Goal region at acceleration entry. -/
class Aim [Scale] where
  cone : AsymptoticVector3 → Prop

/-! ## Time inequalities -/

open TwoRegionControl

variable [Scale]

lemma gap_lt_sStart : tGap < sStart := by norm_num [tGap, sStart]
lemma sStart_lt_sEnd : sStart < sEnd := by norm_num [sStart, sEnd]
lemma sEnd_lt_load : sEnd < tLoad := by norm_num [sEnd, tLoad]
lemma turn_lt_dStart : tTurn < dStart := by norm_num [tTurn, dStart]
lemma dStart_lt_reset : dStart < tReset := by norm_num [dStart, tReset]

lemma load_lt_dStart : tLoad < dStart := watch.load_turn.trans turn_lt_dStart
lemma sEnd_lt_dStart : sEnd < dStart := sEnd_lt_load.trans load_lt_dStart

lemma sStart_pos : 0 < sStart :=
  ((enter_pos.trans enter_lt_unpack).trans unpack_lt_gap).trans gap_lt_sStart
lemma dStart_pos : 0 < dStart := watch.load_pos.trans load_lt_dStart

lemma dStart_lt_back [Params] : dStart < tBack := dStart_lt_reset.trans watch.reset_back

lemma neg_one_lt_sStart : -1 < sStart :=
  (neg_lt_zero.mpr zero_lt_one).trans sStart_pos

lemma neg_one_lt_dStart : -1 < dStart :=
  (neg_lt_zero.mpr zero_lt_one).trans dStart_pos

lemma switchTime_lt_one : switchTime < 1 :=
  Slot.phi_zero ▸ Slot.phi_strictMono (neg_lt_zero.mpr zero_lt_one)

lemma norm_time_le_one {s : 𝓡} (h : s ∈ life) : ‖s‖ ≤ 1 := by
  rw [← norm_abs_eq_norm, ← Slot.norm_last]
  exact AsymptoticField.norm_mono (abs_nonneg _) (abs_le.mpr
    ⟨(neg_le_neg Slot.one_lt_last.le).trans h.1, h.2⟩)

lemma clock_span {a b : 𝓡} (ha : a ∈ life) (hb : b ∈ life) : ‖a - b‖ ≤ 1 :=
  um_sub (norm_time_le_one ha) (norm_time_le_one hb)

-- Also provide representatives with shorter decimal literals.

lemma sStart_represents : Represents (fun _ => 0.02) sStart := by
  rw [show sStart = 0.02 by norm_num [sStart]]
  exact Represents.ofScientific ..

lemma dStart_represents : Represents (fun _ => 0.13) dStart := by
  rw [show dStart = 0.13 by norm_num [dStart]]
  exact Represents.ofScientific ..

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
