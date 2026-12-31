module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Chronicle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Slice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate

/-!
# Sharp consequence of a physical chamber ledger

During the stage after the layer, on actual chamber runs with speed
and viscosity multiplier one. Compact (bounded support)
sharp vorticities here are those recovered from the literal fields,
not separately evolved approximations. In particular this supplies
a matched pair (actual and linearized) for real phase-space estimates
on strips.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation.Spacetime

open Set
open Analysis.AsymptoticField Main AmbientField PressureFeedback RankOneShear
open scoped FastVector FastCol

variable [Scale] [Params] [Downbeat]

abbrev lifetime := Icc Downbeat.mark Slot.last
abbrev phase := Ioo Downbeat.mark Slot.last
abbrev viscosity := cpowN (Expo.visc * -2)

section
open Slot
/-- A representative time in the actual raw remainder window. -/
structure Frame (T : RepresentativeSequence ℝ) (t : 𝓡) : Prop where
  rep : Represents T t
  inside : Ev i, T i ∈ R.rest i

variable [Downbeat.Ready] {T : RepresentativeSequence ℝ} {t : 𝓡}

lemma frame (ht : t ∈ lifetime) : ∃ T, Frame T t := by
  obtain ⟨T, h⟩ := exists_represents t
  have m := Downbeat.Ready.end_represents
  have ml : Downbeat.mark ≤ 1 := m.le Represents.one
    (Downbeat.Ready.times.mono fun _ u => u.2.trans (by norm_num))
  have q := m.max (h.min represents_physLast)
  rw [min_eq_left ht.2, max_eq_right ht.1] at q
  exact ⟨_, q, (m.lt represents_physLast (ml.trans_lt Slot.one_lt_last)).mono
    fun _ u => ⟨le_max_left .., max_le u.le (min_le_right ..)⟩⟩

lemma Frame.time (h : Frame T t) : t ∈ lifetime :=
  ⟨Downbeat.Ready.end_represents.le h.rep (h.inside.mono fun _ u => u.1),
    h.rep.le represents_physLast (h.inside.mono fun _ u => u.2)⟩

end

/-- The vorticity corresponds even through the closed lifetime. -/
structure Screen [r : Guard.Rooms]
    (w : RepresentativeSequence R.Movie) (ω : Field3) : Prop where
  slice {T t} : Represents T t → (Ev i, T i ∈ R.rest i) →
    ProbeEstimates.Slice (fun i => w i (T i)) (ω t)
  guard {t x} : t ∈ lifetime → ω t x ≠ 0 → 0.30 ≤ r.d t x

/-- The primal induced velocity is Lipschitz through the closed lifetime. -/
def Rolls (ω : Field3) : Prop :=
  ∀ ⦃t s x y⦄, t ∈ lifetime → s ∈ lifetime →
    ‖x‖ ≤ ProbeEstimates.reach → ‖y‖ ≤ ProbeEstimates.reach →
    ‖selfVel ω t x - selfVel ω s y‖ ≤ ReturnCalibration.tier 1001 * max ‖t - s‖ ‖x - y‖

variable [Screens]

/-- The selected atmosphere is used on post-layer stage (except endpoint);
viscosity constant and speed one (respectively variation zero). -/
def Shows (x : ∀ i, R.Inp i) (A : Print) (v : ℝ) : Prop :=
  Ev i, (x i).2.2 = (v, 0) ∧
    ∀ t ∈ Ico (Downbeat.stop i) (PhysicalCascade.lastTime i),
      ⇑((x i).2.1.2 t) = A.per i t

class ScreenLaw [PhysicalCascade.Almanac] [Guard.Rooms]
    [Tests.Cuts] [Cage.Cloud] : Prop where
  view {x d e j y w u f g} {A B : Print} {dial} :
    Ledger x d e j y w u f g →
    A.Seal dial → B.Tilt dial → Shows x A 1 → Shows d B 0 →
    ∃ ω η, Screen w ω ∧ Screen u η ∧ Rolls ω ∧
      Evolves phase (ReturnCalibration.tier 620) viscosity ⟨A.wind, ω, B.wind, η⟩

end StableCascade.Activation.Spacetime

end

end OAI.MathematicalPhysics.NavierStokes
