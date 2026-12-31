module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Control
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Signal

/-!
# Layout of the prescribed regular command

The program $P$ of Paper II (A17): a trial program, given outer trial
dials (`JoinedLayer.Control`). Here are its properties needed to demand
the corresponding regular jet in matching, and its exact values on
the stages after the CW windows.

See also `HarmonicTransfer.Schedule` (`Wave`, `Playable`, `Near`), and `HarmonicTransfer.IntroTransferNominal`
for the decomposition into data fixed before the command rule, and
instructions obtained with a given rule in the transfer theorem.

Times are slot times. The program speaks in the large matching degree
and at normalization radius `Rc`; individual pieces can have lower
degrees and radius 1.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale] [Params]

/-! ## Two short pieces -/

namespace Tip
open Program

/-- Command for the Tip stage of packing. In slot units as-is; accepts trim adjustments. -/
class Cmd where
  wave : Ctrl → Wave 2

class CmdLaw [Cmd] : Prop where
  active {u : Ctrl} : u.Good → TwoRegionControl.Active 0.37 Slot.flip
    (Cmd.wave u) (TwoRegionControl.e 212)
  near {u : Ctrl} : u.Good → ∀ t, ‖Cmd.wave u t - Cmd.wave 0 t‖ ≤ tolerance ^ 2
  rig (t) : RigOn (fun u => Cmd.wave u t) {u | u.Good}

end Tip

namespace FoldingLayer
open Program

/-- Command for the Fold stage of packing. In slot units as-is. -/
class Cmd where
  wave : Wave 2

class CmdLaw [Cmd] : Prop where
  active : TwoRegionControl.Active Slot.flip ChargingGeometry.entry Cmd.wave (TwoRegionControl.e 175)

end FoldingLayer

namespace Program

open VJet
open scoped FastVJet

/-! ## Raising and renormalizing -/

variable {d e : ℕ}

/-- Promote a radius-1 jet by increasing degree and changing to program normalization. -/
def enlarge (d e : ℕ) : Col (VJet d) →L[𝓡] Col (VJet e) :=
  (ccut e).comp (cscale Rc)

theorem eval_enlarge [HarmColShift] (h : d ≤ e) (j : Col (VJet d)) (x) :
    ceval (enlarge d e j) (Rc⁻¹ • x) = ceval j x := by
  change ceval (ccut e (cscale Rc j)) _ = _
  rw [ceval_ccut _ h, ceval_cscale, smul_inv_smul₀ (cpowN_pos _).ne']

theorem norm_enlarge [HarmColShift] (d e) :
    ‖enlarge d e‖ ≤ max 1 ‖Rc‖ ^ d := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ccut_le _ _)).trans (norm_cscale_le _ _)

/-! ## Parts shared with nominal data -/

open Transfer JoinedLayer BufferedCylinder Set

variable [Capacity]

/-- Early reference including exact launch, program, shutter.
The continuation after the aperture window also has a reference
program, the `afterRun` of the transfer problem. -/
class Reference [Nominal] [Signal] : Prop where
  launch : Nominal.launch = Signal.launch
  main : Nominal.main = Signal.before
  fade : Nominal.fade = Signal.shutter
  dip : Nominal.dip = Signal.dip

/-- String modulation formula. -/
class Excursions [Nominal] [Signal] [Percent] : Prop where
  gamma (s) : Nominal.gamma s = 1 - Signal.dip s * Percent.frac

class OnShore [Nominal] [Return.Site] : Prop where
  shore : Nominal.shore = Return.Site.shore

/-! ## Whole program -/

/-- The prescription as function of the trial dials.

Recording this as data lets solvers use it without referring directly
to the nominal data or rule from which it derives. -/
class Script where
  port : Control → Wave degree

export Script (port)

variable [Script]

/-- Command velocity in slot units, evaluated in space as for `Slot.regField`. -/
def play (c : Control) (s) (x) := ceval (port c s) (Rc⁻¹ • x)

/-- Size, variation, timing, analytic dependence on the trial dials. -/
class Sound : Prop where
  playable {c} : c ∈ controlBox → Playable (port c)
  near {c} : c ∈ controlBox → Near (port c) (port 0)
  early {c s} : c ∈ controlBox → s ≤ TwoRegionControl.tEnter → port c s = 0
  late {c s} : c ∈ controlBox → 0.75 ≤ s → port c s = 0
  rig (s) : RigOn (fun c => port c s) controlBox

/-- Split between rule-window pulse (base response plus knob variation)
and after-pulses (the remainder of RT, then Tip, Fold and acceleration;
responding to the trim). -/
class Programmed [Nominal] [Commission] : Prop where
  eq (c) : port c = c.lead + Nominal.afterRun c.trim

/-! ## After-pulses

Command velocity on each stage, including tiny collars at finite endpoints.
-/

class OnRT [Signal] : Prop where
  eq {c s} : c ∈ controlBox → s ∈ HyperfiniteJoining.stage TwoRegionControl.tBack tEnd →
    play c s = ceval (Signal.after s)

class OnTip [Tip.Cmd] : Prop where
  eq {c s} : c ∈ controlBox → s ∈ HyperfiniteJoining.stage tEnd Slot.flip →
    play c s = ceval (Tip.Cmd.wave c.trim s)

class OnFold [FoldingLayer.Cmd] : Prop where
  eq {c s} : c ∈ controlBox → s ∈ HyperfiniteJoining.stage Slot.flip ChargingGeometry.entry →
    play c s = ceval (FoldingLayer.Cmd.wave s)

class OnAccel [MovingLoop.Wind] : Prop where
  eq {c s} : c ∈ controlBox → s ∈ ChamberSolution.after ChargingGeometry.entry →
    play c s = cgrad univ (fun x => MovingLoop.potential (s, x))

end Program
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
