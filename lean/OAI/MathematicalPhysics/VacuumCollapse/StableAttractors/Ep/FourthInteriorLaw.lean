module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs

/-!
# The interior feedback law after tuning (EBoard)

The reduced equation with finite impulse response and scale feedback.
Variations are provided with an **independent** amplitude M per epoch for the
scale bump; in the actual linear equation this will be set to the reading.
These are formal variations; e.g. `varF h M` coincides with the linearization
formula `law.linF gStar h` for `M = scaleCoeff h`, in the good regime (see
`TunedAt` in Sixth.Channels.Tuned).

See Wave.Einstein (Equation, Settings, Linear) for the general framework.
The operator `law.F` on metrics defined by this choice of settings and law
is *without* slot injection. For the nominal linear inversion problem,
which *includes* injection, see Interior.Nominal; for its mixed estimates
we'll also need the formal Hessian (Engine.CrossDefs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch] [Cur]

/-- Settings, with one epoch's channels. Log scale bias compensates for the
nominal scale reading (see Third.Packet.Hum and Sixth.Channels.Tuned). -/
def settings : Settings :=
  { station.par .inner with
    ell := fun x => (station.par .inner).ell x + scaleBias (scaleCoeff gStar 0) (x 0)
    scale := [scaleCh] }

/-- Reduced equation law on the full axis. -/
def law : Law := settings.repeated 0 Δ

/-- Settings after freezing all readings on the nominal metric. -/
def frozenStar : Frozen := law.freeze gStar

/-- Nominal jet for the local equation: metric 2-jet plus setting data. -/
def jetStar : X 4 → Inp ℝ := frozenStar.input gStar

/-- FIR response into the auxiliary fields, not including scale. -/
def gaugeMap (h : TenF) : AuxF :=
  responseRep 0 Δ (station.par .inner).auxCh h

/-- First variation of the auxiliary fields. The scale variable is
independent (actual scale variable: `scaleCoeff h`). -/
def varA (h : TenF) (M : ℤ → ℝ) : AuxF :=
  gaugeMap h + scaleAux M

/-- First variation of the gauge constraint. -/
def varC (h : TenF) (M : ℤ → ℝ) : VecF :=
  frozenStar.varC gStar ⟨varA h M, 0, 0⟩ h

/-- First variation of the settings including the readings. -/
def varFreeze (h : TenF) (M : ℤ → ℝ) : Frozen :=
  ⟨varA h M, 0, -(law.ic (varC h M))⟩

/-- First variation of the jet. -/
def varJet (h : TenF) (M : ℤ → ℝ) : X 4 → Inp ℝ :=
  (varFreeze h M).input h

/-- First variation of the acceleration residual. -/
def varF (h : TenF) (M : ℤ → ℝ) : TenF :=
  frozenStar.varF gStar (varFreeze h M) h

/-- Variation along `(z,M)` of the frozen local linearized operator:
the base jet varies via `varJet`, but the argument h enters as a variation
of the metric only, not settings. -/
def varD (z : TenF) (M : ℤ → ℝ) (h : TenF) (x : X 4) : Ten ℝ :=
  (jetStar x).hessF (varJet z M x) ((0 : Frozen).input h x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
