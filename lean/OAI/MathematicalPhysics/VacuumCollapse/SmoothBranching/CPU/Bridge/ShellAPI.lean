module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs

/-!
# Red mechanism (Cl2, V.F)

Second-order operator acting on the message amplitudes. All symbol triples
are in physical coordinates of the aligned frame, to be scaled by
the time elapsed relative to the given origin. We take the triples
**after** conjugation by the amplitude factor.

To leading order the nominal system is a transport equation with a
two-dimensional slow manifold and the remaining modes fast. This is why
we started with a scalar sender per lane but kept two receiver axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low
open scoped Matrix.Norms.Elementwise

local notation "X" => EAlg.SymIx

abbrev Symbols := Fin 3 → ℝ → WOp X X

class Motor where
  /-- Truncated nominal amplitude, in instantaneous coordinates. -/
  center : Hy (Plate → ℝ → Shell)
  /-- Nominal operator. -/
  base : Hy (Plate → Symbols)
  /-- Operator first variation in the low field. -/
  slope : Hy (Plate → Fld →ₗ[ℝ] Symbols)
  /-- Slow lift, in instantaneous coordinates. -/
  lift : Hy (Plate → ℝ → Matrix X TT ℝ)
  /-- Transport generator. -/
  conn : Hy (Plate → ℝ → Matrix X X ℝ)
  /-- Its flow (second time is initial time). -/
  flow : Hy (Plate → ℝ → ℝ → Matrix X X ℝ)

variable [Playback]

/-- Indicial operator in comoving representation. Time derivatives act
directly on messages in that representation. -/
def induce {n : Type} [Fintype n] :
    Hy (Plate → ℝ → Symbols → (ℝ → Word n) → ℝ → Word n) :=
  fun s t₀ I P t =>
    ∑ j, (I j t).scale (shift s (t₀ - t)) * iteratedDeriv j.val P t

/-- Message in a fixed origin. -/
def cam : Hy (Plate → ℝ → Shell → Shell) :=
  fun s Δ W => (rates s).moveIn Δ W

/-- Gain support condition by monomial. -/
def high : Hy (Plate → ℝ → Mono → Prop) :=
  fun s σ z => σ ≤ z.gain (rates s).weight

variable [Motor]

/-- Slow lift in a fixed origin. -/
def inj : Hy (Plate → ℝ → ℝ → Matrix X TT ℝ) :=
  fun s t₀ t => Motor.lift s t * (rates s).rot (t - t₀)

/-- The principal part: comoving derivative minus transport generator. -/
def principal : Hy (Plate → Symbols) :=
  fun s j t => if j = 0 then -WOp.C (Motor.conn s t) else if j = 1 then 1 else 0

def symbols : Hy (Plate → Fld → Symbols) :=
  fun s m => Motor.base s + Motor.slope s m

/-- Message in a fixed origin, including slot correction. -/
def head : Hy (Plate → ℝ → Low.Pair → ℝ → Shell) :=
  fun s t₀ v t => cam s (t₀ - t) (Motor.center s t + v.2 t)

attribute [irreducible] induce
variable [RedRead] [Device]

section

variable [Scale]

/-- Normalized transport. -/
structure RunsMotor (s : Hy Plate) : Prop where
  left : Ev (∀ t, RedRead.slow s t * Motor.lift s t = 1)
  continuous : Ev (Continuous (Function.uncurry (Motor.flow s)))
  identity : Ev (∀ t, Motor.flow s t t = 1)
  cocycle : Ev (∀ t u r, Motor.flow s t u * Motor.flow s u r = Motor.flow s t r)
  deriv : Ev (∀ t u, HasDerivAt (fun r => Motor.flow s r u)
    (Motor.conn s t * Motor.flow s t u) t)
  fast {t u : Hy ℝ} (ht : Ev (u ≤ t)) :
    ‖Motor.flow s t u - inj s u t * RedRead.slow s u‖ ≲[sub] Real.exp (-4 * (t-u))
  flow_jet {t u : Hy ℝ} (ht : Ev (u ≤ t)) :
    Jet 1 0 0 (Function.uncurry (Motor.flow s)) (t, u)
  slow_jet (t : Hy ℝ) : Jet (pulseJets+100) 0 0 (RedRead.slow s) t
  lift_jet (t : Hy ℝ) : Jet (pulseJets+100) 0 0 (Motor.lift s) t
  conn_jet (t : Hy ℝ) : Jet (pulseJets+100) 0 0 (Motor.conn s) t

structure Calibrated (s : Hy Plate) : Prop where
  center_depth : Ev (∀ t, (Motor.center s t).depth ≤ ellDepth)
  center_high : Ev (∀ t,
    (Motor.center s t - WOp.C (Motor.lift s t)).On (high s (0.01 * α)))
  center_jet (t : Hy ℝ) : Jet (pulseJets+100) 0 0 (Motor.center s) t
  base_depth : Ev (∀ j t, (Motor.base s j t).depth ≤ ellDepth)
  base_high : Ev (∀ j t,
    (Motor.base s j t - principal s j t).On (high s (0.01 * α)))
  base_jet (j : Hy (Fin 3)) (t : Hy ℝ) : Jet (pulseJets+100) 0 0 (Motor.base s j) t

def SlopeInput (m : Hy Fld) (a t : Hy ℝ) : Prop :=
  Std YY a ∧ Alive t ∧ ∀ u : Hy ℝ, Lim (u - t) → FldRead u a m

structure VariesAt (s : Hy Plate) (m : Hy Fld) (a t : Hy ℝ) : Prop where
  depth : Ev (∀ j, (Motor.slope s m j t).depth ≤ ellDepth)
  on : Ev (∀ j, (Motor.slope s m j t).On (high s (-1)))
  jet (j : Hy (Fin 3)) : Jet (pulseJets+100) 0 a (Motor.slope s m j) t

/-- Cost `-10` test on gauge messages, represented in destination origin.
The wake changes the indirect slot but leaves the full message invariant at
the needed precision. -/
structure WardAt (s : Hy Plate) (t₀ : Hy ℝ) (Z : Hy EndW) (t : Hy ℝ) : Prop where
  depth : Ev (((shadow s t₀ Z).2 t).depth ≤ ellDepth)
  on : Ev (((shadow s t₀ Z).2 t).On (high s (-1)))
  jet : Jet kReader 0 (-15) ((shadow s t₀ Z).2) t
  match_jet : Jet (pulseJets+10) 0 (10000 * (A : ℝ))
    (fun τ => cam s (t₀ - τ) ((shadow s t₀ Z).2 τ)
      + cam s (t₀ - τ) (Motor.center s τ) * Z) t

structure AgreesMotor (s z : Hy Plate) : Prop where
  center (t : Hy ℝ) : ‖Motor.center s t - Motor.center z t‖ ≺[powb] 1
  base (t : Hy ℝ) (j : Hy (Fin 3)) :
    ‖Motor.base s j t - Motor.base z j t‖ ≺[powb] 1
  slope {m : Hy Fld} {a t : Hy ℝ} (hm : SlopeInput m a t) (j : Hy (Fin 3)) :
    ‖Motor.slope s m j t - Motor.slope z m j t‖ ≺[powb] 1

end
class MotorOK : Prop where
  run [Scale] {s : Hy Plate} : AlivePlate s → RunsMotor s
  calibrated [Scale] {s : Hy Plate} : AlivePlate s → Calibrated s
  varies [Scale] {s : Hy Plate} {m : Hy Fld} {a t : Hy ℝ} :
    AlivePlate s → SlopeInput m a t → VariesAt s m a t
  ward [Scale] {i : Hy ℤ} {Z : Hy EndW} {t : Hy ℝ} :
    AliveStack i → Ev (WOp.glint invHalf Z = Z) → ‖Z‖ ≲[sub] hh ^ (-10 : ℝ) →
    Ev (t ∈ Set.Icc (start i - 4) (stop i + 2)) →
    WardAt (cal.labelStack i) (origin i) Z t
  agrees [Scale] {s z : Hy Plate} :
    AlivePlate s → AlivePlate z → Ev (cal.Adj s z) → AgreesMotor s z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
