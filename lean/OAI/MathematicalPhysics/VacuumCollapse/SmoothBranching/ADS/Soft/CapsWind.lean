module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics

/-!
# Soft argument on the long cylinder

Interface for using the soft estimates in the reversal (ADS ysoft and ydegree).

A trajectory supplies certain expansion knobs (`control`), a
terminal wave `ψ` to be measured, and a wave `y` remaining
after the harder part is removed, with the same measurement.
Both the packets driving `y` and the residual after this removal
must meet certain specifications. See `SoftWind`.

Packets:
* an incoming force near the launch; its odd part is approximately
  given by `aux`, a force from specific linear knob perturbations;
* soft response to an incoming hard-wave density
  (angular forcing `rain` on the early windows).

Residual: a negative-power gain in a weak sense (`Weak`),
supplemented by some initial positive-norm control
with a sufficiently small power loss (`Bootstrap`).

Result `WindAPI`: sharper energy control (at terminal zeros)
and calibration for the shooting argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Ultra Micro Years Action Wave.WStable
open scoped FastInstances FastInstances.Normed

/-! ## Packets -/

class Aux [Dial] where
  aux [UIdx] : Launch.Axle → Wave

export Aux (aux)

/-- (Signed) angular density. -/
abbrev Dens := S2 → ℝ

/-- Response to a windowed angular density. -/
class Rain where
  rainfall [UIdx] [Horizon] : (ℝ → Dens) → Wave

export Rain (rainfall)

/-- Angular pulse with unit window profile. -/
def pulse (j : ℕ) (ρ : Dens) (t : ℝ) (n : S2) : ℝ :=
  w (t - date j) * ρ n

def rain [Rain] [UIdx] [Horizon] (j : ℕ) (ρ : Dens) : Wave :=
  rainfall (pulse j ρ)

/-- Probe-density scale. -/
class Indicator where
  scaleReading [UIdx] : ℝ

export Indicator (scaleReading)

variable [Request] [Design]

/-! ## Terminal mask -/

/-- A mask keeping only low frequencies, also projecting
to positive mirror parity. -/
def mask [Moment] : COp WaveIx WaveIx :=
  spectralCut (fun _ k n => |tau k| ≤ mid ^ 2 ∧ n ≤ mid ^ 2) ⊚ wallPart

variable [Scene]

class MaskOK [Dial] [Needle] : Prop where
  eq : Ev (∀ t x y, mask x = mask y → dialRead t x = dialRead t y)

/-! ## Soft trajectory -/

class IndicatorOK [Indicator] : Prop where
  upper : scaleReading ≲[puff] 1
  lower : 1 ≲[puff] scaleReading

structure Spray (ρ : Hy Dens) : Prop where
  jets (n : Hy S2) : AllJetAt puff 1 (ρ ∘ sph.toSph) n.1

variable [Pace] [Kit]

structure Bootstrap [Span] (y : Hy Wave) : Prop where
  bound (i : HPane) :
    wgt i * Front.X opPath (Wide i y) ≲[faint] m * N ^ (eps / 100)
  tails (i : HPane) :
    Ev (foldTime (mark i) ∉ hearth) → Moot (wgt i • pane i y)

def Weak [Span] (e : Hy Wave) : Prop :=
  ∀ (i : HPane) (t : Hy Wave),
    Full t → OBall coarse (full 8) t 1 → Near t i → Ev (Front.X opPath t ≤ 1) →
    wgt i * ‖pair t e‖ ≲[faint] m * N ^ (-eps / 20)

variable [Dial] [Paint] [Needle] [Fleet] [Indicator] [Aux] [Rain]

section
variable [Voyage] [Shot] [Span]

/-- Input for the soft argument. -/
structure SoftWindAux (ψ y fin : Hy Wave) (ρ : Hy Dens) : Prop where
  y_score : Score 0.2 y
  y_boot : Bootstrap y
  terminal : Ev (dialRead tT ψ = dialRead tT y)
  fin_score : Score 0.2 fin
  fin_near : Near fin 0
  fin_cost : OBall mist 1 fin m
  fin_odd : ∃ q : ℝ, 0 < q ∧
    OBall puff 1 (oddPart (fin - aux (Launch.amp control))) (m + M ^ q * ‖Launch.amp control‖)
  spray : Spray ρ
  dry : Ev (tT ≠ fullT) → Ev (ρ = 0)
  probe : target = flagship → Ev (control.1 = 1 ∧ control.2.2.2 = 0) →
    ∀ k : ℝ, Ev (∀ n : S2,
      |(ρ n - ρ (-n)) / 2 - scaleReading * palette.mix control.2.2.1 (n.1 2 / belt)| ≤
        d ^ k * |scaleReading|)
  equation : Weak (opPi y - fin - ∑ j ∈ Finset.Ico 10 pulseDay, rain j ρ)

def SoftWind (ψ y : Hy Wave) : Prop :=
  ∃ (fin : Hy Wave) (ρ : Hy Dens), SoftWindAux ψ y fin ρ

end

/-! ## Output -/

class WindAPI [Key] : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] {ψ y : Hy Wave} :
    SoftWind ψ y → Ev (dialRead tT ψ = 0) →
    ∀ i : HPane, wgt i * wnorm 1 (pane i y) ≲[mist] m
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] {ψ y : Hy Wave} :
    SoftWind ψ y → Ev (control.1 = 0) →
    Ev (‖(m / M)⁻¹ • dialRead tT ψ - control.2.1‖ < 1)
  knob [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] {ψ y : Hy Wave} :
    SoftWind ψ y → Ev (dialRead tT ψ = 0) →
    Ev (‖control.2.1‖ < 1)
  cap [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] {ψ y : Hy Wave} :
    SoftWind ψ y → Ev (dialRead tT ψ = 0) →
    target = flagship → Ev (control.1 = 1 ∧ control.2.2.2 = 0) →
    Ev (‖control.2.2.1 + aimKey control.2.1‖ < 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
