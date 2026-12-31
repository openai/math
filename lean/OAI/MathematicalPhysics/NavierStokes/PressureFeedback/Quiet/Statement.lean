module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet

open Set
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

variable [Scale]

/-- The passive particles on which we cancel drift. An order ball with an
open sharp collar, so a passive perturbation of norm < 1 stays in. -/
def shelter (R : 𝓡) : Set AsymptoticVector3 :=
  {x | ‖max 0 (clen x - R)‖ < 1}

/-- Support of a target. -/
def Supported (R : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ ⦃x⦄, R < clen x → f x = x

/-- Admissible cut map for restarting the solver. -/
structure Seal (R : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  compact : Supported (4 * R) f
  safe : MapsTo f (shelter R) (shelter R)

/-- In time domain `J`, `P` plays `Q` at time `a` for duration `d`,
with a legal cut at the start. We ask for the map identity
(`Q` acts in physical space) and also rescaling of the commands. -/
structure Plays (R : 𝓡) (J : Set 𝓡) (P Q : Play) (a d : 𝓡) : Prop where
  pos : 0 < d
  unit : ‖d‖ ≤ 1
  cover : MapsTo (fun t => a + d * t) (Icc 0 1) J
  seam : Seal R (P.f a)
  map ⦃t⦄ : t ∈ Icc 0 1 → P.f (a + d * t) = Q.f t ∘ P.f a
  cmd ⦃t⦄ : t ∈ Icc 0 1 → d • P.cmd (a + d * t) = Q.cmd t

/-- Particle trajectories with small feedback parameter.
`σ` is arbitrary input state (e.g., positions of advected sources). -/
structure Listener (σ : Type) where
  /-- For play, input state, feedback parameter, time, input point:
  the transported point. -/
  hear : Play → σ → 𝓡 → 𝓡 → AsymptoticVector3 → AsymptoticVector3

variable {σ : Type}

/-- Individual law on the passive ball, for an input state and a pulse.
Tracks nearly internal in time; unit regularity and Jacobian one for
the spatial endpoint map; at any time a controlled disc in feedback,
recovering the imposed motion at feedback zero. -/
structure Faithful (R : 𝓡) (L : Listener σ) (P : Play) (s : σ) : Prop where
  start ⦃η x⦄ : ‖η‖ < 1 → x ∈ shelter R → L.hear P s η 0 x = x
  time ⦃η x⦄ : ‖η‖ < 1 → x ∈ shelter R →
    NearlyInternalOn (fun t => L.hear P s η t x) (Icc 0 1)
  reg ⦃η⦄ : ‖η‖ < 1 → RegularOn (L.hear P s η 1) (shelter R)
  disc ⦃t x⦄ : t ∈ Icc 0 1 → x ∈ shelter R →
    WDisc (P.f t x) 1 (fun η => L.hear P s η t x)
  space ⦃η x⦄ : ‖η‖ < 1 → x ∈ shelter R →
    JetBound {v | ‖v‖ ≤ 1} (L.hear P s η 1) x 1
  det ⦃η x⦄ : ‖η‖ < 1 → x ∈ shelter R →
    (jacobianWithin univ (L.hear P s η 1) x).det = 1

/-- Lawful listener: faithful on all sound plays with sealed endpoints;
and detects subplays. -/
structure Listener.Laws (R : 𝓡) (W ε T : ℝ) (L : Listener σ) : Prop where
  faithful {P} : Quiet.Sound W ε T P → Seal R (P.f 1) → ∀ s, Faithful R L P s
  /-- Output at the end of the subplay can be computed by restarting:
  use current position, rescaled parameter and an updated state.
  The state change itself must be mild: on the subplay it changes
  passive outputs by at most ‖η‖ (even at parameters other than d∙η). -/
  restart {P Q a d} :
    Quiet.Sound W ε T P → Seal R (P.f 1) →
    Quiet.Sound W ε T Q → Seal R (Q.f 1) →
    Plays R (Icc 0 1) P Q a d →
    ∀ s ⦃η x⦄, ‖η‖ < 1 → x ∈ shelter R →
    ∃ s',
      L.hear P s η (a + d) x = L.hear Q s' (d * η) 1 (L.hear P s η a x) ∧
      ∀ ⦃z y⦄, ‖z‖ < 1 → y ∈ shelter R →
        ‖L.hear Q s' z 1 y - L.hear Q s z 1 y‖ ≤ ‖η‖

/-- Deterministic passive endpoint: to any lawful listener,
the drift exactly cancels. -/
def Muted (R : 𝓡) (W ε T : ℝ) (P : Play) : Prop :=
  ∀ {σ} {L : Listener σ}, Listener.Laws R W ε T L → ∀ s ⦃η x⦄,
    ‖η‖ < 1 → x ∈ shelter R → L.hear P s η 1 x = P.f 1 x

class API : Prop where
  /-- Pay an arbitrarily small loss in time budget (shrink the
  time collar/width from T₀ to T) to get muted pulses with the same
  endpoints. Works jointly over a family of pulses. -/
  decorate : ∀ [Scale] {W ε T₀ h T} {R} {P : Hyper ℕ → Play},
    Play.Budget W ε T₀ h → 0 < T → T < T₀ → 1 ≤ R → ‖R‖ ≤ 1 →
    Play.Family P univ → (∀ i, Quiet.Sound W ε T₀ (P i)) → (∀ i, Supported R ((P i).f 1)) →
    ∃ Q : Hyper ℕ → Play, Play.Family Q univ ∧
      ∀ i, Quiet.Sound W ε T (Q i) ∧ (Q i).f 1 = (P i).f 1 ∧ Muted R W ε T (Q i)

export API (decorate)

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
