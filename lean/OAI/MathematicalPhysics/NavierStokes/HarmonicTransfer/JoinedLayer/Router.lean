module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Control
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Request
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.JoinedLayer

open Analysis.AsymptoticField ThroughLayer
open scoped FastCol FastVJet FastControl FastPack

variable [Scale] [p : Params] [Capacity]

/-! ## Prompts -/

/-- How to compute the goal tweak, a modification of nominal
output in the regular channel to deliver the current program.
Like that program, this depends only on `Control`, not on any
setting of the two-way port dials. -/
class Router where
  tweak : Control → Cap.Goal

section

variable [Router]

/-- Tweak fits the target constraints, with analytic dependence. -/
class RouterLaw : Prop where
  valid : ∀ c ∈ controlBox, TargetFits (Router.tweak c)
  rig : RigOn Router.tweak controlBox

/-- Solver prompt at trial dials. -/
def Both.prompt (q : Both) : Prompt := ((q.2.slow, Router.tweak q.1), q.2.fast)

/-- Solver prompt after two-way port match. -/
abbrev Inner.prompt [Inner] (c : Control) := (Inner.pair c).prompt

/-- Solver prompt for the actual layer. -/
abbrev Final.prompt [Inner] [Final] := Final.pair.prompt

variable [RouterLaw]

theorem Both.prompt_ok {q} (h : q ∈ bothSet) : q.prompt.OK :=
  ⟨h.2.slow, RouterLaw.valid _ h.1, h.2.fast⟩

theorem Both.prompt_rig : RigOn Both.prompt bothSet := by
  intro q hq h
  exact (hq.snd.fst.prodMk (RouterLaw.rig hq.fst fun z hz => (h z hz).1)).prodMk hq.snd.snd

variable [Inner] [InnerLaw]

theorem Inner.prompt_ok {c} (h : c ∈ controlBox) : (prompt c).OK :=
  Both.prompt_ok (InnerLaw.valid h)

theorem Inner.prompt_rig : RigOn prompt controlBox :=
  Both.prompt_rig.comp InnerLaw.rig InnerLaw.valid

end

/-! ## Seasons -/

abbrev passengerRadius : ℝ := Real.exp (-p.B 260.5)

/-- Restored seam data as function of outer dials and stress. -/
class Passenger where
  input : Control → 𝓡 → Tip.Input

variable [Passenger]

/-- Validity on the smaller box, including passing plot families. -/
class PassengerLaw [Tip.FeedPlan] : Prop where
  valid (s) (hs : s ∈ smallerBox) (σ) (hσ : ‖σ‖ ≤ passengerRadius) :
    (Passenger.input s σ).Valid Tip.entrance
  stress (s) (hs : s ∈ smallerBox) (σ) (hσ : ‖σ‖ ≤ passengerRadius) :
    (Passenger.input s σ).stress = σ
  plot {s σ} (es : Disc s) (hs : ∀ z, ‖z‖ < 1 → s z ∈ smallerBox)
    (eσ : Disc σ) (hσ : ∀ z, ‖z‖ < 1 → ‖σ z‖ ≤ passengerRadius) :
    Tip.Input.Plot (fun z => Passenger.input (s z) (σ z))

variable [Tip.Rigging]

/-- After tuning at stress zero, the same trim used at all stresses. -/
def Passenger.season (s : Control) : Tip.Season :=
  ⟨input s, Tip.tune (input s 0)⟩

/-- Season for the actual layer. -/
abbrev Final.season [Final] := Passenger.season Final.control

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
