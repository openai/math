module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Main

open Analysis.AsymptoticField StableCascade Program LocalizedVorticity Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-- Sharp annulus, covering the exterior reserve shell in Minus. -/
def fringe : Set AsymptoticVector3 :=
    {x | ‖TwoRegionControl.rSide‖ < ‖x‖ ∧ ‖x‖ ≤ TwoRegionControl.e 219.1}

/-- Exterior protection in Minus, including proximity to a twist. -/
structure Frilled (a b : 𝓡) (u : Wave 2) (m : AsymptoticSynthesis.Travel) : Prop
    extends AsymptoticSynthesis.Request (p.S 145.2) (TwoRegionControl.power 218.5) m where
  rest {t} : t ∉ Ioo a b → m.f t = id
  det (t x) : (jacobianWithin univ (m.f t) x).det = 1
  wave (t) : ∀ x ∈ fringe, VJet.ceval (u t) x = m.v t x
  radial (t x) : ‖clen (m.f t x) - clen x‖ ≤ (TwoRegionControl.e 145.75)⁻¹
  twist (t) : ∃ k : 𝓡, ∀ x ∈ fringe,
    JetBound (closedBall 0 (TwoRegionControl.e 219.1)⁻¹)
      (AsymptoticSynthesis.twist k) x (TwoRegionControl.e 219.1) ∧
    JetBound (closedBall 0 (TwoRegionControl.e 145.76)⁻¹)
      (m.f t - AsymptoticSynthesis.twist k) x (TwoRegionControl.e 145.75)⁻¹

/-- After payment, obtain a sharp command with representatives for replay.
Exterior protection effectively follows a much cheaper motion than the one
paid for (e.g. returns exactly to identity). -/
def Flare (core rate : ℚ) (vest : 𝓡 → 𝓡 → Wave 2 → Prop) (s : RepresentativeSequence ControlBudget) : Prop :=
  ∀ {a b : RepresentativeSequence ℝ} {a₀ b₀ : 𝓡}
    {u : RepresentativeSequence (ℝ → R3 → R3)}, Represents a a₀ → Represents b b₀ →
    (Ev i, 0 ≤ a i ∧ b i ≤ 1 ∧ (s i).Paid (a i) (b i) (u i)) →
    ∃ (w : RepresentativeSequence SeedWave) (v : Wave 2),
      (Ev i, (s i).PaidBy (a i) (b i) (u i) (w i).V ∧
        (w i).Nice (scalePower (p.S core) i) (scalePower (p.S 218.5) i)
          (scalePower (p.S rate) i) (a i) (b i)) ∧
      Emits w v ∧ TwoRegionControl.Active a₀ b₀ v (TwoRegionControl.e rate) ∧ vest a₀ b₀ v

abbrev MainFlare := Flare 219.5 212 Guard.Vest

abbrev MinusFlare := Flare 219 145.2 (fun a b v => ∃ m, Frilled a b v m)

end StableCascade.Main

namespace StableCascade.MemoryGeometry
open Analysis.AsymptoticField

/-- Extraction license for both chamber supplies. -/
class Rental.Shines [Params] [Scale] [Rental] : Prop where
  minus : Main.MinusFlare (fun i => (Rental.caps .late i).pay)
  main : Main.MainFlare (fun i => (Rental.caps .early i).pay)

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
