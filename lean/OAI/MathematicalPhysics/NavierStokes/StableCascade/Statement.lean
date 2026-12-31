module

public import OAI.MathematicalPhysics.NavierStokes.Kato.Equation
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace StableCascade

open scoped FastVector FastLp

attribute [scoped instance] Kato.instFactOneLeThree Kato.instFactOneLeSix

export BoundedMild (velocity)

structure FirstSingularity (C : ℝ) (life : EReal) (u : ℝ → R3 → R3) (e : Event) : Prop where
  lifespan : life = e.1
  unique : ∀ x, SingularSite e.1 x u ↔ x = e.2
  envelope : Envelope C e.1 e.2 u

/-- Ball in L∞. -/
def StableInSup (ν C : ℝ) (a : Leb ⊤ R3) : Prop :=
  ∃ r > 0, ∃ e : Leb ⊤ R3 → Event,
    (∀ f : Leb ⊤ R3, Solenoidal f → ‖f - a‖ < r →
      FirstSingularity C (BoundedMild.lifespan ν f) (BoundedMild.velocity ν f) (e f)) ∧
    ∃ α > (0 : ℝ), ∃ K > 0, ∀ f g : Leb ⊤ R3, Solenoidal f → Solenoidal g →
      ‖f - a‖ < r → ‖g - a‖ < r → dist (e f) (e g) ≤ K * ‖f - g‖ ^ α

/-- Ball in H³ (with event continuity even in the uniform norm). -/
def StableInH3 (ν C : ℝ) (a : Sobolev 3 R3) : Prop :=
  ∃ r > 0, ∃ e : Sobolev 3 R3 → Event,
    (∀ f : Sobolev 3 R3, Solenoidal f → ‖f - a‖ < r →
      FirstSingularity C (SobolevSolution.lifespan ν 1 f)
        (fun t => SobolevSolution.solution ν 1 f t) (e f)) ∧
    ∃ α > (0 : ℝ), ∃ K > 0, ∀ f g : Sobolev 3 R3, Solenoidal f → Solenoidal g →
      ‖f - a‖ < r → ‖g - a‖ < r →
        dist (e f) (e g) ≤ K * ‖HartleySpace.toBoundedContinuous f -
          HartleySpace.toBoundedContinuous g‖ ^ α

/-- Ball in L³. -/
def StableInL3 (ν : ℝ) (a : Leb 3 R3) : Prop :=
  ∃ C > (0 : ℝ), ∃ r > 0, ∃ e : Leb 3 R3 → Event,
    (∀ f : Leb 3 R3, Solenoidal f → ‖f - a‖ < r →
      let T := (e f).1
      let z := (e f).2
      let u := Kato.vel ν f
      Kato.life ν f = T ∧ (∀ x, SingularSite T x u ↔ x = z) ∧
        T ∈ Icc C⁻¹ C ∧ ‖z‖ ≤ C ∧
        ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤
          C * (1 + 1 / (Real.sqrt (T - t) + ‖x - z‖) + 1 / Real.sqrt t)) ∧
    ∃ α > (0 : ℝ), ∃ K > 0, ∀ f g : Leb 3 R3, Solenoidal f → Solenoidal g →
      ‖f - a‖ < r → ‖g - a‖ < r → dist (e f) (e g) ≤ K * ‖f - g‖ ^ α

/-- Stable first singularities: three balls with a common center. -/
def StableFirstSingularities : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ N : ℕ,
    ∃ (a : Sobolev 3 R3) (a' : Leb ⊤ R3) (a'' : Leb 3 R3),
      Solenoidal a ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport (a : R3 → R3) ∧
      HasVanishingMoments N a ∧ a' =ᵐ[volume] a ∧ a'' =ᵐ[volume] a ∧
      ∃ C > 0, StableInH3 ν C a ∧ StableInSup ν C a' ∧ StableInL3 ν a''

/-! ## Proof interfaces -/

/-- Uniform event estimates for all L∞ data sharing envelope constants. -/
class EventTheory : Prop where
  unique_site {ν C T : ℝ} (hν : 0 < ν) (f : Leb ⊤ R3) (life : BoundedMild.lifespan ν f = T) {z : R3}
    (h : Envelope C T z (BoundedMild.velocity ν f)) :
      ∀ x, SingularSite T x (BoundedMild.velocity ν f) ↔ x = z
  event_holder (ν C : ℝ) (hν : 0 < ν) :
    ∃ α > (0 : ℝ), ∃ K > 0, ∀ (f g : Leb ⊤ R3) (e d : Event),
      BoundedMild.lifespan ν f = e.1 → Envelope C e.1 e.2 (BoundedMild.velocity ν f) →
      BoundedMild.lifespan ν g = d.1 → Envelope C d.1 d.2 (BoundedMild.velocity ν g) →
      dist e d ≤ K * ‖f - g‖ ^ α

/-- Interface to Paper IV main theorem for building further results independently. -/
class StableSingularityTheorem : Prop where
  result : StableFirstSingularities

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
