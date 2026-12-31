module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Broadband

/-! Gear for a single inertial: all widths, chosen pole, probes. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG Sweep Mountain Probe
variable [U.CI] [MintLaw] [RoofLaw]

namespace Auric

namespace Inertial

variable {x : Auric K S A U} (X : x.Inertial) [PricingAPI]

structure Antenna (d : ℕ) extends x.Pole d where
  taps (u) : X.Tapped (X.waveT toPole.rods u)
  shared (w) : ∃ s, X.Shared toPole.rods w s
  rx (w) : X.Receiver (X.waveT toPole.rods) w

theorem antenna [Forge.DialLaw] [GammaWidthLaw] [FundingAPI] [ComparisonAPI]
    [CanvasLaw] [Test.OperatorLaw] [Test.PianoLaw]
    {d} (days : x.Days d) : Nonempty (X.Antenna d) := by
  obtain ⟨p⟩ := days.pole X.pos
  exact ⟨⟨p, X.broadband p, fun w => shared X p.rods w,
    fun w u => Classical.choice ((X.broadband p u).screen w)⟩⟩

namespace Antenna

variable {X} {d : ℕ} (a : X.Antenna d) (w : Width)

abbrev Γ : (X.davit w).Reading := reading (a.rx w)

lemma matte (u) : Matte (X := X) (w := w) (a.Γ w u) :=
  (a.taps u).matte _

lemma report : ∃ s : Sonar d (x.dial w), ((X.davit w).inn (a.Γ w)).Reporting s := by
  obtain ⟨s, c, _⟩ := a.shared w
  exact ⟨s, c.reporting _⟩

lemma taut {Y} (c : Cable d Y (x.dial w)) {r home ξ}
    (h : c.Taut (sonar a.rods w) r home ξ) :
    ∃ s, ((X.davit w).inn (a.Γ w)).Reporting s ∧ c.Taut s r home ξ := by
  obtain ⟨s, k, g⟩ := a.shared w
  exact ⟨s, k.reporting _, g _ h⟩
