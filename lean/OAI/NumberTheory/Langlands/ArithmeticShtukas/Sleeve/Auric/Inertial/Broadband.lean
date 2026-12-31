module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Spy

/-! Widening gives broadband compatibility of pulse taps. -/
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

variable {x : Auric K S A U} (X : x.Inertial) {d : ℕ} (f : x.Pole d)

variable [GammaWidthLaw]
variable [PricingAPI] [FundingAPI] [ComparisonAPI]
  [CanvasLaw] [Test.OperatorLaw] [Test.PianoLaw]

theorem broadband (u : ℚ) : X.Tapped (X.waveT f.rods u) where
  ping w := X.ship.ping w (f.wave w u)
  bounded w := by
    obtain ⟨_, c, _⟩ := shared X f.rods w
    exact c.bounded u
  tack {v w} h V := by
    obtain ⟨_, _, both⟩ := X.ship.both v w
    obtain ⟨i⟩ := x.x.glance_square U x.F x.m h both _ (f.sampled v w _)
      (f.wave w u).2 (f.wave v u).2 ((X.ship.sweet v).ready .direct)
      ((X.ship.sweet w).ready .direct)
    exact ⟨i.symm.app V⟩
