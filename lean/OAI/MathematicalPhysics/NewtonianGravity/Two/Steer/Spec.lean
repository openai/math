module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Probe
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ExitSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Steer

open Euler Filter

/-- Outcomes at one setup. -/
structure Ready (T : Setup) (K : Set ℝ) : Prop where
  good : T.Good
  steer : Frame.CanSteer T
  exit : T.Exit K
  detect : T.Detect
  saddle : Density.Saddle T

/-- Outcomes at a station, including setup results. -/
structure Results (S : Station) (σs : ℕ → ℝ) (K : Set ℝ) : Prop where
  good : S.Good
  para : S.main.IsPara
  small : SmallSpin σs
  late : J.Late S (Wedge.frame S.m) σs
  relay : S.Relay σs
  twist : Density.TwistInput S σs
  exit : S.UniformExit K σs
  ready : ∀ᶠ R in atTop, ∀ᶠ n in atTop, Ready (S.setup (σs n) R) K

/-- Existence of steering data with either terminal wall allowed and the
positive speeds in a given compact set. -/
structure Spec : Prop where
  results : ∀ m : Wedge, m.Ordered → ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 →
    ∃ H σs, Results ⟨m, -1/2, H⟩ σs K
  probe : Density.ProbeSpec

end OAI.MathematicalPhysics.NewtonianGravity.Two.Steer
