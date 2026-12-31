module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.RedInput
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RocketStage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpoch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red

/-!
# The redshift stage

A first pulse deposits most of the mass. By waiting a log time, we arrange
that tiny variations in its amplitude are amplified to variations of the
edge at macroscopic scale. This prepares the cut from which to start the
steering train. As for the train itself we express the result by reachability:
on this cut we can approximate stationary data with a round front of tunable
radius. The cut and the preceding solution vary along the approximating
sequence. No control of derivatives is required in this sequence index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
open SmoothBranching
open Filter Topology AP AP.Scri Edge Rocket

class RedshiftAPI : Prop where
  exists_order (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
    ∀ {m}, m ∈ Red.masses → ∀ {B}, Cargo.Supply B n m →
    ∀ {η}, η ∈ Set.Ioc 0 0.00001 →
    ∀ (q : ℕ) (read : Cargo → ℝ → Tilt → Beam →ₗ[ℝ] V q),
    ∃ (s : ℕ → Stage) (A slope : ℕ → ℝ),
      Series B params k (1,0) 0.9 (fun _ => Sch.faceRest m)
        (fun z => .round (Red.radius m (η * z.1))) s ∧
      Tendsto (fun i => (s i).cargo.ε) atTop (𝓝 0) ∧
      Tendsto A atTop (𝓝 (Real.sqrt m)) ∧
      Tendsto slope atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 0 < slope i ∧ (s i).cue.IsAffine ∧
        (∀ z, read (s i).cargo (s i).cue.T (s i).cue.L ((s i).cue.S z) = 0) ∧
        ∀ᶠ z in 𝓝ˢ params, ∀ u : Q, u ≠ 0 →
          ((s i).face z).mass u = (s i).cargo.ε + (A i + slope i * z.1)^2

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
