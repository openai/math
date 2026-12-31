module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics

/-!
# Probe signal in launch density

At launch, an odd belt-localized signal in the density. Cf. ADS seed
and probe construction. `Soap` specifies a strength; it is permitted
to lose powers of the belt scale to make this weak, and here in fact
it will be smaller than any power of d. `Foam` provides a uniform
error bound even relative to this weak signal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Launch Align Wave.WStable
open scoped Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Strength of a signal. -/
class Soap [Request] [Design] [Scene] where
  fluorScale : Hy ℝ

export Soap (fluorScale)

/-- Density of reference launches carries the palette signal. -/
class Foam [Request] [Design] [Scene] [Dial] [Paint] [Arenas] [Flotilla] [Soap] : Prop where
  pos : Ev (0 < fluorScale)
  weak : fluorScale ≺[Budget.poly 0 d⁻¹] 1
  strength : 1 ≲[Budget.subpow 0 h⁻¹] fluorScale
  bound {p : Hy Dial.V} {s : Hy ℝ} {θ : Hy (V 3)} :
    Ev (‖p‖ ≤ 1 ∧ |s - r0| ≤ r0 / 10 ∧ rad θ = 1) →
      launchDensity (flagshipZ p) arena.fill s θ ≲ 1
  signal {p : Hy Dial.V} {s : Hy ℝ} {θ : Hy (V 3)} :
    Ev (‖p‖ ≤ 1 ∧ |s - r0| ≤ r0 / 10 ∧ rad θ = 1) →
      (launchDensity (flagshipZ p) arena.fill s θ -
        launchDensity (flagshipZ p) arena.fill s (-θ)) / 2 -
          fluorScale * Palette.mix palette p (θ 2 / belt) ≺[Budget.poly 0 d⁻¹] fluorScale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
