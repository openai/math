module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Comb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge

/-!
# Real tunes and chiral states

Interface for the medium cutoff. We can encode real amplitudes by
oscillator data (active versus pullback rotation, hence the sign in
`lift_cardLie`; time orientation reversed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Tune Ultra ZoomCalc Pack
open scoped InnerProductSpace FastInstances FastInstances.Euclidean

class PianoTheory : Prop where
  data_J [Request] [Design] [Moment] (v : Tune) : (data (J v)).1 = -Complex.I • (data v).1
  data_rev [Request] [Design] [Moment] (v : Tune) : data (rev v) = (data v).flip
  state_data [Request] [Design] [Moment] (v : Tune) : (data v).State
  inner_data [Request] [Design] [Moment] {v v' : Tune} :
    real v → real v' → ⟪v, v'⟫_ℂ = ((2 * (ip2 (data v).1 (data v').1).re : ℝ) : ℂ)
  lift_cardLie [Request] [Design] [Block] {v : ∀ [UIdx], Tune} {y : WallOsc}
      {t : K} {T : Hy ℝ} {w : Fin 3 → K} {W : Hy (V 3)} :
    Ev (real v) → RapLift y (data v).1 → Reads t T → Reads w W →
      RapLift (KC.I • (t • wEnergy y + wAng w y)) (data (cardLie T W v)).1

namespace Tune
export PianoTheory (data_J data_rev state_data inner_data lift_cardLie)

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
