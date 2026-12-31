module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysRedshift

-- internal

/-!
# Frequency rates and bend tracking by coarse scanner
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Ep (K κ)
open Real (exp)
local notation "sceneI" => Region.interior.scene
local notation "sceneA" => Region.annulus.scene
local notation "sceneX" => Region.exterior.scene

/--
Core conclusions of ERays.4 after nominal placement.

* Inner-cylinder frequencies redshift at the sharp rate in free propagation.
  With turns, the delay is bounded by one wire duration.
* In the annulus, paths are short. In the outer cylinder frequencies blueshift.
* Travel between bend events preserves frequency exponent and
  obeys wire timing exactly (for events, not perturbed endpoints).
* Departure from printing causes strict power loss on paths of positive
  normalized duration.

Duration normalized by log K: `K.Mag T (exp (y.t - x.t))`.
-/
class Rates [Epoch] : Prop where
  reg (R : Region) : Regular R.scene

  free {x y : ℋ Node} {T : ℝ} (h : PFree sceneI x y)
      (ht : K.Mag T (exp (y.t - x.t))) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ -(κ + 0.03 * κ ^ 2) * T ≤ m ∧ m ≤ -κ * T

  interior {x y : ℋ Node} {T : ℝ} (h : PReach sceneI x y)
      (ht : K.Mag T (exp (y.t - x.t))) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ -(κ + 0.03 * κ ^ 2) * T ≤ m ∧
      m ≤ -κ * max 0 (T - 2.06 * Ep.b)

  annulus {x y : ℋ Node} (h : PReach sceneA x y) :
    K.Mag 0 (exp (y.t - x.t)) ∧ K.Mag 0 (y.freq / x.freq)

  exterior :
    ∃ l > 0.001 * κ, ∃ u < 0.02 * κ, ∀ {x y : ℋ Node} {T : ℝ},
      PReach sceneX x y → K.Mag T (exp (y.t - x.t)) →
      ∃ m, K.Mag m (y.freq / x.freq) ∧ l * T ≤ m ∧ m ≤ u * T

  remaining {b : ℋ Bend} (hb : Ev (b ∈ Ep.bends)) :
    ∃ T ∈ Set.Icc 0 (2.06 * Ep.b), K.Mag T (exp b.remaining)

  exit {x y : ℋ Node} {b : ℋ Bend} (h : PFree sceneI x y)
      (hb : Ev (b ∈ Ep.bends)) (hx : ¬ K.Lo 0 (x.pt - b.pt)) :
    ordinary.Dom (y.t - x.t) 1

  bends {x y : ℋ Node} {b b' : ℋ Bend} (h : PReach sceneI x y)
      (hb : Ev (b ∈ Ep.bends)) (hb' : Ev (b' ∈ Ep.bends))
      (hx : ¬ K.Lo 0 (x.pt - b.pt)) (hy : ¬ K.Lo 0 (y.pt - b'.pt)) :
    K.Mag 0 (y.freq / x.freq) ∧ Ev (b.t ≤ b'.t ∧ b.t + b.remaining = b'.t + b'.remaining)

  departure {x y : ℋ Node} {t : ℋ ℝ} {T : ℝ} (h : PReach sceneI x y)
      (hx : ¬ K.Lo 0 (x.pt - Ep.station.mark.x t))
      (hT : 0 < T) (ht : K.Mag T (exp (y.t - x.t))) :
    ¬ K.Lo 0 (y.freq / x.freq)

theorem rates : Usually Rates := /-impl-/ by
  refine Usually.mono AtlasDay.usually ?_
  intro _ h
  exact {
    reg := Stage.regular
    free := fun p t => Stage.free p t
    interior := AtlasDay.interior
    annulus := Stage.annulus
    exterior := Stage.exterior
    remaining := AtlasDay.remaining
    exit := AtlasDay.exit_bend
    bends := AtlasDay.between
    departure := AtlasDay.departure
  }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
