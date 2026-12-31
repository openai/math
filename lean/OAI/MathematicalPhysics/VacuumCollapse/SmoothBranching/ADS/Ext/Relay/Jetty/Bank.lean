module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks.Banks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Waste banks in the relay

Geometry contract for waste routing in the stationary solves
(ADS rgeo, rell), prior to dealing with the probe conditions. At dawn we
have the inner apertures, indexed by stage, where the solve commits to
maintaining the equation. In renewal we use a band. A main task is
to fit banks to these requirements without hindering the routes to
waste. Paths used in the construction must have clearance; in
particular for renewal the world-scale clearance has to persist despite
new small scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

/-- Dawn commitment region (stage `j`). As footprint score
use the merged one, including the short chords. -/
def Admit [Zoom] (h : Hall K) (d : D.Dial K)
    (thru : ℤ → KV 4 → K) (upper : Set (KV 4)) (j : Year.Rank) : Set (KV 4) :=
  {x | x ∈ upper ∨ (h.off x ≤ 0.8 ∧ -0.001 * d.Ldiam ≤ h.level x ∧
    (thru ((j.val : ℤ) - 1) x ≤ 17.5 ∨ (h.level x ≤ 2.1 * d.Ldiam ∧ ¬ d.Admit h.ann 240 x)))}

open Room Room.Station Room.Banks Canals Stage

variable [Request] [Design] [Forecast] [Block]

/-- Angular strip near the end of the polar pipe. -/
def strip (p : Pipe) : Set (KV 4) :=
  {x | x ∈ p.rect 0.222 0.664 ∧ 0.642 * p.p * AxK.srad x ≤ AxK.cylrad x}

variable [Backdrop] [Silo.Vista]

/-- A dawn bank: off the commitment region, with routes even
from the given tapers and from an exit strip for the polar valve. -/
structure Bond (h : Hall K) (commit taper : Year.Rank → Set (KV 4))
    (pipe : Pipe) (d : Banks.Dawn) : Prop where
  clear {j} : j ≤ 9 → commit j ⊆ (hull (d.S j))ᶜ
  buried {x} : x ∈ hull d.B →
    h.level x ≤ -0.9 * (h.ann.a * h.ann.wide) ∨ 1.2 ≤ h.off x
  starts : hull (Function.support dawnGround.S) ⊆ d.route 0
  ends {j k} : j ≤ k → k ≤ 9 → taper j ⊆ d.route k
  exit : strip pipe ⊆ d.route 9
  pipe_ok : pipe.Sound
  sound (p : ℕ → Probes) :
    (∀ i ≤ opening.N, p (i+1) ⊆ p i) →
    (∀ i ≤ opening.N + 1,
      TrackBasin dawnGroundK.h (p i) (Ell.tieLoss * clearanceFee) (hull (d.S 9)) (hull d.B)) →
    d.Sound p

variable [Script] [Bell] [AlmanacTables] [Zoom]
  [Desk] [Desk.Compact] [Scenario]

/-- Band for renewal (requested solve region `X`, waste reservoirs `S`). -/
def bands (X : ℝ → Set (KV 4)) (S : ℝ → Hy (Set (V 4))) : Bands :=
  ⟨7.8, 8, X, S⟩

open Stage.Scenario in
/-- Availability of a bank on the renewal band. -/
def BandBond (X : ℝ → Set (KV 4)) : Prop :=
  ∃ S, ∀ p : ℕ → Probes,
    (∀ i ≤ renewal.N, p (i+1) ⊆ p i) →
    (∀ i ≤ renewal.N + 1, ∀ a ∈ p i, ∃ w g,
      Extension ground.h (p i) a w g ∧ disc w (a 0).2 ⊆ X 7.8) →
    (bands X S).Sound p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
