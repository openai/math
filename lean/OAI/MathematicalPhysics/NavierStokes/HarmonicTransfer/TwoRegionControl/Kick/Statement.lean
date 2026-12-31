module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
public import OAI.Analysis.AsymptoticField.Flow.Definition


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Kick

open Program Analysis.AsymptoticField
open scoped FastCol FastVJet

variable [Scale]

abbrev I : Set 𝓡 := Icc 0 1

/-- Result of playback on [0,1], as a transitory correction to
trajectories in a reference velocity field. -/
structure Post (v w P : Wind) (U : Set AsymptoticVector3) (R : ℝ) : Prop where
  ni : NearlyInternalOn (uncurry P) (I ×ˢ U)
  reg (t) (ht : t ∈ I) : RegularOn (P t) U
  jet (t) (ht : t ∈ I) (x) (hx : x ∈ U) :
    JetBound (closedBall 0 R⁻¹) (P t) x 1
  det (t) (ht : t ∈ I) (x) (hx : x ∈ U) : (jacobianWithin univ (P t) x).det = 1
  tracks {J : Set 𝓡} : J ⊆ I → J.OrdConnected →
    ∀ x, MapsTo x J U → CTraj v x J →
      CTraj w (fun t => P t (x t)) J
  start : EqOn (P 0) id U
  finish : EqOn (P 1) id U
  lip (t) (ht : t ∈ I) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    ‖P t x - P t y‖ ≤ R * ‖x - y‖
  co (t) (ht : t ∈ I) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    ‖x - y‖ ≤ R * ‖P t x - P t y‖

variable [Params]

/-- Options for input rate L and spatial cost R in the resulting postmap.
Command costs are separate. -/
def Rates (L R : ℝ) : Prop :=
  (L = e 211 ∧ R = e 205) ∨ (L = e 183 ∧ R = e 181)

abbrev minusBall : Set AsymptoticVector3 := closedBall 0 1
abbrev plusBall : Set AsymptoticVector3 := closedBall 0 (wi 0.4)

/-- Rate-independent extra excursion control in minus. -/
structure MinusSize (P : Wind) : Prop where
  lower : ∀ t ∈ I, ∀ x ∈ minusBall, ‖x‖ ≤ max ‖P t x‖ (e 211)⁻¹
  upper : ∀ t ∈ I, ∀ x ∈ minusBall, ‖P t x‖ ≤ max ‖x‖ (e 211)⁻¹

def PlusSize (P : Wind) : Prop :=
  ∀ t ∈ I, ∀ x ∈ plusBall, ‖P t x‖ ≤ wi 0.3

/-- Velocity in units of length r, arbitrary center, time normalized to [0,1];
for a low-degree command in slot coordinates (normalized on radius one). -/
def minusVel (a z r : 𝓡) (p₀ : AsymptoticVector3) (c : Wave 2) : Wind := fun t x =>
  (z - a) • r⁻¹ • VJet.ceval (c (tick a z t)) (p₀ + r • x)

/-- Effective velocity on side: interpolated command plus background.
Here c is the side low-degree command in slot time but side space units. -/
def plusVel [Capacity] (i : Interp) (a z : 𝓡) (c : Wave 2) (b : Wind) : Wind := fun t x =>
  (z - a) • i.velocity 0 c b (tick a z t) x

/-- Rule on a minus window [a,z]. -/
structure Minus (a z r : 𝓡) (p₀ : AsymptoticVector3) (L R : ℝ) where
  control : Wind → Wave 2
  active {v} : Motor v L L → Active a z (control v) (e 175)
  post {v} : Motor v L L → ∃ P,
    Post v (minusVel a z r p₀ (control v)) P minusBall R ∧ MinusSize P
  lip {v v' D} : Motor v L L → Motor v' L L →
    (∀ t x, ‖v t x - v' t x‖ ≤ D) →
    ∀ t, ‖control v t - control v' t‖ ≤ e 175 * D
  disc (v : 𝓡 → Wind) :
    (∀ w, ‖w‖ < 1 → Motor (v w) L L) → (∀ t x, Disc (fun w => v w t x)) →
    ∀ t, Disc (fun w => control (v w) t)

/-- Rule on a plus window [a,z]. -/
structure Plus [Capacity] (i : Interp) (a z : 𝓡) (L R : ℝ) where
  control : Wind → Wind → Wave 2
  active {b v} : Breeze b → Motor v L L → Active a z (control b v) (e 175)
  post {b v} : Breeze b → Motor v L L → ∃ P,
    Post v (plusVel i a z (control b v) b) P plusBall R ∧ PlusSize P
  lip {b b' v v' D} : Breeze b → Motor v L L → Breeze b' → Motor v' L L →
    BreezeDist b b' D → (∀ t x, ‖v t x - v' t x‖ ≤ D) →
    ∀ t, ‖control b v t - control b' v' t‖ ≤ e 175 * D
  disc (b v : 𝓡 → Wind) :
    (∀ w, ‖w‖ < 1 → Breeze (b w)) → BreezeDisc b →
    (∀ w, ‖w‖ < 1 → Motor (v w) L L) → (∀ t x, Disc (fun w => v w t x)) →
    ∀ t, Disc (fun w => control (b w) (v w) t)

class API : Prop where
  minus {a z r p₀ L R} : Rates L R →
    a < z → (e 184)⁻¹ ≤ ‖z - a‖ → 1 ≤ ‖r‖ → ‖r‖ ≤ e 184 → ‖p₀‖ ≤ ‖r‖ →
    Nonempty (Minus a z r p₀ L R)
  plus [Capacity] (i : Interp) {a z L R} : Rates L R →
    a < z → (e 184)⁻¹ ≤ ‖z - a‖ → Icc a z ⊆ swTime →
    Nonempty (Plus i a z L R)

end HarmonicTransfer.TwoRegionControl.Kick

end

end OAI.MathematicalPhysics.NavierStokes
