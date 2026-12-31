module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Duty
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# On readings in the exterior

For exterior continuation (Hn). Integrating by parts on the sensor side,
we get Lipschitz control of the environment in terms of small **values**
(even L²), not requiring small derivatives. On bounded-C¹ sets, for
the clipped equations. Similarly we estimate a Taylor remainder between
two different perturbations, paying derivative-norm radius times value
distance.

Here we give the API of estimates specialized for decks.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.Ultra Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Deck

variable (d : Deck)

/-- Just the first variation of the environment, independent of ξ. -/
abbrev de (u v : State) (η : Dial) :=
  (clip d.γ).denvξ (d.scene 0) u v η

def Senses (u : State) : Prop :=
  ∀ z ∈ d.active, ContDiffAt ℝ 1 u.uncurry z

/-- Value bound hypothesis, in either L∞ or slice L². -/
def Quiet (B : Hy ℝ) (v : Hy State) : Prop :=
  (∀ z : Hy Sp, Ev (z ∈ d.active) → ‖v.uncurry z‖ ≲ B) ∨
    v ≲g[d.sl] B

abbrev lag (ξ : Dial) (u v : State) := ((clip d.γ).delay (d.scene ξ) u).act v

def Caught (v : State) (t : ℝ) : Prop :=
  ∀ s ∈ Icc (slabNo d.setup.span t * d.setup.span) t,
    ∀ y ∈ d.center, ContDiffAt ℝ 1 v.uncurry (tx s y)

structure Cable (b : ℕ) : Prop where
  env_profile (ξ u) : Profile (↑(b-1)) (d.env ξ u)
  de_profile (u v η) : Profile (↑(b-1)) (d.de u v η)
  env_per {ξ u} (hξ : d.setup.Valid d.P ξ)
    (hu : Shifts d.active (tx d.P 0) u.uncurry) :
    Function.Periodic (d.env ξ u) d.P
  de_per {u v : State} {η : Dial} (hη : d.setup.Valid d.P η)
    (hu : Shifts d.active (tx d.P 0) u.uncurry)
    (hv : Shifts d.active (tx d.P 0) v.uncurry) :
    Function.Periodic (d.de u v η) d.P
  env_congr (ξ) {u v : State} (h : EqOn u.uncurry v.uncurry d.active) :
    d.env ξ u = d.env ξ v
  de_congr {u u' v v' : State} (hu : EqOn u.uncurry u'.uncurry d.active)
    (hv : EqOn v.uncurry v'.uncurry d.active) (η) :
    d.de u v η = d.de u' v' η
  env_collar (ξ u) {z : Sp} (hz : sp z ∈ cube)
    (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.env ξ u).uncurry z = (d.scene 0).envBase.uncurry z
  de_collar (u v η) {z : Sp} (hz : sp z ∈ cube)
    (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.de u v η).uncurry z = 0

  de_add {u v w : State} (hu : d.Senses u) (hv : d.Senses v) (hw : d.Senses w)
    (η η') :
    d.de u (v+w) (η+η') = d.de u v η + d.de u w η'
  de_smul (u v : State) (η : Dial) (r : ℝ) :
    d.de u (r • v) (r • η) = r • d.de u v η

  env_jb {ξ : Hy Dial} {u : Hy State}
    (hξ : ξ ≲g[slotsGauge] 1)
    (hu : JB d.active 1 1 u.uncurry) :
    JB univ (b-1) 1 (d.env ξ u).uncurry
  de_jb {u v : Hy State} {η : Hy Dial} {B : Hy ℝ}
    (hu : JB d.active 1 1 u.uncurry)
    (hv : Ev (d.Senses v))
    (hq : d.Quiet B v)
    (hη : η ≲g[slotsGauge] B) :
    JB univ (b-1) B (d.de u v η).uncurry
  de_lip {u w v : Hy State} {ε B : Hy ℝ}
    (hu : JB d.active 1 1 u.uncurry)
    (hw : JB d.active 1 1 w.uncurry)
    (he : JB d.active 1 ε (u-w).uncurry)
    (hv : Ev (d.Senses v))
    (hq : d.Quiet B v)
    (η : Hy Dial) :
    JB univ (b-1) (ε * B) (d.de u v η - d.de w v η).uncurry
  secant {w u v : Hy State} {ε B : Hy ℝ}
    (hw : JB d.active 1 1 w.uncurry)
    (he : ε ≲ 1)
    (hu : JB d.active 1 ε (u-w).uncurry)
    (hv : JB d.active 1 ε (v-w).uncurry)
    (hq : d.Quiet B (v-u))
    (ξ η : Hy Dial) :
    JB univ (b-1) (ε * B)
      (d.env η v - d.env ξ u - d.de w (v-u) (η-ξ)).uncurry
  lip {ξ η : Hy Dial} {u v : Hy State} {B : Hy ℝ}
    (hu : JB d.active 1 1 u.uncurry)
    (hv : JB d.active 1 1 v.uncurry)
    (hq : d.Quiet B (v-u))
    (hξη : η - ξ ≲g[slotsGauge] B) :
    JB univ (b-1) B (d.env η v - d.env ξ u).uncurry
  mixed {w u v : Hy State} {ε δ : Hy ℝ}
    (hw : JB d.active 1 1 w.uncurry)
    (hu : JB d.active 1 ε u.uncurry) (hε : ε ≲ 1)
    (hv : JB d.active 1 δ v.uncurry) (hδ : δ ≲ 1)
    (ξ η ζ : Hy Dial) :
    JB univ (b-1) (ε * δ)
      (d.env (ξ+η+ζ) (w+u+v) - d.env (ξ+η) (w+u) - d.env (ξ+ζ) (w+v) + d.env ξ w).uncurry

  delay_cont (ξ v) {u : State} (hu : ContDiff ℝ 1 u.uncurry) :
    Continuous (d.lag ξ u v).uncurry
  delay_collar (ξ u v) {z : Sp} (hz : sp z ∈ cube)
    (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.lag ξ u v).uncurry z = 0
  delay_add (ξ) {u v w t} (hu : ContDiff ℝ 1 u.uncurry)
    (hv : d.Caught v t) (hw : d.Caught w t) :
    d.lag ξ u (v+w) t = d.lag ξ u v t + d.lag ξ u w t
  delay_smul (ξ u v) (r : ℝ) :
    d.lag ξ u (r • v) = r • d.lag ξ u v

  delay {ξ : Hy Dial} {u v : Hy State} {t a B : Hy ℝ}
    (hξ : ξ ≲g[slotsGauge] 1)
    (hu : JB univ 1 1 u.uncurry)
    (ha : Ev (a ≤ slabNo d.setup.span t * d.setup.span))
    (hv : Ev (∀ s ∈ Icc a t, ∀ y ∈ d.center, ContDiffAt ℝ 1 v.uncurry (tx s y)))
    (hb : Function.uncurry v ≲g[Gauge.L2
      ((volume.restrict (Icc a t)).prod (volume.restrict d.center))] B)
    (x : Hy (V 3)) :
    ‖((clip d.γ).delay (d.scene ξ) u).act v t x‖ ≲ B

end Deck

class CableAPI : Prop where
  cable {d : Deck} {q b : ℕ} (h : d.Firm q b) : d.Cable b

namespace Deck.Firm

export CableAPI (cable)
end Deck.Firm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
