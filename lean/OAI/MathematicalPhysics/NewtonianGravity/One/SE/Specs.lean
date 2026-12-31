module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Launch
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Ul
open scoped Gauge

namespace SE

open Site
variable [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}

/-- Two gauges: the finer `f` governs the motion analysis near the flight horizon.
The coarser `g` is the one at which SD will be invoked.

* `L`: spatial scale and time horizon
* `B`: a priori velocity tolerance
* `X`: spacing at launch; `X/B` for the velocity tests
-/
structure Context where
  f : Gauge (Ul ℝ)
  g : Gauge (Ul ℝ)
  fg : f ≤ g
  L : Ul ℝ
  L_pos : 0 < L
  large : 1 ≺⟦g⟧ L
  log_le : log L ≼⟦g⟧ 1
  B : Ul ℝ
  B_pos : 0 < B
  B_big : 1 ≺₀ B
  B_le : B ≼⟦f⟧ 1
  X : Ul ℝ
  X_pos : 0 < X
  X_big : 1 ≺⟦f⟧ X
  X_le : X ≼⟦g⟧ 1

/-- We assume some control already available throughout the arc:
a velocity ceiling at separation `2 (X/B)`, and third-mode exclusion
within the radius scale. -/
structure Stage (c : Context) (traj : UArc m d) : Prop where
  centered : traj.Centered
  energy : traj.energy ≺⟦c.g⟧ 1
  cap {t} (ht : t ∈ traj.I) {S} (hs : USep (traj.q t) (2 * (c.X / c.B)) S) :
    un (m.uc S (traj.v t)) ≼₀ c.B
  modes {t} (ht : t ∈ traj.I) (hr : traj.R t ≼⟦c.f⟧ c.L) : TwoModes m Bool c.g (traj.q t)
  flight : SD.Flight c.g c.L traj
  flight_rev : SD.Flight c.g c.L traj.reverse

/-- The launch conditions going into SE. The siblings can be binary+single
or two singles. -/
structure Seed (c : Context) (traj : UArc m d) (a : Ul ℝ)
    (s : Sites m Bool) : Prop extends Stage c traj where
  mem : a ∈ traj.I
  radial : ∀ t ∈ traj.I, 0 ≤ m.uRS (traj.z t)
  initial : un (traj.v traj.lo) ≺⟦c.f⟧ 1
  earlier {t} (ht : t ∈ traj.I) (hta : t < a) {S} (hs : USep (traj.q t) c.X S) :
    un (m.uc S (traj.v t)) ≺₀ 1
  radius : traj.R a ≍⟦c.f⟧ c.L
  gap : un (s.uY (traj.q a)) ≍₀ c.X
  binary : un (s.ux (traj.q a)) ≼⟦c.f⟧ 1
  outward : 0 ≤ inn (s.uY (traj.q a)) (s.uY (traj.v a))
  bounded : un (s.uY (traj.v a)) ≼₀ 1
  speed : un (s.uY (traj.v a)) ≍⟦c.f⟧ 1
  rest (i) : un (s.upos (out i) (traj.v a)) ≺₀ 1

/-- Protection after launch.

* For infinitesimal relative speed, *all* separated-subset velocity tests are infinitesimal
  through the horizon; meanwhile, expansion at the launch speed persists on this interval.
* For noninfinitesimal speed we control *all* remaining time.
-/
structure Protection (c : Context) (traj : UArc m d) (a : Ul ℝ)
    (s : Sites m Bool) : Prop where
  expansion {t} (ht : t ∈ traj.I) (hat : a ≤ t) (dt : t - a ≼⟦c.f⟧ c.L) :
    (t - a) * un (s.uY (traj.v a)) ≼₀ traj.R t
  slow (h : un (s.uY (traj.v a)) ≺₀ 1) {t} (ht : t ∈ traj.I) (hat : a ≤ t)
      (dt : t - a ≼⟦c.f⟧ c.L) {S} (hs : USep (traj.q t) (c.X / c.B) S) :
    un (m.uc S (traj.v t)) ≺₀ 1
  fast (h : 1 ≼₀ un (s.uY (traj.v a))) {t} (ht : t ∈ traj.I) (hat : a ≤ t)
      {S} (hs : USep (traj.q t) (c.X / c.B) S) :
    un (m.uc S (traj.v t)) ≼₀ 1

/-! Rules for estimates. -/

@[scoped trop_rule] lemma fg_rule (c : Context) :
    Trop.CmpRule c.f c.g (c.f ≤ c.g) := c.fg

@[scoped trop_rule] lemma L_rule (c : Context) :
    Trop.Rule c.L (0 < c.L ∧ 1 ≺⟦c.g⟧ c.L) := ⟨c.L_pos, c.large⟩

@[scoped trop_rule] lemma X_rule (c : Context) :
    Trop.Rule c.X (0 < c.X ∧ 1 ≺⟦c.f⟧ c.X ∧ c.X ≼⟦c.g⟧ 1) :=
  ⟨c.X_pos, c.X_big, c.X_le⟩

@[scoped trop_rule] lemma B_rule (c : Context) :
    Trop.Rule c.B (0 < c.B ∧ 1 ≺₀ c.B ∧ c.B ≼⟦c.f⟧ 1) :=
  ⟨c.B_pos, c.B_big, c.B_le⟩

end SE
end OAI.MathematicalPhysics.NewtonianGravity.One
