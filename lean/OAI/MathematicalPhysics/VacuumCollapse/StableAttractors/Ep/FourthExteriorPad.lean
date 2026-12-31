module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.SeedData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Working data for exterior continuation (Launchpad)

`ReadyX` lists the input we need from Outer. It's designed for an
exact solution on `work 20` of the reduced system with scale feedback;
instead of directly requiring that, we ask for properties that pass
to extensions and for the collar equation with local settings.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Cyl Cyl.Stow Set

/-- Rescaled metric (ten components), reduction settings, sharp log scale
(time-only), average rate of decrease of this log scale. -/
structure PadX where
  g : TenF
  p : Settings
  sharp : ℝ → ℝ
  rate : ℝ

variable [Epoch]

section
variable [Cur]

/-- Sharp log on both cylinders. -/
def PadX.log (p : PadX) (s : Side) (x : X 4) :=
  p.sharp (-ell s x)

/-- Local settings, for both cylinders; no channels.
Shared with `Candidate` exterior settings. -/
def PadX.par (p : PadX) (s : Side) : Settings where
  ell := p.log s
  Lambda := 0
  conn := (station.par s).conn
  T := (station.par s).T
  b := (station.par s).b
  f := 0
  gauge := []
  constraint := []
  cap := []
  scale := []

/-- Interior law, including feedback channels. -/
abbrev PadX.law (p : PadX) :=
  p.p.repeated 0 T

/-- Working data at fixed index. -/
structure PadFacts (p : PadX) : Prop where
  periodic : p.p.Periodic T
  cap : p.p.cap = []
  f : p.p.f = 0
  reg : p.p.RegBase ⊤ (tube 1)
  channels : ∃ d > 0, p.p.Channels ⊤ (interior (work 20) ∩ {x | x 0 ∈ Ioo 0 T}) d
  ends : p.p.ScaleEnds 0 T
  time : ∀ c ∈ p.p.scale, TimeOnly c.act
  compat : Compatible p.p (station.par .outer)
  sharp_reg : COn ⊤ p.sharp Set.univ
  sharp_shift (t : ℝ) : p.sharp (t + T) = p.sharp t - p.rate * T
  rate_pos : 0 < p.rate
  per : Periodic p.g T
  working : Working p.p p.g (work 20) T J
  collar (x : X 4) : x ∈ work 20 → 2 ≤ startX .inner x →
    (p.par .inner).base.F p.g x = 0
  /-- Requirements on any regular metric agreeing on `work 20`:
  reproduction of the sharp log; equation in core; law local in
  collar; auxiliary data comparison in core (for damping). -/
  extend (g' : TenF) : Periodic g' T → COn 2 g' (tube 1) → EqOn g' p.g (work 20) →
    EqOn (p.log .inner) (p.p.actual g') (tube 1 ∩ {x | x 0 ∈ Icc 0 T}) ∧
    (∀ x ∈ interior (work 20), p.law.F g' x = 0) ∧
    (∀ x ∈ tube 1, 2 ≤ startX .inner x →
      p.law.F g' x = (p.par .inner).base.F g' x ∧
      (p.law.freeze g').a x = (p.par .inner).base.a x) ∧
    (∀ x ∈ interior (work 20),
      ‖(p.law.freeze g').a x - Region.interior.aux x‖ ≤ H.val ^ (-(keepX : ℝ)))

end

/-- Includes high-power accuracies for both metric and sharp log derivative. -/
structure ReadyX (p : ℋ PadX) : Prop where
  facts : Ev (PadFacts p)
  agree : (View.of H (work 20)).Low lowX (-(lowX : ℝ)) (p.g - gStar)
  slow : (View.all H ℝ).Low lowX (-(lowX : ℝ)) (fun t => deriv p.sharp t + 1)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
