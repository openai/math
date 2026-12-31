module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Correction
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction

/-!
# A matching game for laser correction

See Hm4. Here we ask for an auxiliary equation on Banach parameters,
producing genuine stations at its roots. We ask for a quantitative
surjectivity criterion at centers, and include box estimates so the root
solver can be followed along first-derivative families.

The intended game:
* use knobs (field-code change, slot frame-normalization change, page
  controls);
* recalibrate a trial field by regular columns before doing a period fit;
* score the field-code defect of that fit, the recalibration knob, and
  the rate defect.
A root means the total field restored by the period fit equals the trial
field, actually solving the reduced equation with the input source.

In particular the center being a solution doesn't mean it already solves
the homogeneous equation: it may be playing with a negligible source,
and the game will also be played with source zero.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast Topology

abbrev Move := (Codec.X × Frame.Rates) × Codec.X

abbrev Score (r : Gear.Rack) := Codec.X × (r.nodes → ℝ) × Frame.Rates

/-- Input size and domain. -/
def level (θ : Turf) (P R : ℝ) : Gauge (Band θ) :=
  Gauge.both ((Ground.Iso (θ.sound - 100) univ).pullOn
      (fun b => Function.Periodic b.u P ∧ b.u.Per univ) Band.u)
   (.both ((Page.gauge (fret θ)).pullOn (fun b => Function.support b.page ⊆ Page.box R)
      Band.page)
   (.both ((Gauge.ofNorm.cube θ.pitch univ).pull Band.slots)
    ((Ground.Iso (θ.S + 7000 * θ.B) univ).pullOn
      (fun b => Function.Periodic b.source P ∧ b.source.Per univ) Band.source)))

structure Game (θ : Turf) (r : Gear.Rack) where
  score : Band θ → Move → Score r
  result : Band θ → Move → Band θ

variable {θ : Turf} {r : Gear.Rack}

/-- Box-playing regime local to a center. -/
structure Patch (P R : ℝ) (center : Hy (Band θ)) (B : Hy Ultra.Box)
    (b : HC (Band θ)) (x : HC Move) : Prop where
  dim : Ev (B.dim ≤ 4)
  inputs : b ≲g[pulse.poly, (level θ P R).box B] 1
  moves : x ≲g[pulse.poly, Gauge.ofNorm.box B] 1
  close (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) →
    vertex s b - center ≺₀g[pulse.poly, level θ P R] 1
  tiny (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → ‖vertex s x‖ ≺₀[pulse.poly] 1

variable [Cusp.Engine]

structure Good (τ : Take θ) (R : ℝ) (center : Hy (Band θ)) (k : Hy Cord)
    (g : Hy (Game θ r)) : Prop where
  plays : Ev (g.score center 0 = 0 ∧ g.result center 0 = center)
  score {B : Hy Ultra.Box} {b : HC (Band θ)} {x : HC Move} : Patch τ.P R center B b x →
    g.score b x ≲g[pulse.poly, Gauge.ofNorm.box B] 1
  root {b : Hy (Band θ)} {x : Hy Move} :
    b - center ≺₀g[pulse.poly, level θ τ.P R] 1 →
    ‖x‖ ≺₀[pulse.poly] 1 → Ev (g.score b x = 0) →
    Ev (let c := g.result b x
        c.source = b.source ∧ c.page = b.page + k x.2 ∧
        (c.take τ).tune r = 0 ∧ (c.take τ).Playing b.source)
  like {b : Hy (Band θ)} {x : Hy Move} :
    b - center ≺₀g[pulse.poly, level θ τ.P R] 1 →
    ‖x‖ ≺₀[pulse.poly] 1 → Ev (g.score b x = 0) →
    Cusp.Like univ ((g.result b x).take τ).tip τ.tip
  bright {B : Hy Ultra.Box} {b : HC (Band θ)} {x : HC Move} : Patch τ.P R center B b x →
    Ev (B.At (g.score b x = 0)) →
    ((g.result b x).take τ).image ≲g[pulse.poly, (Take.brightness θ).box B] 1
  /-- Approximate loading as fine as desired at polynomial scale. -/
  load (y : Hy (Score r)) (ε : Hy ℝ) :
    ‖y‖ ≲[pulse.poly] 1 → Ev (0 < ε) → ε⁻¹ ≲[pulse.poly] 1 →
    ∃ x : Hy Move, ‖x‖ ≲[pulse.poly] 1 ∧ Ev (‖fderiv ℝ (g.score center) 0 x - y‖ ≤ ε)

/-- For recognizing velocity plays it suffices to have some Lipschitz
control also at the remainder level. We ask for a pointwise version
here, along a single curve. -/
structure Exit (τ : Take θ) (R : ℝ) (z : ℝ → Band θ) (v : Band θ) : Prop where
  pos : 0 < R
  plays : ∀ᶠ t in 𝓝 (0 : ℝ),
    ((z t).take τ).On ∧ Function.support (z t).page ⊆ Page.box R
  source : v.source = 0
  page : Function.support v.page ⊆ Page.box R
  mem_u : (Ground.Iso (θ.S - 100) univ).mem v.u
  mem_slots : (Gauge.ofNorm.cube θ.pitch univ).mem v.slots
  slope_u :
    (Ground.Iso (θ.S - 100) univ).Tendsto
      (fun t => t⁻¹ • ((z t).u - (z 0).u)) (𝓝[≠] (0 : ℝ)) v.u
  slope_slots :
    (Gauge.ofNorm.cube θ.pitch univ).Tendsto
      (fun t => t⁻¹ • ((z t).slots - (z 0).slots)) (𝓝[≠] (0 : ℝ)) v.slots
  slope_page :
    (Page.gauge (fret θ)).Tendsto
      (fun t => t⁻¹ • ((z t).page - (z 0).page)) (𝓝[≠] (0 : ℝ)) v.page
  lip : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
    Take.brightness θ (((z t).take τ).image - ((z 0).take τ).image) (C * ‖t‖)

class GameAPI [Keys] [Tracks] : Prop where
  valid (θ : Turf) (P R : ℝ) : (level θ P R).Valid
  playable {e : Cal.Env} {τ : Take e.θ} {r : Gear.Rack} {R : ℝ}
    {k : Hy Cord} {p : Hy Props} {a : Arc e (Band e.θ)} :
    Contest τ r R k p a →
    ∃ g : Hy (Game e.θ r), ∀ x : Hy (Cue e), Ev (‖x‖ < 5) → Good τ R (a.fn x) k g
  loop {θ : Turf} {τ : Take θ} {R : ℝ} {z : ℝ → Band θ} {v : Band θ} :
    Exit τ R z v → ((z 0).take τ).Loop v.tape v.song

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction
