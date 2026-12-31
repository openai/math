module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Exit interface for the early piece

The only genuinely escaping causal ends in the early stage are tip ends:
the others have regular endpoints on the Cauchy horizon `CH`.

We record a few features for later use in the auxiliary spacetime:

* A signal from a fixed start can't escape towards the past on early Scri.
* The whole early `CH` is physical for the *auxiliary* solution. Both
  emitters have chronological access to it.
* A causal path running to the tip can access any point of `CH` at
  the handoff seam.
* Every future-endless causal path in the retained early stage receives
  from one fixed compact set.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene

set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix

open SmoothBranching
variable (S : Scene)

/-- The strict physical early part of the retained region (before G). -/
def dawn := (S.E0 \ S.L) ∩ S.W

/-- The regular early edge of the spacetime (Cauchy horizon). -/
def CH := (closure S.E0 ∩ S.E) \ S.E0

/-- Running out through the tip. -/
def IsTip (p : ℝ → S.N) :=
  S.h.Ray S.E0 p ∧ ∀ x ∈ S.E, ¬ Tendsto p atTop (𝓝 x)

structure Morning : Prop where
  /-- From a given start one can't reach points arbitrarily early on Scri. -/
  scri (x) (hx : x ∈ S.E0) (p) :
    S.h.reverse.Ray S.E0 p →
    ¬ MapsTo p (Ici 0) (closure (S.h.future S.E0 {x}) ∩ S.scri)
  physical : S.CH ⊆ S.W
  reaches (b t) (ht : t ∈ S.I b) (x) (hx : x ∈ S.CH) :
    S.h.Chron S.A (S.emit b t) x
  compact :
    ∃ K ⊆ S.dawn, IsCompact K ∧ S.CH ⊆ S.h.chronFuture S.A K ∧
      ∀ p, S.h.Ray S.E0 p → ∃ t ≥ 0, p t ∈ S.h.chronFuture S.A K
  tip_reaches (p) (hp : S.IsTip p) :
    ∀ᶠ t in atTop, p t ∈ S.dawn ∧ ∀ x ∈ S.CH ∩ S.G, S.h.Chron S.A (p t) x
  /-- The high curvature region receives from a fixed compact. -/
  curvature :
    ∃ K ⊆ S.dawn, IsCompact K ∧ ∃ B, ∀ x ∈ S.E0 ∩ S.W, B < |S.g.kretsch x| →
      x ∈ S.h.future S.E0 K
  bound {K} (hk : IsCompact K) (hk' : K ⊆ S.E0) :
    ∃ B, ∀ x ∈ K ∩ S.W, |S.g.kretsch x| ≤ B
  /-- Diamond steep time: there is a bounded steep time function on
  diamonds with an earlier point, as the ray runs to the tip. -/
  tip_steep (p) (hp : S.IsTip p) :
    ∃ x ∈ S.dawn, ∃ f : S.N → ℝ, ∀ᶠ t in atTop,
      S.h.Chron S.A x (p t) ∧ ∀ z, S.h.Causal S.A x z → S.h.Causal S.A z (p t) →
        f z ≤ 0 ∧ CdAt S.N line 1 f z ∧ ∀ v, S.g.causal z v →
          Real.sqrt (-bil (S.g.mat z) v v) ≤ (jac S.N line f z *ᵥ v) 0
  /-- A tip path cannot acquire an endpoint even in a continuous metric. -/
  tip_escape (p) (hp : S.IsTip p) {M} (g : Lor M) (hg : g.GoodOn univ)
    (e : S.N → M) (he : S.g.IsoEmb g 0 S.dawn univ e) :
    ∀ x, ¬ Tendsto (e ∘ p) atTop (𝓝 x)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene
