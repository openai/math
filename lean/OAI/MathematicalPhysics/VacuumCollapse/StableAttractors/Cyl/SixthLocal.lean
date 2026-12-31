module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTests
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCritter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced

/-!
# Local attraction (interface)

Our version of the local theorem (formulated for the global
argument). In `local_attraction` in `Sixth.Result`:

* Use sufficiently large levels M and then J — M for geometry
  estimates, J for data space regularity.
* There is an interval of target redshift rates κ. For each target
  and each accuracy δ, we find a discrete self-similar `LocalModel`,
  with a marked ray of rate near κ and good geometry.
* The same model is `Stable`. Given a tolerance ε, any eligible
  initial data close enough to the model's on the unit ball (and
  cosmological constant close enough to zero) admit a launch tracking
  the model.

The predicates on model and launch here enhance those in `Critter`.
Use as in `Global`, in particular for emitters ending in a curvature
singularity; these are not defined in this local result itself.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Filter Topology

/-- Geometric parameters common to all stages of Stow.
Frequencies and repulsion are stated on cylinder null rays per
unit cylinder time; c converts these rates. -/
structure LocalGeo (m : Model) (p : Orbit) (M : ℕ) (κ δ : ℝ) : Prop where
  clock : m.c ∈ Ioo 0.99 1.01
  marked : Repels (m.g .inner) m.L m.c p
  rate : p.κ / m.c ∈ Ioo (max (κ - δ) (0.95 * κ)) (min (κ + δ) (1.05 * κ))
  inner : Freq (m.g .inner) (tube 1)
    (-(1.05 * κ) * m.c) (-(max (κ - δ) (0.95 * κ)) * m.c)
  outer : Freq (m.g .outer) (tube 1) (0.001 * κ * m.c) (0.02 * κ * m.c)
  null : IsHorizon M .outer (m.g .outer) univ m.H
  growth : HorGrowth .outer (m.g .outer) m.H (0.000001 * κ * m.c / M)
  attracts : Attracts .outer (m.g .outer) m.H
  radial : ∃ f c, Cert (M-10 : ℕ) .outer (m.g .outer) univ m.H f c ∧ Periodic f m.L
  tests : Tests m.g (m.phys .inner) p.x m.H

/-- DSS with extra geometry and regularity; p is the marked ray in the interior. -/
structure LocalModel (m : Model) (p : Orbit) (M J : ℕ) (κ δ : ℝ) : Prop
    extends DSS m J, LocalGeo m p M κ δ where
  extra : Good (6*J/5 : ℕ) m.g

/-- Induce spatial metric and second fundamental form on the initial slice. -/
def Model.data (m : Model) := induced (X.cons 0) (m.phys .inner)
def Launch.data (l : Launch) := induced (X.cons 0) (l.phys .inner)

/-- High Sobolev regularity for spacelike traces of the metric and its first derivatives. -/
def Trace (l : Launch) (J : ℕ) : Prop :=
  ∀ (s : Side) (F : X 3 → X 4) (x : X 3),
    CAt ⊤ F x → (pullMetric F (l.g s) x).PosDef →
    (∀ᶠ y in 𝓝 x, F y ∈ slab (early s)) →
    HAt J (l.g s ∘ F) x ∧ ∀ i, HAt (J-1) (pd i (l.g s) ∘ F) x

/-- Spacelike trace extension across the initial face. -/
def TracePast (l : Launch) (J : ℕ) : Prop :=
  ∀ x ∈ tube 1, x 0 = 0 →
    ∃ g : GField, g =ᶠ[𝓝[slab (early .inner)] x] l.g .inner ∧
      ∀ᶠ y in 𝓝 x, HAt J g y ∧ GoodAt (J-3 : ℕ) g y ∧
        ∀ (F : X 3 → X 4) (u : X 3), F u = y → CAt ⊤ F u →
          (pullMetric F g u).PosDef →
          HAt J (g ∘ F) u ∧ ∀ i, HAt (J-1) (pd i g ∘ F) u

/-- Tracking, with tolerance ε. As well as exponential convergence
of rescaled metrics (allowing constant rescaling), there are proximity
criteria over the whole slabs and late convergence for the horizon graph. -/
structure Tracks (m : Model) (l : Launch) (M J : ℕ) (Λ ε : ℝ) : Prop
    extends Sound l J Λ where
  converges : Converges m l J
  trace : Trace l J
  past : TracePast l J
  small : |l.D| ≤ ε
  near : ∀ s, ∀ x ∈ slab (early s), ∀ w : List (Fin 4), w.length ≤ 2*M →
    ‖pds w (l.g s) x - pds w (m.g s) x‖ ≤ ε
  null : IsHorizon (M-20 : ℕ) .outer (l.g .outer) (early .outer) l.H
  radial : ∃ f c, Cert (M-40 : ℕ) .outer (l.g .outer) (early .outer) l.H f c
  horNear : ∀ x : X 4, x 0 ≤ 0.49 → rad x = 1 → ∀ w : List (Fin 4), w.length ≤ M-20 →
    |pds w l.H x - pds w m.H x| ≤ ε
  horConverges : ∀ η > 0, ∃ T, ∀ x : X 4, x 0 ≤ T → rad x = 1 → |l.H x - m.H x| ≤ η

/-- Ball data with extension regularity. Symmetry and Sobolev
regularity on neighborhoods make constraints unambiguous. -/
structure Eligible (d : CData (X 3)) (J : ℕ) (Λ : ℝ) : Prop where
  h : ∀ x ∈ ball 1, HAt J d.1 x
  k : ∀ x ∈ ball 1, HAt (J-1) d.2 x
  form : ∀ x ∈ ball 1, ∀ᶠ y in 𝓝 x, (d.1 y).PosDef ∧ (d.2 y).Symm
  constraints : ∀ x ∈ ball 1, ConstraintsAt Λ d.1 d.2 x

def dataSize (J : ℕ) (d : CData (X 3)) :=
  hNorm J d.1 (ball 1) + hNorm (J-1) d.2 (ball 1)

/-- Local attraction uniformly for small cosmological constants. -/
def Stable (m : Model) (M J : ℕ) : Prop :=
  ∀ ε > 0, ∃ a > 0, ∀ Λ : ℝ, |Λ| < a →
    ∀ d : CData (X 3), Eligible d J Λ → dataSize J (d - m.data) < a →
      ∃ l, Tracks m l M J Λ ε ∧ EqOn l.data.eval d.eval (ball 1)

/-- Local theorem at fixed high levels. -/
def LocalResult (M J : ℕ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∀ κ ∈ Ioo a b,
    κ ∈ Ioo (0 : ℝ) 0.001 ∧ |1/2 + 1/κ - 0.8 * J| < 2 ∧
    ∀ δ > 0, ∃ m p, LocalModel m p M J κ δ ∧ Stable m M J

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
