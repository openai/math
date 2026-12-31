module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastSkyFormed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Pulse

/-!
# Timing of formation

Launch clock: a pulse, on a full disk with rim
at launch time followed, very shortly in cylinder time, by a full disk
with trapped sphere. Here "followed" is in geometric time order,
and both disks are after the initial one. This is additional to
`Formed` (no need for the trapped sphere to be the same one).

In the construction the first disk actually comes from the launch
slice, the second from the cap slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Set
open scoped ContDiff Matrix.Norms.Elementwise Real

/-- A pulse at launch, in the reference gauge.

Extend even the comparison gauge through launch, threaded with C⁰ control.
Within that chart (`g` from slab coordinates), we have a launch chart
(`f` from Canvas coordinates) through the launch disk. This installs the
pulsing metric as a germ at the disk; we don't ask to install a whole
slab of given width in those coordinates. Launch coordinates are oriented
toward the physical past; T labels the rim in marked time.
-/
def Scale.Decked (R : Scale) (k : ℕ) (σ : V 3 → R.ref.M) : Prop :=
  ∃ δ ∈ Ioc 0 (Scale.tol k),
    (∀ p ∈ earlySlab (R.T + δ), ‖R.a p - bg p‖ ≤ Scale.tol k) ∧
    ∃ D, earlySlab (R.T + δ) ⊆ D ∧ R.a.Thread D ∧ R.a.wall.Good ∞ D ∧
    ∃ g, R.a.wall.Emb R.ref.W ∞ D R.ref.U g ∧ EqOn (g ∘ tx 0) R.ref.σ disk ∧
    ∃ (r : ℝ) (z : Rep), (∀ j ≤ k, Launch.Pulse j R.m r z) ∧
      let W := (Canvas.wall 1 z).reverse.remark (cylShift (R.T + r))
      let hor := fun x : V 3 => tx r ((π / 2) • x)
      ∃ U f, W.Local ∞ U ∧ hor '' disk ⊆ U ∧ W.Emb R.a.wall ∞ U D f ∧
        MapsTo f (hor '' disk) {p ∈ tube | |p 0 - R.T| ≤ δ} ∧
        σ = g ∘ f ∘ hor

/-- Launch disk at clock time T, cap disk with trap at rim time c. -/
def Scale.Beacon (R : Scale) (k : ℕ) : Prop :=
  let X := R.ref
  ∃ c ∈ Ioc R.T (R.T + Scale.tol k), ∃ σ τ,
    R.Decked k σ ∧
    X.W.Whole X.U σ ∧ X.W.rim σ = Prod.mk R.T ∧
    X.W.Whole X.U τ ∧ X.W.rim τ = Prod.mk c ∧
    (σ '' disk) ⊆ X.h.chronFuture X.U X.initial ∧
    (τ '' disk) ⊆ X.h.chronFuture X.U (σ '' disk) ∧
    ∃ f, TrappedSphere X.g f ∧ range f ⊆ X.phys ∩ (τ '' disk)

open Ultra ScaleClock

class Sky.BeaconAPI [Request] [ScaleClock] : Prop where
  timing : Ev (R.Beacon Request.k)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
