module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

/-!
# Push to a curve

A map proper away from a single point. The push is in ordinary (not
compact-support) Betti cohomology. Adjunction with pulling compact
degree one via Poincaré duality.

The hypothesis
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds`
requires the map to tend to a point e of the compact connected curve
along the cocompact filter of the source. A degree-one class on the
curve has a cochain representative vanishing near e. Its pullback
then has compact support on the source.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Sing Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {R : Type} [CommRing R]

/-- Hypotheses for push to a compact connected curve `E` at `e:E`. -/
structure Feeds (A : Scene X) (B : Scene E) (t : ℕ) (e : E) (f : X → E) : Prop where
  source (x : X) : A.cdim x = t+1
  target (z : E) : B.cdim z = 1
  compact : CompactSpace E
  connected : ConnectedSpace E
  continuous : Continuous f
  tends : Tendsto f (cocompact X) (𝓝 e)

theorem dim_of_cdim_const (h : ∀ x, A.cdim x = t) (x) :
    A.dim x = 2*t := by rw [← A.two_cdim, h]

namespace Feeds
variable (h : A.Feeds B t e f)
include h

theorem dim_src (x) : A.dim x = 2*(t+1) := dim_of_cdim_const h.source x
theorem dim_tgt (z) : B.dim z = 2 := dim_of_cdim_const h.target z

end Feeds

/-- Nonnegative topological degree certificate: exhibit a regular finite
fiber of size `d` in each target component. -/
@[expose] def DegreeWitness (C : Scene Y) (A : Scene X) (p : Y → X) (d : ℕ) : Prop :=
  ∀ x, ∃ x' ∈ connectedComponent x,
    (p ⁻¹' {x'}).Finite ∧ (p ⁻¹' {x'}).ncard = d ∧
    ∀ y, p y = x' → Function.Bijective (C.D A p y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
