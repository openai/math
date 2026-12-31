module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallRecordFamily

/-!
# Boundary causality across a regular end

ADo. Here is the interface to the BC argument used in the wall
attachments.

* Fix an open window around the required cut points.
* Consider an extension of the pre, with specified reachability
  conditions for the new wall. Roughly: reaching these targets from
  the pre requires a crossing in a controlled region.
* One can choose a tapered span within the window so as to ensure BC
  (no faster than cylinder causality), uniformly over these extensions.
  Also, the span itself suffices for reaching all points related by
  cylinder causality.

Only need the crossing control for sources a fixed amount before the cut.
From later sources assume ordinary closedness of reachability for
the relevant targets. These conditions are only needed for the BC argument;
later one can restrict to smaller spacetimes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

variable {X : Universe}

/-- Input to the wall records theorem. -/
structure Setup (M : Mode) (r : Runaway X) : Prop where
  mg : X.MG
  collapse : r.IsCollapse (price M.k)
  full : ∀ q : cyl, (q.1 : ℝ) ∈ Icc 0 Real.pi → q ∈ X.dom

def postDom (r : Runaway X) (b : sph 2 → ℝ) : Set cyl :=
  {q | 0 ≤ gap r.d q ∧ gap r.d q < b q.2}

def leWall (p q : cyl) : Prop :=
  Real.arccos (p.2.1 ⬝ᵥ q.2.1) ≤ (q.1 : ℝ) - p.1

def hits {M : Mfd 4} (W : Wall M) (V : Set M) (x : M) (q : cyl) : Prop :=
  ∃ y ∈ W.face V, W.mark y = q ∧ W.h.Causal V x y

/-- Controlled crossings: a compact envelope of possible pairs
(target, crossing). As the target approaches a deadline, crossings
can only escape the pre via this very ruling, strictly before the deadline. -/
structure Fence (r : Runaway X) (F : Set (cyl × X.M)) : Prop where
  compact : IsCompact F
  limit {q y} : (q, y) ∈ F → gap r.d q = 0 → y ∉ X.U →
    ∃ (θ : sph 2) (t : ℝ), t < 1 ∧ X.mark (r.H.e (1, θ)) = q ∧ r.H.e (t, θ) = y

/-- Basic crossing hypothesis on extensions.

We only need representation of reachability (from a wall point x)
for targets in the new part of the span. Either reachability from
this point has ordinary closedness there, or else this is a point
of the pre some distance from the cut, and reachability has a
representation by crossings (also a closed condition except for
the intersection with X.U in the first-leg constraint). -/
structure Crosses (r : Runaway X) (b : sph 2 → ℝ)
    (F : Set (cyl × X.M)) (δ : ℝ) (W : Wall X.M) (V : Set X.M) : Prop where
  good : W.Good 100 V
  subset : X.U ⊆ V
  cones : EqOn W.h.cone X.h.cone X.U
  scale : EqOn W.Ω X.Ω X.U
  mark : W.mark = X.mark
  past : W.h.PastSet V X.U
  new : postDom r b ⊆ W.dom V
  reach : ∀ x ∈ W.face V,
    (∃ G, IsClosed G ∧ ∀ q ∈ postDom r b, hits W V x q ↔ q ∈ G) ∨
    (x ∈ X.face ∧ gap r.d (X.mark x) ≤ -δ ∧ ∃ G, IsCompact G ∧ G ⊆ F ∧
      ∀ q ∈ postDom r b, hits W V x q ↔ ∃ y, (q, y) ∈ G ∧ X.h.Causal X.U x y)

/-- BC for spans with controlled crossings. -/
structure Barrier (M : Mode) (r : Runaway X) (b : sph 2 → ℝ) (F : Set (cyl × X.M)) (δ : ℝ) : Prop where
  taper : Taper M r b
  isOpen : IsOpen (spanDom r b)
  delay {W : Wall X.M} {V} : Crosses r b F δ W V →
    ∀ x ∈ W.face V, ∀ y ∈ W.face V, W.mark y ∈ spanDom r b →
      W.h.Causal V x y → leWall (W.mark x) (W.mark y)
  allows {W : Wall X.M} {V} : W.Good 100 V → W.dom V = spanDom r b →
    ∀ x ∈ W.face V, ∀ y ∈ W.face V,
      leWall (W.mark x) (W.mark y) → W.h.Causal V x y

class IndexAPI : Prop where
  pre {X : Universe} {M : Mode} {r : Runaway X} : Setup M r →
    (∀ q ∈ X.dom, gap r.d q < 0) ∧
    (∀ q : cyl, (0 : ℝ) ≤ q.1 → gap r.d q < 0 → q ∈ X.dom)
  choose {X : Universe} {M : Mode} {r : Runaway X} {F δ} :
    Setup M r → Fence r F → 0 < δ →
    ∀ O, IsOpen O → (∀ θ, (M.smooth → θ ≠ r.scar) → (r.d θ, θ) ∈ O) →
      ∃ b, Barrier M r b F δ ∧ postDom r b ⊆ O

/-- Averaged inequality, ADo4. -/
class AverageAPI : Prop where
  average {M : Mfd 4} {W : Wall M} {U} :
    W.Good 100 U → W.Causality U → Average (W.dom U) (W.stress U)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
