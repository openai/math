module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe

/-!
# Geometric test for rank probes

The aperture is an open patch of directions at a point into which we may
send probing beams. In particular, we require clearance on this aperture,
from:

* Y, a short tested ray arc through the point (or just the point),
  except for a direct hit at the point;
* Z, any protected sets where the probing fields are to be zero.

This clearance allows a small exponential decay rate as we go to the ends
(toward large radii in physical coordinates).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Bichar SmoothBranching.Cyl Branching.Rig.Flight SmoothBranching.Rig.Flight Set Filter
open scoped Topology

/-- Trace of the tested arc, in physical coordinates. -/
def trace (c : Ch) (g : Fabric) (a t b : ℝ) (e : Phase) : Set (V 4) :=
  (fun s => place c (tx s (ray (back c g) t e s).1)) '' uIcc a b

/-- A single available probe direction (`rad p * rad x = 1` intended).
When working with an actual cap we give it an endpoint Q strictly
above the working latitude (otherwise Q doesn't matter). -/
def Runs (α : ℝ) (period : ℕ) (g : Fabric) (ν : ℝ)
    (x : V 4) (Y Z : Set (V 4)) (p : V 3) : Prop :=
  ∃ B Q : ℝ, 0 < B ∧ x 0 < Q ∧ (α < 1 → α < lat (pos (met g) x p Q)) ∧
  ∀ q, (α < 1 → q ≤ Q) →
    Through (met g) X (x 0) (sp x, p) q ∧
    Bounds B ν (met g) x p q ∧
    (pos (met g) x p q ∈ Y → q = x 0) ∧
    ∀ (i : ℤ) (z : V 4), (z ∈ Z ∨ z ∈ Y ∧ i ≠ 0) →
      rad (pos (met g) x p q) ≤
        cost B ν x q * dist (pos (met g) x p q) (dy (i * period) z)

/-- Aperture at a point, with clearance. -/
structure Aperture (α : ℝ) (period : ℕ) (g : Fabric) (ν : ℝ)
    (x : V 4) (Y Z : Set (V 4)) : Prop where
  inside : lat x < α
  punct : 0 ∉ Z
  sky : ∃ p : V 3, rad p * rad x = 1 ∧
    ∀ᶠ p' in 𝓝 p, rad p' * rad x = 1 → Runs α period g ν x Y Z p'

variable {α : ℝ} {period : ℕ} {g : Fabric} {ν : ℝ} {x : V 4} {p : V 3}
  {Y Z Y' Z' : Set (V 4)}

theorem Runs.mono (h : Runs α period g ν x Y Z p) (hy : Y' ⊆ Y) (hz : Z' ⊆ Z) :
    Runs α period g ν x Y' Z' p := by
  obtain ⟨B, Q, hb, hq, hl, h⟩ := h
  refine ⟨B, Q, hb, hq, hl, fun q hq => ?_⟩
  obtain ⟨ht, hb, hs, hc⟩ := h q hq
  exact ⟨ht, hb, fun he => hs (hy he), fun i z he =>
    hc i z (he.imp (hz ·) (And.imp_left (hy ·)))⟩

theorem Aperture.mono (h : Aperture α period g ν x Y Z) (hy : Y' ⊆ Y) (hz : Z' ⊆ Z) :
    Aperture α period g ν x Y' Z' :=
  ⟨h.inside, fun he => h.punct (hz he), by
    obtain ⟨p, hp, hr⟩ := h.sky
    exact ⟨p, hp, hr.mono fun _ hq hq' => (hq hq').mono hy hz⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe
