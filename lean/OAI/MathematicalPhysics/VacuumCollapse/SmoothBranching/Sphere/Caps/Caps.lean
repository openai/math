module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Rechart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan

/-!
# Effective caps for the spherical anchor

The input is the accessible stage (before rechart), the rechart and the
horizon radius in the expanding chamber (after rechart), and an agreement
hypothesis identifying the brightness in a region around the disks. We
obtain an effective exterior deck in the sense of `DeckStat.Plan`, with the
radius marker for continuing across the seam. Compare SB Io1–2.

Implementation roadmap:

* `Caps.Problem` double-null potentials and Scri extension contract.
* `Caps.Pipeline` steps: the cut through the adiabatic strips and stage,
  completion (double-null potentials on whole caps, including the exterior
  static region), and lift to Cartesian caps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Cyl DeckStat

/-- Properties of the accessible stage and its rechart for cap construction. -/
structure Input (n : ℕ) (S : Stage) (R : Rechart) (r : ℝ) (b : Glow)
    (zone : Set (V 4)) : Prop where
  valid : S.Valid n
  accessible : S.shot.Accessible (n+2)
  positive : 0 < S.h
  radius : r ∈ Ioo 0.16 0.17
  marker : R.r r = S.radius (S.Y - S.h)
  sub : Render.region (cut 0.206) ⊆ zone
  brightness : ∀ x ∈ Render.region (cut 0.206), ∀ p,
    b x p = S.B (R.map x)
      (Render.Gas.cross (met (R.fabric S.g) x) (jacmat R.map x) 1 p) ^ 2

class API : Prop where
  anchor {k n : ℕ} {S : Stage} {R : Rechart} {r : ℝ} {b : Glow} {zone : Set (V 4)} :
    2*k + 200 ≤ n → Input n S R r b zone →
      ∀ᶠ B in atTop, ∃ P : Plan, P.Ready k zone (met (R.fabric S.g)) b ∧ P.B = B ∧
        ∀ θ, rad θ = 1 → r = rad (ofDisk (P.a • θ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
