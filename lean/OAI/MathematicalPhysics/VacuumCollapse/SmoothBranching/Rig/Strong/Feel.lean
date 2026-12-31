module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Control
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Cyclic recurrence theorem

Here are estimates that suffice for banks and itinerary control on a
tuned cycle. See Nd–f.

The number of legs is very large. We have nearly affine leg maps and
a jump transition at each corner; after taking out the identity and
normalizing by ε, the latter must be strictly concave near the tuned
position. It's also important that, on any potential competitor
(satisfying stationarity with small angles) **away** from this patch,
there is a definite gap from the tangent. All other conditions are
regularity, size and multiplier bounds.

In `RecurAPI` we get spindles depending continuously on a parameter
at fixed score, and verdicts even for chains in the large box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Code Hb Set Filter Ultra
open scoped Topology FastInstances

/-- Height lost relative to the tangent of the normalized delay. -/
def Strings.deficit (X : Strings) (t : Tick) (p : Pos) : ℝ :=
  X.G t (X.note t) + fderiv ℝ (X.G t) (X.note t) (p - X.note t) - X.G t p

structure FeelCorner (X : Hy Strings) (t : Hy Tick) (B : Hy ℝ) : Prop where
  jets (p : Hy Pos) : ‖p‖ ≲ 1 → jnorm 5 (X.G t) p ≲ 1
  mix : Ev (‖ContinuousLinearMap.id ℝ _ -
    X.k.mix.comp (twist (X.G t) (X.note t))‖ ≤ 1/1000)
  gap : ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    -- inner strict concavity
    Ev (∀ p, ‖p - X.note t‖ ≤ δ → ∀ v,
      fderiv ℝ (fderiv ℝ (X.G t)) p v v ≤ -c * ‖v‖ ^ 2) ∧
    -- outer strict deficit
    ∀ p : Hy Pos, Ev (‖p‖ ≤ B ∧ X.Still t p) →
      ‖p‖ ≲ 1 ∧ Ev (δ ≤ ‖p - X.note t‖ → 20 * X.k.h < X.deficit t p)

/-- Corner hypotheses for a cycle. -/
structure FeelCycle (X : Hy Strings) (j : Hy Node) (B : Hy ℝ) : Prop where
  fare (i : Hy ℤ) : Ev (i ∈ Icc 0 X.s.N) → X.fare (.cy j) 0 i ≺ 1
  corner (i : Hy ℤ) : FeelCorner X (cy j i) B

/-- Hypotheses for a cycle. -/
structure Feel (X : Hy Strings) (j : Hy Node) (B : Hy ℝ) : Prop extends
    FeelCycle X j B where
  clean : Ev (X.Clean B)
  node : Ev (j ∈ X.s.c.nodes)
  tune : Ev (X.InTune j)
  legs : Ev (∀ i, ∃ a, |a - 1| ≤ X.ε ∧
    ∀ q, ‖q‖ ≤ B → Quiet (X.E (cy j i)) a (X.ε ^ 100) q)
  seed : Std 0 X.k
  small : X.ε ≺ 1
  large : 1 ≺ B
  length : (X.s.N : ℝ) * X.ε ≐ 1

class RecurAPI : Prop where
  build {X : Hy (Desk → Strings)} {K : Hy (Set Desk)} {B : Hy ℝ} {nodes : Hy (Set Node)}
      (hX : Ev (∀ d ∈ K, Strings.Tends B (𝓝[K] d) X (X d)))
      (h : ∀ (d : Hy Desk), Ev (d ∈ K) → ∀ (j : Hy Node), Ev (j ∈ nodes) → Feel (X d) j B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ κ : Hy ℝ, Ev (0 < κ) ∧ κ ≺ 1 ∧
      Ev (∀ j ∈ nodes, ∃ Y : Desk → Spindle, ∀ d ∈ K,
        (Y d).Good (X d) j M κ ∧ Spindle.Tends (X d) (𝓝[K] d) Y (Y d) ∧
        (X d).Verdict B j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
