module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage

/-!
# Distinct extensions

We ask not just for different extension domains but for extensions differing locally,
right at a regular exit from the original spacetime.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
open Set Filter
open scoped Topology Matrix

open SmoothBranching
variable {M : Mfd 4}

/-- Extension across a regular portion of a Cauchy horizon; `p` an exit point.
For the level-`j` condition we use the stronger classical regularity (so the Sobolev
condition holds, there being also one more derivative for the atlas and marking).
`domain` is the domain of dependence; `edge` uses the future Cauchy horizon as
in `Causal.Passage`. -/
structure Continuation (g : Lor M) (R : Set M) (A : Set M) (j : ℕ)
    (X : Region) (i : M → X.M) (p : X.M) : Prop where
  vacuum : X.Vacuum j
  iso : g.IsoEmb X.g j R X.U i
  past : X.g.PastSet X.U (i '' R)
  acausal : X.g.Acausal X.U (i '' A)
  domain : X.g.depend X.U (i '' A) = i '' R
  edge : X.g.horizon X.U (i '' A) = X.U ∩ frontier (i '' R)
  regular : ∀ x ∈ X.U ∩ frontier (i '' R), ∃ f : X.M → ℝ,
    CdAt X.M line 30 f x ∧ (∀ᶠ y in 𝓝 x, y ∈ i '' R ↔ f y < 0) ∧ f x = 0 ∧
    let n := -((X.g.mat x)⁻¹ *ᵥ jac X.M line f x 0)
    X.g.causal x n ∧ bil (X.g.mat x) n n = 0 ∧ n ≠ 0
  exit : p ∈ X.U ∩ frontier (i '' R)
  reached : ∃ x ∈ R, X.g.Chron X.U (i x) p

/-- Two extensions. There is no local isometry (time-orientation-preserving)
of even a neighborhood of the first exit point into the second spacetime.
Also the two exit points are limits of *the same* interior events. Besides the
unmarked distinction this precludes, for example, a common isometric extension
identifying the copies of the original spacetime: that would identify these two
points and so also some neighborhoods by a local isometry. -/
def DistinctExtensions (g : Lor M) (R : Set M) (A : Set M) (j : ℕ) : Prop :=
  ∃ X i p Y i' p',
    Continuation g R A j X i p ∧
    Continuation g R A j Y i' p' ∧
    (p, p') ∈ closure ((fun x => (i x, i' x)) '' R) ∧
    ∀ W ⊆ X.U, p ∈ W → ∀ f, ¬ X.g.LocalIso Y.g 1 W Y.U f

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
