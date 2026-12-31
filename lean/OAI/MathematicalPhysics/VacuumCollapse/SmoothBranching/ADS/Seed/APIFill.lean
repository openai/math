module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOverlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj

/-!
# Filling and patching cap data

Contracts for the constraint-repair stages of ADS seed. Compare ADS seed,
probe and tube. Here:

* `Bolt`: a nondegenerate reference solution (nondegeneracy of
  the constraint adjoint on a small patch of the cap).
* `FillAPI.patch`: consequently able to do the data patch for `Overlay`
  insertions.
* `FillAPI.forge`: from a suitable family of rectangles with desirable
  late tails, lift and fill at the right knob value to get such a nondegenerate
  solution on the whole slab, with parity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter CEFE Ultra Overlay
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

structure Bolt (w : V 4 → Raw) : Prop where
  solves : ∀ᶠ x in 𝓝ˢ slab, TrueAt 0 w x
  omega : ∀ᶠ y in 𝓝ˢ foot, (w (tx 0 y)).I.Ω = 1
  detects : ∃ s : Set (V 3), IsOpen s ∧ s.Nonempty ∧ s ⊆ {y | rad y ≤ 0.1} ∧
    ∀ f, Constraint.AdjKernel 0 (selector (cutSp w 0)) f s → EqOn f 0 s

class FillAPI : Prop where
  patch {w : V 4 → Raw}
      {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
      [Nonempty P]
      {D : Deck} {B : Hy Basin} {σ T κ : Hy ℝ} {z : Hy (P → V 4 → Raw)} {r : ℝ}
      (hw : Bolt w) (hz : Ink D B σ T κ z)
      (hp : Patchable D B σ κ z r w) :
    PatchStep D B σ T κ z r
  forge {D : Deck} {U : ℝ} {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
    (h : Cloth D U eps g) :
    ∃ (p : Hy Tap) (b : Hy Pattern), Shroud D b ∧
      Ev (b.U = U ∧ b.eps = eps ∧ b.p = p.val ∧ b.rect = g p ∧ Bolt b.W)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
