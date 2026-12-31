module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic

/-!
# Dirichlet condition in wall coordinates

Under a timelike threading on a fixed Drum, the Dirichlet
condition on a conformal compactification says that the local
marking acts like an oriented conformal immersion of the
wall, smooth to the order in question. We express this in
terms of its components and their derivatives on the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix

/-- Components of marking, extended using projection in a collar. -/
def label (d : Drum) (W : Wall (flat 4)) (p : V 4) : V 4 :=
  cylMap (W.mark (d.retract p))

/-- Test at a wall point. -/
structure LabelOK (d : Drum) (W : Wall (flat 4)) (k : ℕ∞ω) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k (label d W) p
  conformal : ∃ K : ℝ, 0 < K ∧ ∀ v w : V 4,
    d.conormal p ⬝ᵥ v = 0 → d.conormal p ⬝ᵥ w = 0 →
    bil (W.h.mat p) v w =
      K * bil (eta 4) (fderiv ℝ (label d W) p v) (fderiv ℝ (label d W) p w)
  pos : 0 < fderiv ℝ (label d W) p (tx 1 0) 0

class LabelAPI : Prop where
  face {d : Drum} {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)}
    (b : W.Basic k U) (h : RelOpen U d.tube) : W.face U = U ∩ d.wall
  normal {d : Drum} {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)}
    (b : W.Basic k U) (h : RelOpen U d.tube) {p : V 4} (hp : p ∈ W.face U) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V 4, fderiv ℝ W.Ω p v = c * (d.conormal p ⬝ᵥ v)
  basic {d : Drum} {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)}
    (h : RelOpen U d.tube) (low : 2 ≤ k) (high : k ≤ ∞)
    (regular : ∃ O, U ⊆ O ∧ W.h.Regular k O)
    (cd : CdNear (flat 4) line k W.Ω U)
    (pos : ∀ p ∈ U \ d.wall, 0 < W.Ω p)
    (zero : ∀ p ∈ U ∩ d.wall, W.Ω p = 0)
    (transverse : ∀ p ∈ U ∩ d.wall, fderiv ℝ W.Ω p ≠ 0) :
    W.Basic k U
  iff {d : Drum} {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)}
    (b : W.Basic k U) (h : RelOpen U d.tube)
    (time : ∀ p ∈ W.face U, W.h.time p (tx 1 0)) :
    W.Dirichlet k U ↔ ∀ p ∈ W.face U, LabelOK d W k p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
