module

public import OAI.NumberTheory.ABC.Cost.Stack
public import OAI.NumberTheory.ABC.Cost.MarkedTensor
public import OAI.NumberTheory.ABC.HeightPrice.Spec

/-!
# Paying for a distinguished position

This file specifies the price upper bound of Section 11.3 of the ABC
paper (Proposition `stack:coupon`). For effective abc it is
localized to a specified target. Given the characteristic-zero transport
data, the price-with-placewise-choice rule, and a bound on the target's
price increment, its first probe can be inserted as the distinguished
position among many copies of the preceding stack, at fixed price overhead.

As in the paper we use only the characteristic-zero data in this
argument. We do not need the stack prices to be monotone (they are).
We use different constants for the price penalty.

Proof: `ABC.Cost.MarkedResult`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

/-- Overhead in marked tensor prices (unit from bounded price increment, remainder
from the price-with-placewise-choice rule). -/
def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta

/-- Bound for the dimension-independent contribution to log(stack size). -/
def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)

/-- Tallness threshold for applying price-with-placewise-choice to marked tensors. -/
def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta

/-- A single distinguished probe. If adjoining the target would not increase
price by much, we can insert its first probe at controlled cost. -/
def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)

end OAI.NumberTheory.ABC.Cost
