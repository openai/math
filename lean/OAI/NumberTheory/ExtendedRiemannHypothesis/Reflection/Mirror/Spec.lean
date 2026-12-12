module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Data
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

/-!
# Mirror bound statement

Interface for the input from ERH manuscript `t:mirrorbound`. We will establish a limit lower
bound in the proof, but expose just the eventual lower bound needed for the digit theorem.
We use a coarse tail estimate (4/T) and allow a further (1/T) loss in going to sufficiently
many finite lanes.
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Permuted vector `b` for reveal. -/
def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

/-- Independent diagonals with `Y` on `K₁` and the permutation `π` on `S`. -/
def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

/-- Mirror bound in the form used downstream. -/
def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
