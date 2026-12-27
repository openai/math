module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Defs

/-!
# Global height criterion

A strengthening of the height condition of H; now also permitting
a local binary split at each archimedean place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open H

variable {P K : Type} [Field K] [NumberField K] [Places K]

/-- Binary split as in HasSplit, but using the Frobenius norm at an
archimedean place. -/
def HasSplitArch (g : TF P K) (v : IPlace K) (t : Ten P K) (geo loc : ℝ) : Prop :=
  ∃ b x : t.I → K, t.val = b + x ∧
    g (t.toBox.tensor b) ≤ (geo : WithBot ℝ) ∧
    archNorm v x ≤ Real.exp loc

def GlobalCondition (g : TF P K) : Prop :=
  ∀ t : Ten P K, t.NZ → (∀ v, t.BasicAt v) →
  ∀ (s : Finset (FPlace K)) (a : FPlace K → ℝ) (b : IPlace K → ℝ),
    ∀ δ : ℝ, 0 < δ →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∀ v ∈ s, g.HasSplit v (t ^ n) (n * (g.real t - δ)) (-(n * a v))) ∧
      (∀ v, g.HasSplitArch v (t ^ n) (n * (g.real t - δ)) (-(n * b v)))) →
      (∑ v ∈ s, wf v * a v) + arch b ≤ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
