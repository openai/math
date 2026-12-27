module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind

/-!
# Height condition

Criterion at the Euclidean-to-branching handoff.
Split a power of a nonzero integral tensor into a cheaper term and
a remainder that decays exponentially at a finite place. Suppose we
can do this at each place in a finite set, along the same unbounded
sequence of powers, with a fixed positive saving per copy. Then the
weighted sum of the local decay rates is at most the log height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
open H

variable {P K : Type} [Field K] [NumberField K] [Places K]

/-- Binary split at a finite place: an ordinary sum in the format of `t`,
first term geometrically cheap, second divisible at the given place. -/
def HasSplit (g : TF P K) (v : FPlace K) (t : Ten P K) (geo loc : ℝ) : Prop :=
  ∃ b x : t.I → K, t.val = b + x ∧
    g (t.toBox.tensor b) ≤ (geo : WithBot ℝ) ∧
    ∀ i, v.abs (x i) ≤ Real.exp loc

def HeightCondition (g : TF P K) : Prop :=
  ∀ t : Ten P K, t.NZ → (∀ v, t.BasicAt v) →
  ∀ (s : Finset (FPlace K)) (a : FPlace K → ℝ), (∀ v ∈ s, 0 < a v) →
    ∀ δ : ℝ, 0 < δ →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ v ∈ s,
      g.HasSplit v (t ^ n) (n * (g.real t - δ)) (-(n * a v))) →
      ∑ v ∈ s, wf v * a v ≤ t.logHeight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
