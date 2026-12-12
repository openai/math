module

public import OAI.NumberTheory.ABC.Cost.FocusDefs
public import OAI.NumberTheory.ABC.Cost.Bonus
public import OAI.NumberTheory.ABC.Cost.UpperDefs

/-!
# Testing the distinguished position: statement

This is the input/output specification for Section 12.2 of the ABC
paper. No choices of numerical parameters are needed here. Use
`Activation` on a layout with the final leg (the probe row) at T,
an old tensor U and a distinguished tensor C of the same shape.
Both tensors are over the ring of integers, so have a cold price
over the number field and support reduction.

Inputs:
* cold-price lower bound on C, cold price of U, and cold marked tensor
  upper bounds;
* one-sided residue-price rules with recovery on `focus m U C`
  (marked tensor with distinguished label copied to A,T), and size and
  width budgets as in `UpperPrice.Recovers`;
* a test (`HasTest`) on the residue tensors with bounded error cost;
* partial direct sum bonus on sites A,M,T.

Conclusion:
An inequality comparing a lower bound for the ideal cost
(position matched) to upper bounds for the actual test and for
the errors, after cancelling the copies of U in m−1 positions.

Proof in `ABC.Cost.FocusResult`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField

/-- There are local kernels for an activation whose errors, compared
to ideal outputs (zero on U; on C, a copy of C with a packet wire),
are cheap. B is the packet index set, V the index set of the wire
used by `act`. Here H is the set of probe row indices. -/
def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err

/-- Activation inequality. In `_hMarked`, `fee` is a fixed overhead.
In `_hTest`, `err` is the price upper bound on each of two errors.
For lower bounds the old tensor has price `u` and the distinguished
tensor has price at least `c`. -/
def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1

end OAI.NumberTheory.ABC.Cost
