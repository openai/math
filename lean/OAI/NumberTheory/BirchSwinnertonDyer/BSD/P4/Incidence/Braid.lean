module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open P2 SharedCat
open scoped Cut

/-- A pair of edges that become comaximal on imposing Z on axis z. -/
def Dry (Z : Cut Pole) (r s : Cut Seam) : Prop :=
  apart r.val s.val ∧ ∃ g : Cut Pole, apart g.val Z.val ∧
    Guards (.ofSeam r.val) (.ofSeam s.val) g.val

/-- A thick edge (to precision δ). -/
structure Thick (X Z : Cut Pole) (δ : ℝ) (R : Cut Seam) : Prop where
  compact : R.val.Compact
  guard : Guards (.ofSeam (rev R.val : Seam)) (.ofX Z.val) X.val
  large : mass X.val - δ ≤ mass R.val

/-- Cell decomposition and matching. -/
def Braid (X : Cut Pole) (E G : Cut Seam) (Z : Cut Pole) (δ : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (r s : A → Cut Seam),
    (∀ i, (r i).val.Compact) ∧ (∀ i, (s i).val.Compact) ∧
    Thick X Z δ (∑ i, r i) ∧
    Thick X Z δ (∑ i, s i) ∧
    Pairwise (fun i j => Dry Z (r i) (r j)) ∧
    Pairwise (fun i j => Dry Z (s i) (s j)) ∧
    Pairwise (fun i j => Dry Z (r i) (s j)) ∧
    ∀ i, ∃ Q : Cut Seam, Q.val.Compact ∧
      (r i).val.Triangle E.val Q.val ∧
      (rev (s i).val).Triangle Q.val G.val

/-- Thick braids, with pin Z of sufficiently large mass fixed
*before* letting δ shrink. -/
def Cast (p : Nat.Primes) (X : Cut Pole) (E G : Cut Seam) : Prop :=
  ∀ u : ℝ, ∃ (Z : Cut Pole) (b : Cut ℝ), u ≤ mass Z.val ∧
    Z.val ≤ b.val • Pole.atBase (.finite p) ∧
    ∀ δ > 0, Braid X E G Z δ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
