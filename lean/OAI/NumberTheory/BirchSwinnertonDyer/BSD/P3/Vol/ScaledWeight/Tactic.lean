module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.WeightTactic

/-!
# Using `weight_bound` with operator weights

This file registers the tactic for operator weights (`Weight`,
`ScaledWeight`) and gives examples. See tactic doc for details.
Check mode directly decomposes sums and other weight-preserving
operations. When there is no matching rule it switches to computing
the weight (infer mode). In that mode compositions work, but sums
and `ite` as such will generally need a hint. Scalar multiplication
assumes moderate scalars. Unsolved goals include weights
(metavariables) which may be determined when other goals are solved.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol.ScaledWeight

namespace Tactic

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i}
    {u T w w' : ι → ℝ} {F G : ∀ i, X i ⟶ Y i}

theorem pull (h : ScaledWeight u T w F)
    {κ : Type*} (r : κ → ι) {v : κ → ℝ}
    (hv : Poly v (fun i => u (r i))) :
    ScaledWeight v (fun i => T (r i)) (fun i => w (r i)) (fun i => F (r i)) :=
  (h.reindex r).mono hv

theorem subMax (hf : ScaledWeight u T w F) (hg : ScaledWeight u T w' G) :
    ScaledWeight u T (fun i => max (w i) (w' i)) (fun i => F i - G i) := by
  simp only [sub_eq_add_neg]
  exact hf.add_max hg.neg

theorem zeroWt :
    ScaledWeight u T (fun _ => 0) (fun i => (0 : X i ⟶ Y i)) :=
  zero

theorem oneWt :
    ScaledWeight u T (fun _ => 0) (fun i => (1 : End (X i))) :=
  id

end Tactic

def weightRules : WeightRules where
  pull := ``Tactic.pull
  relax := ``ScaledWeight.of_le
  check := [
    ``ScaledWeight.zero,
    ``ScaledWeight.add,
    ``ScaledWeight.neg,
    ``ScaledWeight.sub,
    ``ScaledWeight.smul_moderate,
    ``ScaledWeight.ite,
    ``ScaledWeight.sum,
    ``ScaledWeight.finset_sum]
  infer := [
    ``Tactic.zeroWt,
    ``Tactic.oneWt,
    ``ScaledWeight.id,
    ``ScaledWeight.add_max,
    ``ScaledWeight.neg,
    ``Tactic.subMax,
    ``ScaledWeight.comp,
    ``ScaledWeight.smul_moderate,
    ``ScaledWeight.mul,
    ``ScaledWeight.pow]

end BSD.P3.Vol.ScaledWeight

namespace BSD.P3.Vol

variable {ι : Type*} {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y Z : ι → C}

example (u w v : ι → ℝ) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (hf : Weight u v f) (hg : Weight u w g) :
    Weight u (fun i => v i + w i) (fun i => f i ≫ g i) := by
  weight_bound

example (u w v : ι → ℝ) (f : ∀ i, End (X i)) (g : ∀ i, End (X i))
    (hf : Weight u v f) (hg : Weight u w g) :
    Weight u (fun i => v i + w i) (fun i => f i * g i : ∀ i, End (X i)) := by
  weight_bound only [hf, hg]

example {S : ι → Type*} [∀ i, Fintype (S i)]
    (u v : ι → ℝ) (hvu : Poly v u)
    (f : ∀ i, S i → (X i ⟶ X i))
    (hf : Weight (fun x : Σ i, S i => u x.1) (fun _ => 0) (fun x => f x.1 x.2))
    (hn : Moderate u (fun i => Fintype.card (S i)))
    (g : ∀ i, End (X i)) (hg : Weight u (fun _ => 0) g) :
    Weight v (fun _ => 0) (fun i => ∑ j, f i j ≫ (g i ^ 2 : End (X i))) := by
  weight_bound

example {S : ι → Type*} [∀ i, Fintype (S i)]
    (u v : ι → ℝ)
    (f : ∀ i, (S i) → (S i) → (X i ⟶ X i))
    (hf : Weight (fun x : Σ i, S i × S i => u x.1)
      (fun x => v x.1) (fun x => f x.1 x.2.1 x.2.2))
    (hn : Moderate u (fun i => Fintype.card (S i))) :
    Weight u (fun i => v i + v i)
      (fun i => ∑ j, ∑ k, f i j k ≫ f i k j) := by
  weight_bound

example (u w : ι → ℝ) (f : ∀ i, X i ⟶ X i) (hf : Weight u w f) :
    Weight u (fun i => 1 + (2:ℝ) * w i)
      (fun i => (𝟙 _ ≫ f i) ≫ ((f i) + -(f i))) := by
  apply ScaledWeight.of_le
  · weight_bound
  · intro i; rw [max_self]; linarith

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
