module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Fold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.Fr.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform

/-!
# Interface for folded modifications

Basic geometry, length and coincidence estimates. Applies in particular
to the single-coordinate sensor intervals (Paper 1 sensors).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr Sheet

variable (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

local notation "P" => logP p

/-- Basic results for fixed frame data. -/
structure FoldLaws (θ : Equiv.Perm ι) (U : Fr p ι) (g : GL ι ℚ_[p]) : Prop where
  step {κ : Type} [Fintype κ] (S : Sheet ι κ) :
    StepOn (S.path p θ U g) (slit p)
  rate {κ : Type} [Fintype κ] (S : Sheet ι κ) :
    Fr.rate g (S.path p θ U g) = S.total
  upper {κ : Type} [Fintype κ] (S : Sheet ι κ) (T : ℝ) :
    SubTo T (S.path p θ U g) (fun _ => rat g)
  ordered {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : Sheet ι κ} {Z : Sheet ι κ'}
      (h : Z.count ≤ S.count) (T : ℝ) :
    SubTo T (S.path p θ U g) (Z.path p θ U g)
  short (i : ι) {a z : ℝ} {m : ℕ} (width : z - a ≤ m * P) :
    Bounds g (uniform p ι ^ m * g) ((single i a z).path p θ U g) (P * Real.exp a)
  /-- At the departure depth of a full added band, multiplication
  by p carries the old to the new (exact match in one coordinate). -/
  last (i : ι) {a z : ℝ} (h : a ≤ z) :
    SubTo (P * Real.exp z)
      (fun u => rat (uniform p ι) * (single i a z).path p θ U g u)
      ((single i a (z + P)).path p θ U g)
  separated {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : Sheet ι κ) (Z : Sheet ι κ')
      (h : ∀ r i, S.count r i = 0 ∨ Z.count r i = 0) :
    ∃ C : ℝ, ∀ (b : GL ι ℚ_[p]) (T : ℝ), 0 ≤ T →
      Bounds g b (S.path p θ U g) T → Bounds g b (Z.path p θ U g) T →
      (physical p (Rel g b)).cost
        (Fr.path g b (S.path p θ U g) T ⊔ Fr.path g b (Z.path p θ U g) T) ≤ C
  collision {κ : Type} [Fintype κ] (S : Sheet ι κ)
      (i : ι) {a z T : ℝ} (width : z - a ≤ P)
      (high : P * Real.exp (z - P) ≤ T)
      {b} (hS : Bounds g b (S.path p θ U g) T)
      (h : Bounds g b ((single i a z).path p θ U g) T) :
    (∫ r in Set.Ioc a z, if 0 < S.count (r - P) (θ i) then P * Real.exp (r - P) else 0) ≤
      (physical p (Rel g b)).cost
        (Fr.path g b (S.path p θ U g) T ⊔ Fr.path g b ((single i a z).path p θ U g) T)
  tag (k : ℕ) (i : ι) {a z T : ℝ} (width : z - a ≤ P)
      (high : k * P * Real.exp z ≤ T)
      {b} (ht : Bounds g b (fun _ => rat (uniform p ι ^ k * g)) T)
      (h : Bounds g b ((single i a z).path p θ U g) T) :
    (∫ r in Set.Ioc a z, k * P * Real.exp r) ≤
      (physical p (Rel g b)).cost
        (Fr.path g b (fun _ => rat (uniform p ι ^ k * g)) T ⊔
         Fr.path g b ((single i a z).path p θ U g) T)

/-- Fold results at p. -/
class FoldAPI : Prop where
  laws {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) {U : Fr p ι} {g : GL ι ℚ_[p]} : FrSplit U g → FoldLaws p ι θ U g
  trivial (ι : Type) [Fintype ι] [DecidableEq ι] : FrSplit (1 : Fr p ι) 1

lemma trivialLaws [FoldAPI p] : FoldLaws p ι 1 1 1 :=
  FoldAPI.laws _ (FoldAPI.trivial _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
