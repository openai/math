module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.PrimeDefs
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.Measurability
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Matching the Frobenius conjugacy class
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- For non-omitted primes the law lives on arithmetic Frobenius, up to
an exceptional set with summable first-power weights. -/
def MatchesFrob (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (S : Set Nat.Primes) (h : Nat.Primes → Measure Gal(K/ℚ)) : Prop :=
  ∃ S' : Set Nat.Primes, Summable (fun p : S' ↦ primeWeight (p, 1)) ∧
    ∀ p, p ∉ S → p ∉ S' → ∀ᵐ g ∂h p, ∃ v : FinPlace K, v.p = p ∧ g = v.arFrob ℚ

lemma MatchesFrob.of_cofinite {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    (he : ∀ᶠ p in cofinite, p ∉ S → ∀ᵐ g ∂h p, ∃ v : FinPlace K, v.p = p ∧ g = v.arFrob ℚ) :
    MatchesFrob K S h := by
  let T := {p | ¬ (p ∉ S → ∀ᵐ g ∂h p, ∃ v : FinPlace K, v.p = p ∧ g = v.arFrob ℚ)}
  have := (show T.Finite from he).fintype
  exact ⟨T, (hasSum_fintype _).summable, fun _ hp ht ↦ not_not.mp ht hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
