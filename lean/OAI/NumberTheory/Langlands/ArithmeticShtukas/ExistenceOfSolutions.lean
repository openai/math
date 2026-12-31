module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Header
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HeaderProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SimultaneousSatakeEquations
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime

/-! Reader entry point -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve RepresentationTheory.Langlands

open SatakeEq _root_.Filter

variable [HaveStabilizers]
  {B : Base} [B.Valid] (T : Tower B) [T.Valid]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  {n : ℕ} (π : UCusp F n)

attribute [local instance] hasFlath

private lemma good (q : LieQuotient T.K) :
    ∀ᶠ p in cofinite, goodPrime T.K p q.kernel := by
  have := HavePrimeDistribution.proved
  simp_rw [← q.ker_proj]
  exact eventually_goodPrime_ker q.proj

/-- For reading the shared lifts clause of the determinant result. -/
public theorem sufficesForPlacements {works}
    (h : HasLifts (motionPlacements T.K ι) works) :
    SufficesForPlacements T ι π works := by
  exact sufficesForPlacements' T ι π (good T) h

/-- Theorem 1.1.3. -/
public theorem solutionExists (s : ℂ) (hn : 1 ≤ n) :
    SolutionExists T ι π s := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact solutionExists' T ι π (good T) (spine.solutions T) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas
