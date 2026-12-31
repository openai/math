module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spine

/-!
# Theorem 1.1.3 stated for reading

Use all Lie quotients of K (slightly stronger formulation).
`HaveStabilizers` is available from P2.
General cusp parameterized by unitary cusp and norm twist.
`twistRoots π s v` is the Satake root multiset times
qᵥ^(-s). Sphericity tested on π (unaffected by twist).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Extensions

open SatakeEq _root_.Filter

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]
  {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  {n : ℕ} (π : UCusp F n)

/-- A predicate exhibits lifts at placements. -/
def SufficesForPlacements (works : FinPlace F → ZF T.K ι → Prop) : Prop :=
  ∀ q : LieQuotient T.K, ∀ᶠ p : FinPlace ℚ in cofinite,
    goodPrime T.K p q.kernel ∧
    ∀ v : FinPlace F, v.p = p.p →
      (π.loc v).Spherical ∧
      ∀ ϕ ∈ frobs T.K ι v, ∃ f, levelMap T.K ι q f = levelMap T.K ι q ϕ ∧ works v f

/-- Conclusion of Theorem 1.1.3. -/
def SolutionExists (s : ℂ) : Prop :=
  ∃ m : (Fin n → ZF T.K ι) → ℂ,
    Continuous m ∧ m 1 = 1 ∧
    SufficesForPlacements T ι π fun v f =>
      ∀ (a : ℤ) g,
        ∑ i, m (g * Pi.mulSingle i (f ^ a)) = (twistRoots π s v).zpowerSum a * m g

end OAI.NumberTheory.Langlands.ArithmeticShtukas
