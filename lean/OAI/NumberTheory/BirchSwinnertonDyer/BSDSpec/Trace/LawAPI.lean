module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Main.Fundamental

/-!
# Shared tools for regular laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian BSD BSD.Common Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)}

/-- Deligne's argument: one point with controlled absolute values of
eigenvalues puts scalar tuples in monodromy. -/
theorem deligne_scalar
    (hM : ZClosed (M : Set (GL n ℂ)))
    (x : M)
    {q : ℝ} (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) :
    ∃ c : M, ∀ V : Rho M, V.Regular → ∀ w : ℕ,
      (∀ a ∈ V.roots x, ‖a‖ = q ^ ((w : ℝ)/2)) →
      V.ρ c = z ^ w • 1 := by
  exact Law.Main.deligne_scalar hM x hq hz

/-- Rate main term equals Haar character mean. -/
theorem fundamental
    {j : Galois K →* M} (hj : ZDense M (Set.range j))
    (hM : IsReductive M)
    {χ : M →* ℂ} (hχ : (⇑χ) ∈ reg M) (he : χ.comp j = cyclo K ℓ)
    {U : Subgroup (GL n ℂ)} (hU : IsMaxCompact (charKer χ) U) (hle : U ≤ M)
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {T : Rho M} (hT : T.Regular)
    {E : IntermediateField ℚ ℂ} {h : ℕ}
    (hp : IsPure (standard K) ℓ E h (T.pull j))
    (hw : ∀ z : ℂ, z ≠ 0 → ∃ c : M, χ c = z^2 ∧ T.ρ c = z^h • 1)
    {a : FPlace K → ℂ}
    (ha : ∀ᶠ v : FPlace K in cofinite, T.char (j v.arithFrob) =
      (((v.q : ℝ) ^ ((h : ℝ)/2) : ℝ) : ℂ) * a v) :
    let m := ∫ u : U, T.char (Subgroup.inclusion hle u) ∂(haarProb U)
    Sums.Rate (Sums.aggregate FPlace.q a) 0 0 m
      ((Module.finrank ℚ K : ℝ)^2 * ((T.dim : ℝ) - m.re)^2 *
        Module.finrank ℚ E * ((h : ℝ)/2)) := by
  exact Law.Main.fundamental hj hM hχ he hU hle hT hp hw ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
