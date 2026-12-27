module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter MeasureTheory TopologicalSpace
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
  (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
  {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} (j : Galois K →* M)
  {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  (x : F.V → X) (μ : Measure X)

/-- Rate controlled by pure monodromy trace. -/
def RegularTest (f : C(X, ℂ)) : Prop :=
  ∃ (T : Rho M) (h : ℕ) (E : IntermediateField ℚ ℂ),
    T.Regular ∧ IsPure F ℓ E h (T.pull j) ∧ (T.pull j).Semisimple ∧
    (∀ᶠ v in cofinite, T.char (j (F.frob v)) =
      (((F.q v : ℝ) ^ ((h : ℝ) / 2) : ℝ) : ℂ) * f (x v)) ∧
    ∃ Z, Sums.Rate (Sums.aggregate F.q (fun v => f (x v))) 0 0 (∫ y, f y ∂μ) Z

structure RegularLaw : Prop where
  compact : CompactSpace X
  metrizable : MetrizableSpace X
  borel : BorelSpace X
  prob : IsProbabilityMeasure μ
  closed : ZClosed (M : Set (GL n ℂ))
  dense : ZDense M (Set.range j)
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ j.ker
  cyclo : ∃ χ : M →* ℂ, (⇑χ) ∈ reg M ∧ χ.comp j = cyclo K ℓ
  total : Dense (Submodule.span ℂ {f | RegularTest F ℓ j x μ f} : Set C(X, ℂ))

/-- Distribution of the values `x v` according to `μ`. -/
structure Distributed : Prop where
  compact : CompactSpace X
  metrizable : MetrizableSpace X
  borel : BorelSpace X
  prob : IsProbabilityMeasure μ
  initial (s) (hs : s ∈ cofinite) (f : C(X, ℂ)) :
    Tendsto (fun t : ℝ =>
        let I := {v ∈ s | (F.q v : ℝ) ≤ t}
        (∑ᶠ v ∈ I, f (x v)) / I.ncard)
      atTop (𝓝 (∫ y, f y ∂μ))
  intervals (s) (hs : s ∈ cofinite) (f : C(X, ℂ)) (Y : ℝ → ℝ) :
    (∀ᶠ t in atTop, Y t ≤ t) → (∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, t ^ (1-δ) ≤ Y t) →
    Tendsto (fun t : ℝ =>
        let I := {v ∈ s | (F.q v : ℝ) ∈ Set.Icc t (t + Y t)}
        (∑ᶠ v ∈ I, f (x v)) / I.ncard)
      atTop (𝓝 (∫ y, f y ∂μ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
